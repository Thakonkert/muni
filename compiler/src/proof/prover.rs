//! Finds certificates by Fourier-Motzkin elimination with lazy case splits.
//! Not trusted: see `kernel`.

use super::kernel::{Certificate, Problem, Split};
use crate::linear::{Atom, Lin, Rel, Var};
use crate::rational::Rat;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub enum Outcome {
    Refuted(Certificate),
    /// Values that satisfy the whole problem. Missing variables are zero.
    Possible(BTreeMap<Var, Rat>),
    /// The search hit a limit.
    GaveUp,
}

const MAX_ROWS: usize = 4000;
/// How many comparisons one search may add up. It counts work and not seconds, so
/// that a program is accepted on every computer or on none.
const MAX_WORK: usize = 300_000;

/// Facts that share no variable, not even through others, cannot contradict each
/// other. So each connected group is a problem of its own, and the time adds up
/// over them instead of multiplying.
pub fn solve(problem: &Problem) -> Outcome {
    let mut model = BTreeMap::new();
    let mut gave_up = false;
    for group in groups(problem) {
        let part = Problem {
            atoms: group.atoms.iter().map(|i| problem.atoms[*i].clone()).collect(),
            splits: group.splits.iter().map(|i| problem.splits[*i].clone()).collect(),
        };
        let mut work = 0;
        match search(&mut part.atoms.clone(), &part, &mut BTreeSet::new(), &mut work) {
            Outcome::Refuted(c) => return Outcome::Refuted(group.in_whole(c, problem.atoms.len())),
            Outcome::Possible(m) => model.extend(m),
            Outcome::GaveUp => gave_up = true,
        }
    }
    if gave_up { Outcome::GaveUp } else { Outcome::Possible(model) }
}

/// Indices into a problem.
#[derive(Default)]
struct Group {
    atoms: Vec<usize>,
    splits: Vec<usize>,
}

impl Group {
    /// Rewrites a certificate about this group alone into one about the whole
    /// problem, which has `total` atoms before those of any case.
    fn in_whole(&self, cert: Certificate, total: usize) -> Certificate {
        match cert {
            Certificate::Combine(parts) => Certificate::Combine(
                parts
                    .into_iter()
                    .map(|(i, k)| (self.atoms.get(i).copied().unwrap_or_else(|| i - self.atoms.len() + total), k))
                    .collect(),
            ),
            Certificate::Split { split, cases } => Certificate::Split {
                split: self.splits[split],
                cases: cases.into_iter().map(|c| self.in_whole(c, total)).collect(),
            },
        }
    }
}

fn groups(problem: &Problem) -> Vec<Group> {
    // Each variable points toward the one that stands for its group.
    let mut toward: BTreeMap<Var, Var> = BTreeMap::new();
    fn root(toward: &BTreeMap<Var, Var>, mut v: Var) -> Var {
        while let Some(next) = toward.get(&v) {
            v = *next;
        }
        v
    }
    let of_atom = |a: &Atom| a.expr.terms.keys().copied().collect::<Vec<Var>>();
    let of_split = |s: &Split| s.cases.iter().flatten().flat_map(of_atom).collect::<Vec<Var>>();
    for vars in problem.atoms.iter().map(of_atom).chain(problem.splits.iter().map(of_split)) {
        for pair in vars.windows(2) {
            let (a, b) = (root(&toward, pair[0]), root(&toward, pair[1]));
            if a != b {
                toward.insert(a, b);
            }
        }
    }
    // Facts without variables form a group together.
    let mut out: BTreeMap<Option<Var>, Group> = BTreeMap::new();
    for (i, a) in problem.atoms.iter().enumerate() {
        out.entry(of_atom(a).first().map(|v| root(&toward, *v))).or_default().atoms.push(i);
    }
    for (i, s) in problem.splits.iter().enumerate() {
        out.entry(of_split(s).first().map(|v| root(&toward, *v))).or_default().splits.push(i);
    }
    out.into_values().collect()
}

fn search(
    atoms: &mut Vec<Atom>,
    problem: &Problem,
    used: &mut BTreeSet<usize>,
    work: &mut usize,
) -> Outcome {
    let model = match eliminate(atoms, work) {
        Some(Ok(model)) => model,
        Some(Err(parts)) => return Outcome::Refuted(Certificate::Combine(parts)),
        None => return Outcome::GaveUp,
    };
    let value = |v: Var| model.get(&v).copied().unwrap_or(Rat::ZERO);
    // Only split on a case split that the current values do not already satisfy.
    let open = problem.splits.iter().enumerate().find(|(i, s)| {
        !used.contains(i)
            && !s.cases.iter().any(|c| c.iter().all(|a| a.holds(value) == Some(true)))
    });
    let Some((index, split)) = open else {
        return Outcome::Possible(model);
    };
    used.insert(index);
    let mut certs = vec![];
    let mut result = None;
    for case in &split.cases {
        let before = atoms.len();
        atoms.extend(case.iter().cloned());
        let r = search(atoms, problem, used, work);
        atoms.truncate(before);
        match r {
            // The contradiction does not need this case, so the others have it too.
            Outcome::Refuted(c) if !mentions(&c, before, case.len()) => {
                result = Some(Outcome::Refuted(without(c, before, case.len())));
                break;
            }
            Outcome::Refuted(c) => certs.push(c),
            other => {
                result = Some(other);
                break;
            }
        }
    }
    used.remove(&index);
    result.unwrap_or(Outcome::Refuted(Certificate::Split { split: index, cases: certs }))
}

/// Whether a certificate uses any of the `count` atoms from `first` on.
fn mentions(cert: &Certificate, first: usize, count: usize) -> bool {
    match cert {
        Certificate::Combine(parts) => parts.iter().any(|(i, _)| (first..first + count).contains(i)),
        Certificate::Split { cases, .. } => cases.iter().any(|c| mentions(c, first, count)),
    }
}

/// The same certificate for a problem without those atoms, which it does not mention.
fn without(cert: Certificate, first: usize, count: usize) -> Certificate {
    match cert {
        Certificate::Combine(parts) => {
            Certificate::Combine(parts.into_iter().map(|(i, k)| (if i < first { i } else { i - count }, k)).collect())
        }
        Certificate::Split { split, cases } => {
            Certificate::Split { split, cases: cases.into_iter().map(|c| without(c, first, count)).collect() }
        }
    }
}

/// A comparison derived by adding up multiples of the original ones.
#[derive(Clone)]
struct Row {
    expr: Lin,
    rel: Rel,
    parts: BTreeMap<usize, Rat>,
}

impl Row {
    fn coef(&self, v: Var) -> Rat {
        self.expr.terms.get(&v).copied().unwrap_or(Rat::ZERO)
    }
    /// `a * self + b * other`
    fn combine(&self, a: Rat, other: &Row, b: Rat) -> Option<Row> {
        let expr = self.expr.scale(a)?.add_scaled(b, &other.expr)?;
        let mut parts = BTreeMap::new();
        for (src, k) in [(&self.parts, a), (&other.parts, b)] {
            for (i, m) in src {
                let old = parts.get(i).copied().unwrap_or(Rat::ZERO);
                parts.insert(*i, m.mul(k)?.add(old)?);
            }
        }
        let rel = match (self.rel, other.rel) {
            (Rel::Gt, _) | (_, Rel::Gt) => Rel::Gt,
            (Rel::Eq, Rel::Eq) => Rel::Eq,
            _ => Rel::Ge,
        };
        Some(Row { expr, rel, parts })
    }
}

type Solved = Result<BTreeMap<Var, Rat>, Vec<(usize, Rat)>>;

/// Returns a solution, or the multipliers of a contradiction, or `None` on
/// overflow or when the problem grows too large.
fn eliminate(atoms: &[Atom], work: &mut usize) -> Option<Solved> {
    let mut rows: Vec<Row> = atoms
        .iter()
        .enumerate()
        .map(|(i, a)| Row { expr: a.expr.clone(), rel: a.rel, parts: BTreeMap::from([(i, Rat::ONE)]) })
        .collect();
    let mut eliminated: Vec<(Var, Vec<Row>)> = vec![];
    loop {
        *work += rows.len();
        if *work > MAX_WORK {
            return None;
        }
        let mut kept = vec![];
        for row in rows {
            if !row.expr.is_constant() {
                kept.push(row);
                continue;
            }
            let c = row.expr.constant;
            // An equation can be multiplied by -1, which turns `1 == 0` into `-1 >= 0`.
            let sign = if row.rel == Rel::Eq && c.is_pos() { Rat::int(-1) } else { Rat::ONE };
            let contradiction = match row.rel {
                Rel::Ge => c.is_neg(),
                Rel::Gt => !c.is_pos(),
                Rel::Eq => !c.is_zero(),
            };
            if contradiction {
                let mut parts = vec![];
                for (i, k) in row.parts.into_iter().filter(|(_, k)| !k.is_zero()) {
                    parts.push((i, k.mul(sign)?));
                }
                return Some(Err(parts));
            }
        }
        rows = drop_weaker(kept)?;
        if rows.is_empty() {
            break;
        }

        // Use an equation if there is one, since that never adds rows.
        if let Some(i) = rows.iter().position(|r| r.rel == Rel::Eq) {
            let eq = rows.swap_remove(i);
            let (&v, &p) = eq.expr.terms.iter().next()?;
            let mut next = vec![];
            let mut touching = vec![eq.clone()];
            for r in rows {
                let c = r.coef(v);
                if c.is_zero() {
                    next.push(r);
                } else {
                    next.push(r.combine(Rat::ONE, &eq, c.div(p)?.neg())?);
                    touching.push(r);
                }
            }
            rows = next;
            eliminated.push((v, touching));
            continue;
        }

        // Otherwise remove the variable that creates the fewest new rows.
        let vars: BTreeSet<Var> = rows.iter().flat_map(|r| r.expr.terms.keys().copied()).collect();
        let cost = |v: Var| {
            let lower = rows.iter().filter(|r| r.coef(v).is_pos()).count();
            let upper = rows.iter().filter(|r| r.coef(v).is_neg()).count();
            lower * upper
        };
        let v = vars.into_iter().min_by_key(|v| cost(*v))?;
        let (touching, mut next): (Vec<Row>, Vec<Row>) =
            rows.into_iter().partition(|r| !r.coef(v).is_zero());
        for lower in touching.iter().filter(|r| r.coef(v).is_pos()) {
            for upper in touching.iter().filter(|r| r.coef(v).is_neg()) {
                next.push(lower.combine(upper.coef(v).neg(), upper, lower.coef(v))?);
                if next.len() > MAX_ROWS {
                    return None;
                }
            }
        }
        rows = next;
        eliminated.push((v, touching));
    }

    // Everything is consistent, so pick values in reverse order.
    let mut model: BTreeMap<Var, Rat> = BTreeMap::new();
    for (v, touching) in eliminated.iter().rev() {
        // Each bound comes with whether it is strict.
        let mut lo: Option<(Rat, bool)> = None;
        let mut hi: Option<(Rat, bool)> = None;
        let mut exact = None;
        for row in touching {
            let c = row.coef(*v);
            let rest = row.expr.eval(|u| {
                if u == *v { Rat::ZERO } else { model.get(&u).copied().unwrap_or(Rat::ZERO) }
            })?;
            let bound = rest.neg().div(c)?;
            let strict = row.rel == Rel::Gt;
            if row.rel == Rel::Eq {
                exact = Some(bound);
            } else if c.is_pos() {
                if lo.tightened_by(bound, strict, std::cmp::Ordering::Greater)? {
                    lo = Some((bound, strict));
                }
            } else if hi.tightened_by(bound, strict, std::cmp::Ordering::Less)? {
                hi = Some((bound, strict));
            }
        }
        let value = match (exact, lo, hi) {
            (Some(x), _, _) => x,
            (None, Some((l, false)), Some((h, _))) if l == h => l,
            (None, Some((l, _)), Some((h, _))) => l.add(h)?.div(Rat::int(2))?,
            (None, Some((l, strict)), None) => if strict { l.add(Rat::ONE)? } else { l },
            (None, None, Some((h, strict))) => if strict { h.sub(Rat::ONE)? } else { h },
            (None, None, None) => Rat::ZERO,
        };
        model.insert(*v, value);
    }
    Some(Ok(model))
}

trait Bound {
    fn tightened_by(&self, new: Rat, strict: bool, tighter: std::cmp::Ordering) -> Option<bool>;
}
impl Bound for Option<(Rat, bool)> {
    fn tightened_by(&self, new: Rat, strict: bool, tighter: std::cmp::Ordering) -> Option<bool> {
        Some(match self {
            None => true,
            Some((old, old_strict)) => {
                let ord = new.checked_cmp(*old)?;
                ord == tighter || (ord.is_eq() && strict && !old_strict)
            }
        })
    }
}

/// Of several rows with the same variables part, keeps only the strongest.
fn drop_weaker(rows: Vec<Row>) -> Option<Vec<Row>> {
    let mut out: Vec<Row> = vec![];
    let mut seen = BTreeMap::new();
    for row in rows {
        // Scale so that the first coefficient is 1 or -1.
        let first = *row.expr.terms.values().next()?;
        let k = Rat::ONE.div(if first.is_neg() { first.neg() } else { first })?;
        let row = row.combine(k, &Row { expr: Lin::default(), rel: Rel::Eq, parts: BTreeMap::new() }, Rat::ZERO)?;
        if row.rel == Rel::Eq {
            out.push(row);
            continue;
        }
        let key: Vec<_> = row.expr.terms.iter().map(|(v, c)| (*v, (c.numer(), c.denom()))).collect();
        match seen.get(&key) {
            None => {
                seen.insert(key, out.len());
                out.push(row);
            }
            Some(&i) => {
                let ord = row.expr.constant.checked_cmp(out[i].expr.constant)?;
                if ord.is_lt() || (ord.is_eq() && row.rel == Rel::Gt) {
                    out[i] = row;
                }
            }
        }
    }
    Some(out)
}
