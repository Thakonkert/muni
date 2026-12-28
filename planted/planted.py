"""Plants mistakes in the code that Muni's promises depend on, one at a time, and
checks that the tests notice each of them. A test suite that passes says little
until it is known to fail when it should.

    python3 planted/planted.py            every mistake
    python3 planted/planted.py kernel     those with this word in their name

It works on copies in a temporary folder and never changes the repository. If the
code has changed so that a mistake no longer fits, it says so and fails: update the
mistake here.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MODEL = "compiler/src/model.rs"
KERNEL = "compiler/src/proof/kernel.rs"
PROOF = "compiler/src/proof/mod.rs"
TEAM = "compiler/src/proof/team.rs"
RUN = "runtime/src/executor.rs"
RUN_TEAM = "runtime/src/team.rs"

# A name, a file, the text to replace (once), and the mistake to put there.
MISTAKES = [
    ("kernel: a multiplier of zero makes a sum strict", KERNEL, "k.is_pos() && atom.rel", "atom.rel"),
    ("kernel: negative multipliers are fine", KERNEL, "k.is_neg() && atom.rel != Rel::Eq", "false"),
    ("kernel: variables may be left over", KERNEL, "sum.is_constant() && false_sum", "false_sum"),
    ("kernel: the first case is skipped", KERNEL, "split.cases.iter().zip(cases)", "split.cases.iter().zip(cases).skip(1)"),
    ("kernel: the number of cases is not checked", KERNEL, "split.cases.len() != cases.len()", "false"),
    ("kernel: cases stay in the list", KERNEL, "atoms.truncate(before);", "let _ = before;"),
    ("proof: drift is ignored", PROOF, "moved.add(&v)?\n", "moved.clone()\n"),
    ("proof: drift only goes up", PROOF, "&Lin::constant(d.neg()))?", "&Lin::constant(Rat::ZERO))?"),
    ("proof: drift only goes down", PROOF, "Atom::ge(&Lin::constant(d), &v)?", "Atom::ge(&Lin::constant(Rat::ZERO), &v)?"),
    ("proof: no sensor reaches its lower end", PROOF, "                vec![Atom::eq(&next, &lo)?, Atom::ge(&lo, &raw)?],\n", ""),
    ("proof: no sensor reaches its upper end", PROOF, "                vec![Atom::eq(&next, &hi)?, Atom::ge(&raw, &hi)?],\n", ""),
    ("proof: a sensor without drift stands still", PROOF, "            p.atoms.push(Atom::ge(&next, &lo)?);\n            p.atoms.push(Atom::ge(&hi, &next)?);\n", "            p.atoms.push(Atom::eq(&next, &moved)?);\n"),
    ("proof: the range of a var is assumed at the start", PROOF, "ranges(agent, Var::Now, true)?, splits", "ranges(agent, Var::Now, false)?, splits"),
    ("proof: only the first `when` counts", PROOF, "for w in &a.when {", "for w in a.when.iter().take(1) {"),
    ("proof: the upper end of a parameter is not considered", PROOF, "&Lin::constant(p.hi), &v)?", "&Lin::constant(p.lo), &v)?"),
    ("proof: the lower range of a var is not proved", PROOF, '            out.push((i, format!("{} >= {}", q.name, q.dim.show(lo)), q.span, low));\n', "            let _ = low;\n"),
    ("proof: only the first claim about an invariant counts", PROOF, "(a.when.iter().chain([&a.claim]))", "a.when.iter().chain([&a.claim]).take(1)"),
    ("fallback: nobody proves that one is always allowed", PROOF, "if line.iter().any(|t| t.requires.is_empty()) {", "if !line.is_empty() {"),
    ("fallback: only the first condition can be false", PROOF, "for c in &turn.requires {", "for c in turn.requires.iter().take(1) {"),
    ("fallback: a reflex that runs together loses its conditions", MODEL, "a.requires.extend(b.requires.iter().cloned());", ""),
    ("fallback: the last one runs too early", MODEL, "turn.unwrap_or(line.len() - 1)", "turn.map_or(line.len() - 1, |_| line.len() - 1)"),
    ("fallback: the lines are mixed up", MODEL, "at * line.len() + turn", "at + turn"),
    ("fallback: a missing reading counts as the last one", RUN, "known(c) && holds(c, values, &[])", "{ let _ = known(c); holds(c, values, &[]) }"),
    ("fallback: a reading that cannot be counts as known", RUN, "reading.is_none_or(|v| q.range.is_some_and(|r| !within(v, r)))", "reading.is_none()"),
    ("team: only the first of those who act counts", TEAM, "movers.into_iter().collect() }", "movers.into_iter().take(1).collect() }"),
    ("team: what happens without the members is ignored", TEAM, "change = change.add(&v)?;", "let _ = &v;"),
    ("team: falls are not checked", TEAM, "(Atom::ge(&change.add(&limit)?, &Lin::default())?,", "(Atom::ge(&limit, &change)?,"),
    ("run: `requires` is ignored", RUN, "Some(args) if action.requires.iter().all(|r| holds(r, values, &args))", "Some(args)"),
    ("run: a broken assumption changes nothing", RUN, "record.breaches.is_empty() && record.invariants_hold", "record.invariants_hold"),
    ("run: a false invariant changes nothing", RUN, "record.breaches.is_empty() && record.invariants_hold", "record.breaches.is_empty()"),
    ("run: a risk state holds nothing back", RUN, "(record.risk.is_some() && !action.is_reflex())", "false"),
    ("run: the start conditions are not checked", RUN, "agent.start.iter().find(|c| !holds(c, &values, &[]))", "agent.start.iter().find(|_| false)"),
    ("run: rounding ignores the invariants", RUN, "all(|(now, was)| *now || !was)", "all(|_| true)"),
    ("run: a member that sees trouble is alone with it", RUN_TEAM, "invariants_hold && records.iter().all(|r| r.breaches.is_empty() && r.invariants_hold)", "invariants_hold"),
]


def notices(folder, name, path, text, mistake):
    """What the tests say about one mistake. `None` means that they noticed."""
    path = os.path.join(folder, path)
    with open(path, encoding="utf-8") as f:
        original = f.read()
    if original.count(text) != 1:
        return f"does not fit any more: its text is there {original.count(text)} times"
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(original.replace(text, mistake))
        # Compiling comes first, so that a mistake that does not compile is not a success.
        build = ["cargo", "build", "--locked", "-q", "-p", "muni-runtime"]
        done = subprocess.run(build, cwd=folder, capture_output=True, text=True)
        if done.returncode != 0:
            return "does not compile:\n" + done.stderr[-800:]
        for package in ["muni-compiler", "muni-runtime"]:
            test = ["cargo", "test", "--locked", "-q", "--tests", "-p", package]
            if subprocess.run(test, cwd=folder, capture_output=True).returncode != 0:
                return None
        return "NOT NOTICED by any test"
    finally:
        with open(path, "w", encoding="utf-8") as f:
            f.write(original)


def main():
    word = sys.argv[1] if len(sys.argv) > 1 else ""
    chosen = [m for m in MISTAKES if word in m[0]]
    if not chosen:
        sys.exit(f"no mistake has `{word}` in its name")
    workers = min(4, os.cpu_count() or 1, len(chosen))
    with tempfile.TemporaryDirectory() as temp:

        def work(index):
            folder = os.path.join(temp, str(index))
            shutil.copytree(ROOT, folder, ignore=shutil.ignore_patterns("target", ".git", "node_modules"))
            # Without a mistake the tests have to pass, or nothing below means anything.
            if index == 0:
                plain = subprocess.run(["cargo", "test", "--locked", "-q", "--tests"], cwd=folder, capture_output=True, text=True)
                if plain.returncode != 0:
                    return ["the tests already fail without a mistake:\n" + plain.stdout[-3000:] + plain.stderr[-3000:]]
            problems = []
            for name, path, text, mistake in chosen[index::workers]:
                problem = notices(folder, name, path, text, mistake)
                print(f"{'noticed' if problem is None else 'PROBLEM':8} {name}", flush=True)
                if problem:
                    problems.append(f"{name}: {problem}")
            return problems

        with ThreadPoolExecutor(workers) as pool:
            problems = [p for found in pool.map(work, range(workers)) for p in found]
    if problems:
        sys.exit("\n" + "\n".join(problems))
    print(f"all {len(chosen)} planted mistakes were noticed")


if __name__ == "__main__":
    main()
