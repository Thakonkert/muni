//! Programs of every earlier version still pass, and still do the same.
//! See `compatibility/README.md`.

use muni_compiler::model::{Agent, Kind, Program};
use muni_compiler::{check, Rat, Report};
use muni_interfaces::{Command, TickRecord, World};
use muni_runtime::{Disturbance, Executor, ReferenceLayer, SimWorld, TeamExecutor};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const TICKS: usize = 80;

fn folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../compatibility")
}

fn sorted(folder: &Path) -> Vec<PathBuf> {
    let read = std::fs::read_dir(folder).unwrap_or_else(|e| panic!("{}: {e}", folder.display()));
    let mut all: Vec<PathBuf> = read.map(|f| f.unwrap().path()).collect();
    all.sort();
    all
}

/// Every program, with the version that it was written for.
fn programs() -> Vec<(String, PathBuf, String)> {
    let versions = sorted(&folder()).into_iter().filter(|f| f.is_dir());
    let files = versions.flat_map(|v| {
        let name = v.file_name().unwrap().to_str().unwrap().to_string();
        sorted(&v).into_iter().filter(|f| f.extension().is_some_and(|e| e == "muni")).map(move |f| (name.clone(), f))
    });
    files.map(|(v, f)| (v, f.clone(), std::fs::read_to_string(f).unwrap())).collect()
}

fn program(report: &Report) -> &Program {
    report.proved_program().expect("it is proved")
}

/// Something that can be stepped: an agent or a team.
enum Runner<'a> {
    One(Executor<'a>),
    Many(TeamExecutor<'a>),
}

impl<'a> Runner<'a> {
    fn start(report: &'a Report, name: &str, world: &mut dyn World) -> Runner<'a> {
        match program(report).teams.iter().any(|t| t.name == name) {
            false => Runner::One(Executor::start(report, Some(name), world).expect("it starts")),
            true => Runner::Many(TeamExecutor::start(report, Some(name), world).expect("it starts")),
        }
    }

    /// Runs one tick, and says what every agent knew by itself and did.
    fn step(&mut self, world: &mut dyn World) -> String {
        let say = |r: &TickRecord, sensed: &dyn Fn(&str) -> bool| {
            let list = |all: &BTreeMap<String, f64>| {
                // More digits than anybody would notice, and few enough to forgive rounding.
                let some: Vec<String> = all.iter().filter(|(n, _)| !sensed(n)).map(|(n, v)| format!("{n}={v:.6e}")).collect();
                some.join(" ")
            };
            let args: Vec<String> = r.args.iter().map(|(n, v)| format!("{n}={v:.6e}")).collect();
            format!("[{}] {}({})", list(&r.values), r.action, args.join(" "))
        };
        match self {
            Runner::One(e) => {
                let record = e.step(world, &mut ReferenceLayer).expect("it goes on");
                let vars: Vec<String> = variables(e.agent());
                say(&record, &|n| !vars.iter().any(|v| v == n))
            }
            Runner::Many(t) => {
                let vars = variables(&t.team().joint);
                let record = t.step(world, &mut ReferenceLayer).expect("it goes on");
                let one = |(name, r): (&String, &TickRecord)| {
                    format!("{name} {}", say(r, &|n| !vars.iter().any(|v| *v == format!("{name}.{n}"))))
                };
                record.members.iter().map(one).collect::<Vec<_>>().join(" + ")
            }
        }
    }
}

fn variables(agent: &Agent) -> Vec<String> {
    let vars = agent.quantities.iter().filter(|q| matches!(q.kind, Kind::Var { .. }));
    vars.map(|q| q.name.clone()).collect()
}

const DIGITS: i128 = 1_000_000_000_000;

/// A number without rounding, as people write it if that is possible.
fn written(v: Rat) -> String {
    if DIGITS % v.denom() != 0 {
        return format!("{}/{}", v.numer(), v.denom());
    }
    let all = v.numer() * (DIGITS / v.denom());
    let (sign, all) = (if all < 0 { "-" } else { "" }, all.abs());
    let text = format!("{sign}{}.{:012}", all / DIGITS, all % DIGITS);
    text.trim_end_matches('0').trim_end_matches('.').to_string()
}

/// The opposite. `None` for `-`, a reading that was missing.
fn parsed(text: &str) -> Option<Rat> {
    let whole = |t: &str| t.parse::<i128>().unwrap_or_else(|_| panic!("`{text}` is not a number"));
    if text == "-" {
        return None;
    }
    if let Some((n, d)) = text.split_once('/') {
        return Rat::new(whole(n), whole(d));
    }
    let (before, after) = text.split_once('.').unwrap_or((text, ""));
    Rat::new(whole(&format!("{before}{after}")), 10i128.pow(after.len() as u32))
}

/// A simulated world that notes down what it says, and is silent now and then.
struct Noted {
    world: SimWorld,
    asked: usize,
    said: Vec<String>,
}

impl World for Noted {
    fn sense(&mut self, quantity: &str) -> Option<Rat> {
        self.asked += 1;
        let v = self.world.sense(quantity).filter(|_| self.asked < 40 || self.asked % 41 != 0);
        self.said.push(format!("{quantity}={}", v.map_or("-".into(), written)));
        v
    }
    fn act(&mut self, command: &Command) {
        self.world.act(command);
    }
}

/// A world that says again what was noted down.
struct Told<'a>(&'a str);

impl World for Told<'_> {
    fn sense(&mut self, quantity: &str) -> Option<Rat> {
        let said = self.0.split("; ").find_map(|s| s.strip_prefix(quantity)?.strip_prefix('='));
        parsed(said.unwrap_or_else(|| panic!("nothing was noted about `{quantity}`")))
    }
    fn act(&mut self, _: &Command) {}
}

/// What everything that can run in a program knew and did, under its name.
fn record(report: &Report) -> String {
    let agents = program(report).agents.iter().map(|a| (&a.name, a));
    let mut text = String::new();
    for (name, agent) in agents.chain(program(report).teams.iter().map(|t| (&t.name, &t.joint))) {
        let world = SimWorld::new(agent, Disturbance::Random, 5).expect("it can start");
        let mut noted = Noted { world, asked: 0, said: vec![] };
        let mut runner = Runner::start(report, name, &mut noted);
        text.push_str(&format!("# {name}\n{}\n", noted.said.join("; ")));
        for _ in 0..TICKS {
            noted.said.clear();
            let did = runner.step(&mut noted);
            text.push_str(&format!("{} -> {did}\n", noted.said.join("; ")));
        }
    }
    text
}

#[test]
fn programs_of_earlier_versions_still_mean_the_same() {
    // To record a version, its own code runs this test. See the README.
    let recorded = std::env::var("MUNI_RECORD").unwrap_or_default();
    let programs = programs();
    assert!(programs.len() >= 31 || !recorded.is_empty(), "only {} programs", programs.len());
    for (version, file, source) in programs {
        let name = format!("{version}/{}", file.file_name().unwrap().to_str().unwrap());
        let report = check(&source);
        // Only what never was a good program is called so.
        let good = !name.ends_with("rejected.muni");
        assert_eq!(report.is_proved(), good, "{name}: {:?}", report.diagnostics);
        if !good {
            continue;
        }
        let noted = file.with_extension("run");
        if recorded == version {
            std::fs::write(&noted, record(&report)).unwrap();
            continue;
        }
        let noted = std::fs::read_to_string(&noted).unwrap_or_else(|e| panic!("{name} was never recorded: {e}"));
        for part in noted.split("# ").skip(1) {
            let mut lines = part.lines();
            let agent = lines.next().unwrap();
            let mut runner = Runner::start(&report, agent, &mut Told(lines.next().unwrap()));
            assert_eq!(lines.clone().count(), TICKS, "{name}");
            for (tick, line) in lines.enumerate() {
                let (said, did) = line.split_once(" -> ").unwrap();
                assert_eq!(runner.step(&mut Told(said)), did, "{name}: `{agent}` does something else in tick {tick}");
            }
        }
    }
}

/// Nobody forgets to add the programs of a new version.
#[test]
fn every_version_is_here() {
    let log = std::fs::read_to_string(folder().join("../CHANGELOG.md")).unwrap();
    // Nothing was released before 0.3.0.
    let versions = log.lines().filter_map(|l| l.strip_prefix("## ")).filter(|v| *v != "Next" && !v.starts_with("0.1") && !v.starts_with("0.2"));
    for v in versions {
        assert!(folder().join(v).is_dir(), "the programs of version {v} are missing, see compatibility/README.md");
    }
}
