"""Compile all listed sources in a fresh tree, audit the endpoints and replay.
Use 'lake env python3 -B scripts/lean.py' after installing dependencies."""
import os
import re
import shutil
import subprocess
import tempfile
from probes import probe, rank_probe
from pathlib import Path

root = Path(__file__).resolve().parents[1]
modules = (root / "modules.txt").read_text().splitlines()
targets = {
    "RateCut.broadcast_iff",
    "RateCut.contract",
    "RateCut.Clones.equiv",
    "RateCut.Clones.frame",
    "RateCut.Half.down",
    "RateCut.Half.lift",
    "RateCut.Board.sixToThree_iff",
    "RateCut.Board.integer_iff",
    "RateCut.Board.integer_low",
    "Threshold.aligned_iff",
    "Threshold.below_iff",
    "RateCut.Fraction.penny",
    "RateCut.Fraction.Pattern.certificate",
    "RateCut.Fraction.Site.down",
    "RateCut.Fraction.Site.low",
    "RateCut.Fraction.Layout.up",
    "Threshold.Repair.tolerance",
    "Threshold.Repair.cost",
    "RateCut.Fraction.Site.up",
    "RateCut.Board.interior_iff",
    "RateCut.Graph.shift_iff",
    "RateCut.Board.universal_iff",
    "RateCut.Board.universal_low",
    "RateCut.Frames3.Fitting.toFour",
    "RateCut.Frames3.degree_four",
    "RateCut.Frames3.size_four",
    "RateCut.Fields.same",
    "RateCut.Fields.prime",
    "RateCut.Fields.any_iff_prime",
    "RateCut.Fields.lower",
    "RateCut.Fields.any_four",
    "RateCut.Fraction.Forces.pair",
    "RateCut.Fraction.Site.reciprocal_up",
    "RateCut.Board.directedThree_iff",
    "RateCut.Board.undirected_spec",
    "RateCut.Board.undirected_up",
    "RateCut.Board.undirected_any",
    "RateCut.Board.at_three",
    "RateCut.Board.joint",
    "RateCut.Block.decoder",
    "RateCut.Block.linear_iff",
    "RateCut.Clones.linear_aux",
    "RateCut.Half.linear",
    "RateCut.Board.linear_unicast",
    "RateCut.Board.linear_double",
    "RateCut.Board.linear_repeat",
    "RateCut.Board.linear_core",
    "RateCut.Board.linear_compress",
    "RateCut.Board.linear_prepared",
    "RateCut.Graph.prepare_linear",
    "RateCut.Graph.prepare_any",
    "RateCut.Graph.transfer",
    "RateCut.Graph.uniform",
    "RateCut.Block.shorten",
    "RateCut.Block.close_box",
    "RateCut.Block.profile",
    "RateCut.Block.limit",
    "RateCut.Block.repair_bounds",
    "RateCut.Block.extract_at",
    "RateCut.Block.extract",
    "RateCut.Board.extract_copies",
    "RateCut.Board.extract_core",
    "RateCut.Fraction.Site.extract_fraction",
    "RateCut.Fraction.Layout.linear_up",
    "RateCut.Board.family_universal",
    "RateCut.Board.extract_symmetric",
    "RateCut.Board.family_symmetric",
    "RateCut.Graph.exact_linear",
    "RateCut.Graph.Ordered.cap",
    "RateCut.Graph.PMlow.broadcast",
    "RateCut.Graph.PMlow.linear",
    "RateCut.Graph.PMlow.any",
    "RateCut.Graph.promises",
    "RateCut.Board.family_direct",
    "RateCut.Graph.compare_pair",
    "RateCut.Graph.pair_upper",
    "RateCut.Graph.threshold_pair",
    "RateCut.Cert.Paper.operational",
    "RateCut.Cert.Paper.change_of_threshold",
    "RateCut.Cert.Paper.decidable_to_two",
    "RateCut.Cert.Paper.no_separator",
    "RateCut.Cert.Paper.not_enumerable",
    "RateCut.Cert.Paper.decidable_at_three",
    "RateCut.Cert.Degree.brooks",
    "RateCut.Cert.Degree.fractional",
    "RateCut.Cert.Paper.no_optimality_test",
    "RateCut.Cert.Paper.strict_excess",
    "RateCut.Cert.Separate.at_six",
    "RateCut.Cert.Paper.no_separator_of_source",
    "RateCut.Cert.Paper.not_enumerable_of_source",
    "RateCut.Force.GroupTheorem.hard",
    "RateCut.Force.inseparable",
    "RateCut.Optima.exists_gap",
}


def require(test, message):
    if not test:
        raise SystemExit(message)


def listing():
    sources = {Path(name.replace(".", "/") + ".lean") for name in modules}
    actual = {f.relative_to(root) for f in root.rglob("*.lean")
              if not set(f.relative_to(root).parts) & {".lake", ".git"}}
    require(len(modules) == len(sources) and actual == sources, f"module list mismatch {actual ^ sources}")
    for src in sorted(sources):
        text = (root / src).read_text()
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|opaque)\b", text)
                or src.name.endswith("Audit.lean") and not re.search(
                    r"\b(sorry|admit|native_decide|unsafe|implemented_by|opaque)\b|^\s*axiom\b", text, re.M),
                f"review source policy in {src}")
    return sources


def run(cmd, work, env):
    result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.stdout:
        print(result.stdout, end="", flush=True)
    require(result.returncode == 0, f"failed {cmd}")
    return result.stdout


def main():
    sources = listing()
    require("LEAN_PATH" in os.environ, "use lake env or provide a pinned Lean environment")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=root).strip())
    lean = str(prefix / "bin" / "lean")
    checker = str(prefix / "bin" / "leanchecker")
    version = run([lean, "--version"], root, os.environ)
    require("version 4.34.1," in version and "5045d0056413266e57c625dcd7c365b10e377c52" in version,
            "unexpected Lean release")
    with tempfile.TemporaryDirectory(prefix="index-threshold-") as temp:
        work = Path(temp).resolve()
        for name in sources:
            dst = work / name
            dst.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(root / name, dst)
        paths = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
        paths = [p for p in paths if p not in (root, root / ".lake/build/lib/lean")
                 and not (p / "Threshold").exists()]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *paths])))
        audited = set()
        for name in modules:
            src = name.replace(".", "/")
            print("compiling", name, flush=True)
            flags = ["-DwarningAsError=true"]
            out = run([lean, *flags, "-o", src + ".olean", src + ".lean"], work, env)
            require("sorryAx" not in out and "declaration uses" not in out, f"incomplete {name}")
            require("warning:" not in out, f"unexpected warning {name}")
            if name in ("Statements", "DependencyAudit"):
                record = "statements" if name == "Statements" else "dependencies"
                reference = (root / "evidence" / (record + ".txt")).read_text()
                require(out.split() == reference.split(), "changed " + record)
            audited.update(re.findall(r"^checked \d+ project constants for ([^\s,]+),", out, re.M))
        require(audited == targets, f"audit target mismatch {audited ^ targets}")
        print(f"compiled {len(modules)} modules, audited {len(audited)} endpoints", flush=True)
        probe(lean, work, env)
        rank_probe(lean, work, env)
        env["LEAN_NUM_THREADS"] = "1"
        for name in modules:
            out = run([checker, "-v", name], work, env)
            require(out.splitlines() == ["replaying " + name], "unexpected replay set for " + name)
        print(f"PASS replayed {len(modules)} modules and matched both reports")


if __name__ == "__main__":
    main()
