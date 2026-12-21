"""Compile all listed sources in a fresh tree, audit the endpoints and replay.
Use 'lake env python3 -B scripts/lean.py' after installing dependencies."""
import os
import re
import shutil
import subprocess
import tempfile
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
        env["LEAN_NUM_THREADS"] = "1"
        for name in modules:
            out = run([checker, "-v", name], work, env)
            require(out.splitlines() == ["replaying " + name], "unexpected replay set for " + name)
        print(f"PASS replayed {len(modules)} modules and matched both reports")


if __name__ == "__main__":
    main()
