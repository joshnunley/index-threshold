"""Default: check the release inventory, run fault tests, rebuild and replay.
Use --audit for the fast release checks only. No Python assertion is required."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SKIP = {".lake", ".git", "__pycache__"}
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"


class Invalid(ValueError):
    pass


def require(ok, detail):
    if not ok:
        raise Invalid(detail)


def inventory(root):
    out = {}
    for f in root.rglob("*"):
        rel = f.relative_to(root)
        if SKIP.intersection(rel.parts):
            continue
        require(not f.is_symlink(), "symlink: " + str(rel))
        if f.is_file() and rel.as_posix() != "SHA256SUMS":
            out[rel.as_posix()] = f.read_bytes()
    return out


def digest(files):
    return "".join(sha256(files[k]).hexdigest() + "  " + k + "\n" for k in sorted(files))


def audit(files, manifest):
    require(digest(files) == manifest, "inventory or hash mismatch")
    require(files["lean-toolchain"].strip() == b"leanprover/lean4:v4.34.1", "Lean release")
    require(b'version = "2.1.0"' in files["lakefile.toml"], "release version")
    pins = json.loads(files["lake-manifest.json"])["packages"]
    require(len(pins) == 9 and all(re.fullmatch("[0-9a-f]{40}", p["rev"]) for p in pins)
            and [p["rev"] for p in pins if p["name"] == "mathlib"] == [MATHLIB], "dependency pins")
    modules = files["modules.txt"].decode().splitlines()
    names = {m.replace(".", "/") + ".lean" for m in modules}
    require(len(names) == len(modules) == 262 and names == {p for p in files if p.endswith(".lean")},
            "module inventory")
    require(not any(p.endswith((".olean", ".ilean", ".so", ".a")) for p in files), "object file")
    rows = files["evidence/dependencies.txt"].decode().splitlines()
    statements = files["evidence/statements.txt"].decode().splitlines()
    pattern = (r"checked [1-9][0-9]* project constants for ((?:RateCut|Threshold)\.[\w.]+), "
               r"axioms \[propext, Classical.choice, Quot.sound\]")
    roots = []
    for row in rows:
        found = re.fullmatch(pattern, row)
        require(found, "dependency row")
        roots.append(found.group(1))
    require(len(rows) == len(set(roots)) == 93, "root inventory")
    for root in roots:
        require(sum(s.startswith(root + " ") for s in statements) == 1,
                "missing or duplicate statement for " + root)
    displays = [
        "RateCut.Valid",
        "RateCut.Broadcast",
        "RateCut.Possible",
        "RateCut.Payload",
        "RateCut.Framed",
        "RateCut.Graph",
        "RateCut.Graph.atMost",
        "RateCut.Board",
        "RateCut.Board.atMost",
        "RateCut.Board.integer",
        "RateCut.Fraction.Cap",
        "RateCut.Fraction.Site.fraction",
        "RateCut.Fraction.Layout",
        "Threshold.Aligned",
        "Threshold.Paint",
        "Threshold.Clear",
        "Threshold.Repair.requests",
        "RateCut.Board.interior",
        "RateCut.Goal.value",
        "RateCut.Board.universal",
        "RateCut.Sym",
        "RateCut.Frames3.Fitting",
        "RateCut.Frames3.LinearAt",
        "RateCut.Fields.Within",
        "RateCut.Fields.AnyAt",
        "RateCut.Fields.PrimeAt",
        "RateCut.Mirror.adj",
        "RateCut.Mirror.hidden",
        "RateCut.Mirror.miss",
        "RateCut.Ports.line",
        "RateCut.Ports.miss",
        "RateCut.Frames3.four",
        "RateCut.arcs",
        "RateCut.Graph.Covered",
        "RateCut.Graph.reciprocal",
        "RateCut.Fraction.Forces",
        "RateCut.Graph.aboveTwo",
        "RateCut.Board.compress",
        "RateCut.Board.directedThree",
        "RateCut.Board.symmetricThree",
        "RateCut.Board.undirected",
        "RateCut.Block.Rate",
        "RateCut.Board.reduce",
        "RateCut.Board.core",
        "RateCut.Board.doubleAt",
        "RateCut.Board.unicast",
        "RateCut.Clones.miss",
        "RateCut.Graph.board",
        "RateCut.Box",
        "RateCut.Box.Meets",
        "RateCut.Block.cols",
        "RateCut.Block.dim",
        "RateCut.Block.Realizes",
        "RateCut.Block.Family",
        "RateCut.Block.Scalar",
        "RateCut.Graph.Ordered",
        "RateCut.Graph.HasOrder",
        "RateCut.Graph.Maximum",
        "RateCut.Graph.PMlow",
        "RateCut.Graph.linear_comparison",
        "RateCut.Graph.directAbove",
        "RateCut.Board.directedAt",
        "RateCut.Graph.PairResult",
        "RateCut.Goal.part",
        "RateCut.Graph.AllLinear",
        "RateCut.Cert.Promise.Knows",
        "RateCut.Cert.Promise.Acyclic",
        "RateCut.Cert.Promise.acyclicOrder",
        "RateCut.Cert.Promise.polymatroid",
        "RateCut.Cert.Promise.Holds",
        "RateCut.Source.Hard",
        "RateCut.Cert.matrix",
        "RateCut.Cert.Published.dual",
        "RateCut.Cert.Published.ordinary",
        "RateCut.Cert.Published.represents",
        "RateCut.Cert.Rates.rate",
        "RateCut.Cert.Strict.Linear",
        "RateCut.Cert.Strict.Covered",
        "RateCut.Cert.Strict.Tested",
        "RateCut.Cert.Strict.Uniform",
        "RateCut.Cert.Paper.Objectives",
        "RateCut.Cert.Separate.Class",
        "RateCut.Cert.Separate.Inseparable",
        "RateCut.Cert.DiagramCode.Input",
        "RateCut.Cert.Separate.TorsionFree",
        "RateCut.Force.hamming",
        "RateCut.Force.SoficGroup",
        "RateCut.Force.GroupTheorem",
        "RateCut.Optima.Sends",
    ]
    for name in displays:
        attr = re.escape("@[irreducible] ") if name == "RateCut.Board.reduce" else ""
        pattern = "^" + attr + r"(?:noncomputable )?(?:structure|inductive|def) " + re.escape(name) + r"\s"
        require(sum(bool(re.match(pattern, row)) for row in statements) == 1, "definition " + name)


def negative(files, manifest):
    deps = "evidence/dependencies.txt"
    stmt = "evidence/statements.txt"
    changes = [
        ("changed source", "Threshold/RateUniversal.lean", b"\n", False),
        ("missing module", "Threshold/RateClones.lean", None, True),
        ("extra object", "untracked.olean", b"object", True),
        ("missing root", deps, b"\n".join(files[deps].splitlines()[:-1]), True),
        ("additional axiom", deps, files[deps].replace(b"Quot.sound", b"Quot.sound, sorryAx"), True),
        ("missing statement", stmt, files[stmt].replace(b"RateCut.Board.universal_iff ",
            b"RateCut.Board.invalid "), True),
        ("missing operational definition", stmt, files[stmt].replace(b"def RateCut.Valid ",
            b"def RateCut.NotValid "), True),
        ("missing field convention", stmt, files[stmt].replace(b"def RateCut.Fields.AnyAt ",
            b"def RateCut.Fields.FixedAt "), True),
        ("missing symmetric endpoint", stmt, files[stmt].replace(b"RateCut.Board.joint ",
            b"RateCut.Board.incomplete "), True),
        ("missing input bridge", stmt, files[stmt].replace(b"RateCut.Graph.transfer ",
            b"RateCut.Graph.conditional "), True),
        ("missing encoder predicate", stmt, files[stmt].replace(b"def RateCut.Block.Rate ",
            b"def RateCut.Block.Missing "), True),
        ("missing joint promise", stmt, files[stmt].replace(b"RateCut.Graph.threshold_pair ",
            b"RateCut.Graph.missing "), True),
        ("missing field family", stmt, files[stmt].replace(b"def RateCut.Block.Family ",
            b"def RateCut.Block.other "), True),
        ("missing maximum definition", stmt, files[stmt].replace(b"def RateCut.Graph.Maximum ",
            b"def RateCut.Graph.removed "), True),
        ("missing algorithm", stmt, files[stmt].replace(b"RateCut.Cert.Paper.change_of_threshold ",
            b"RateCut.Cert.Paper.missing "), True),
        ("missing external input", stmt, files[stmt].replace(b"def RateCut.Force.GroupTheorem ",
            b"def RateCut.Force.missing "), True),
        ("missing linear extraction", "Threshold/RankExtract.lean", None, True),
        ("wrong release version", "lakefile.toml",
            files["lakefile.toml"].replace(b'2.1.0', b'0.0.0'), True),
        ("wrong toolchain", "lean-toolchain", b"leanprover/lean4:v4.34.0", True),
        ("wrong Mathlib", "lake-manifest.json",
            files["lake-manifest.json"].replace(MATHLIB.encode(), b"0" * 40), True),
    ]
    for label, name, replacement, rehash in changes:
        bad = files.copy()
        if replacement is None:
            del bad[name]
        else:
            bad[name] = replacement
        require(bad != files, "inactive test " + label)
        try:
            audit(bad, digest(bad) if rehash else manifest)
        except Invalid as e:
            print("rejected", label, "—", e)
        else:
            raise Invalid("accepted " + label)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="only check files and saved reports")
    args = parser.parse_args()
    files = inventory(ROOT)
    manifest = (ROOT / "SHA256SUMS").read_text()
    audit(files, manifest)
    negative(files, manifest)
    print("PASS release inventory and damage tests", flush=True)
    if args.audit:
        print("Saved evidence only. No proof build or kernel replay.")
        return
    require("LEAN_PATH" in os.environ, "use lake env python3 -B verify.py")
    subprocess.run([sys.executable, "-B", "scripts/examples.py"], cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", "scripts/lean.py"], cwd=ROOT, check=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit("FAIL: " + str(exc))
