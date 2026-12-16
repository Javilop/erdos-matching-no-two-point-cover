"""Quick audit for matching number two without a two-point cover.

Run from a fresh release with Python 3.11+. This compares source files,
publication records and finite numbers. Building Lean remains a separate step.
"""
import argparse
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EV = ROOT / "evidence"
MAIN = "Three.FK."
REVIEW = MAIN + "Review."
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inventory():
    names = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        sha, name = line.split("  ", 1)
        p = (ROOT / name).resolve()
        require(p.is_relative_to(ROOT) and p.is_file(), "Missing file " + name)
        require(name not in names and digest(p) == sha, "Duplicate or changed file " + name)
        names.add(name)
    required = {"paper.pdf", "paper.tex", "formal/MainFK.lean", "review/CheckConjecture.lean",
                "verification.json", "formal/Axiomas.txt", ".github/workflows/lean.yml"}
    require(required <= names, "Incomplete checksums")
    print("Release files checked", len(names), flush=True)


def maximum_from_constructions(n, r):
    # Directly count A_i by the number of points in [3i-1].
    values = {}
    for i in range(2, r + 1):
        values[i] = sum(comb(3*i - 1, t) * comb(n - 3*i + 1, r - t)
                        for t in range(i, r + 1))
    hm = comb(n, r) - comb(n-2, r) + 1 - comb(n-r-2, r-1)
    return max(hm, *values.values()), hm, values


def boundaries():
    ends = {2: 8, 3: 12, 4: 15, 5: 17}
    exceptions = []
    checked = 0
    for r in range(2, 31):
        for n in range(3*r, 5*r+1):
            best, hm, values = maximum_from_constructions(n, r)
            if n == 3*r:
                claimed = comb(3*r-1, r)
            elif n < ends.get(r, 3*r+1):
                claimed = comb(n, r) - comb(n-5, r) - 5*comb(n-5, r-1)
                require(claimed > hm, "Incorrect strict comparison")
                exceptions.append((r, n))
            else:
                claimed = hm
            require(best == claimed, f"Bad transition n={n}, r={r}")
            checked += 1
    require(exceptions == [(2, 7), (3, 10), (3, 11), (4, 13), (4, 14), (5, 16)],
            "Unexpected exceptional pair")
    print("Compared every construction in", checked, "test cases.", flush=True)
    for n, r, correct in [(16, 5, 2256), (17, 5, 2976), (22, 7, 91309),
                          (25, 8, 584827), (28, 9, 3758041), (31, 10, 24229778)]:
        best, _, _ = maximum_from_constructions(n, r)
        require(best == correct, "Incorrect example")
        print(f"n={n} r={r} maximum={best:,}", flush=True)


def source_reports():
    proof = json.loads((ROOT / "verification.json").read_text())
    require(proof["status"] == "all local theorem checks passed", "Incomplete proof")
    records = proof["evidence"]
    again = json.loads((EV / "rebuild" / "build.json").read_text())
    require(len(records) == 2237 and records.keys() == again.keys(), "Module inventory")
    for name in sorted(records):
        for key in ["source", "axioms"]:
            require(records[name][key] == again[name][key], f"Build mismatch {name} {key}")
    focus = (EV / "rebuild" / "main-results.txt").read_text().splitlines()
    for suffix in ["bases", "conjecture_three_s_two", "maximum_exact", "maximum_restricted",
                   "boundary", "extremizers", "labelled", "example16", "example17",
                   "example22", "example25", "example28", "example31"]:
        line = f"'{MAIN}{suffix}' depends on axioms: " + AXIOMS
        require(focus.count(line) == 1, "Missing main declaration " + line)
    bridge = (EV / "rebuild" / "CheckConjecture.txt").read_text().splitlines()
    for suffix in ["admissible_Ai", "equality", "conjecture_three_matching_two"]:
        line = f"'{REVIEW}{suffix}' depends on axioms: " + AXIOMS
        require(bridge.count(line) == 1, "Missing comparison " + line)
    files = json.loads((ROOT / "provenance.json").read_text())["source_modules"]
    require(len(files) == 34, "Provenance inventory")
    for name, row in files.items():
        require((records[name]["source"] != row["original"]) == row["modified"], name)
    print("Build records agree on source hashes and axiom lists.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="omit online definition comparison")
    parser.add_argument("-j", default=1, type=int, help="workers for integer checks")
    args = parser.parse_args()
    inventory()
    boundaries()
    source_reports()
    if not args.offline:
        subprocess.run([sys.executable, "-B", "formal/cotejar.py"], cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", "check.py", "-j", str(args.j)], cwd=ROOT, check=True)
    print("Quick audit passed. Use the Lean workflow for a fresh proof build.", flush=True)


if __name__ == "__main__":
    main()
