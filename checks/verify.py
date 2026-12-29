"""Clean the local package, rebuild it and check the axiom reports (Python 3.10+).

Run 'lake exe cache get' once after cloning. This script keeps dependencies
and regenerates no tracked files unless --record is supplied.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "checks"
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def run(*command, quiet=False):
    print("$", *command, flush=True)
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace", env={**os.environ,"NO_COLOR":"1"})
    if not quiet or result.returncode:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout

def verify(record):
    files = [ROOT/"Subtree.lean", *sorted((ROOT/"Subtree").glob("*.lean")), CHECKS/"Axioms.lean"]
    for file in files:
        if FORBIDDEN.search(file.read_text(encoding="utf-8")):
            sys.exit(f"Review forbidden declaration or proof in {file.name}")
    info = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))
    version = run("lake","env","lean","--version")
    pins = []
    for pkg in info["packages"]:
        name = pkg["name"]
        checkout = Path(info["packagesDir"]) / name
        rev = run("git","-C",str(checkout),"rev-parse","HEAD",quiet=True).strip()
        if rev != pkg["rev"]:
            sys.exit(f"Unexpected revision for {name}")
        pins.append(f"{name} {rev}")
    clean = run("lake","clean","Subtree")
    if any((ROOT/".lake"/"build").rglob("*.olean")):
        sys.exit("Project build products remained after lake clean")
    build = run("lake","build")
    if re.search(r"(?im)^(?:warning|error): (?:Subtree|checks)",build):
        sys.exit("Review Lean diagnostics")
    report = run("lake","env","lean","checks/Axioms.lean")
    required = re.findall(r"^#print axioms (\S+)",(CHECKS/"Axioms.lean").read_text(encoding="utf-8"),re.M)
    seen = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",report)
    if sorted(required) != sorted(t for t,ax in seen):
        sys.exit("Incomplete axiom audit")
    for t, ax in seen:
        if not {a.strip() for a in ax.split(",")} <= ALLOWED:
            sys.exit(f"Unexpected axiom for {t}")
    summary = f"{len(seen)} axiom reports checked. Source scan passed for {len(files)} Lean files."
    print(summary)
    if record:
        log = (version.strip()+"\n\nDependency commits\n"+"\n".join(pins)
               +"\n\n$ lake clean Subtree\n"+clean+"$ lake build\n"+build.strip()+"\n\n"+summary+"\n")
        (CHECKS/"clean-build.txt").write_text(log,encoding="utf-8",newline="\n")
        (CHECKS/"axioms.txt").write_text(report,encoding="utf-8",newline="\n")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--record",action="store_true")
    verify(ap.parse_args().record)
