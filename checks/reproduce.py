"""Run the exact computations and check the tracked transcripts and witnesses.

Only the Python standard library is needed. With --cc, also check the
independent degree enumeration using a C99 compiler (for example --cc cc).
No tracked files are overwritten.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]

def capture(args):
    return subprocess.run(args,cwd=ROOT,encoding="utf-8",stdout=subprocess.PIPE,check=True).stdout

def check(want,got):
    if want.read_text(encoding="utf-8").splitlines() != got.splitlines():
        sys.exit(f"Mismatch in {want.name}")
    print(f"Verified {want.name}",flush=True)

def main(cc):
    if not __debug__:
        sys.exit("Enable Python assertions")
    with TemporaryDirectory() as td:
        temp = Path(td)
        dest = temp/"experiments"
        shutil.copytree(ROOT/"experiments", dest,ignore=shutil.ignore_patterns("__pycache__"))
        (temp/"Subtree").mkdir()
        for gen,name in [("catalogue","Catalogue.lean"),("table","Table.lean")]:
            capture([sys.executable,str(dest/(gen+".py"))])
            check(ROOT/"Subtree"/name,(temp/"Subtree"/name).read_text(encoding="utf-8"))
        for src,log in [("exact","enumeration"),("positivity","positivity"),
                        ("laplacian","laplacian"),("degree_bounds","degree-bounds")]:
            check(ROOT/"checks"/(log+".txt"), capture([sys.executable,str(dest/(src+".py"))]))
        if cc:
            exe = temp/("audit.exe" if sys.platform=="win32" else "audit")
            subprocess.run([cc,"-O2",str(dest/"degree_audit.c"),"-o",str(exe)],check=True)
            check(ROOT/"checks"/"degree-audit.txt",capture([str(exe)]))

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cc", help="C compiler or full path to it")
    main(ap.parse_args().cc)
