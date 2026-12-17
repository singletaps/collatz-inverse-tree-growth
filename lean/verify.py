"""Audit package contents and optionally rebuild or replay in Lean.

Use python3 -B verify.py --build --kernel after populating dependency caches.
All subprocess failures propagate. No toolchain installation is attempted.
"""
import collections
import hashlib
from pathlib import Path
import re
import subprocess
import os
import argparse

root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser()
parser.add_argument("--build", action="store_true")
parser.add_argument("--kernel", action="store_true")
args = parser.parse_args()

def require(ok, message):
    if not ok:
        raise SystemExit(message)

hashes = Path("SHA256SUMS")
if hashes.exists():
    for ln in hashes.read_text(encoding="utf-8").splitlines():
        key, name = ln.split("  ", 1)
        require(hashlib.sha256(Path(name).read_bytes()).hexdigest() == key, "Mismatch " + name)
    print("Package hashes OK")

modules = sorted(Path("Ternary").glob("*.lean"))
sources = modules + [Path("Ternary.lean"), Path("Audit.lean")]
flags = re.compile(r"\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx)\b")
total = 0
for f in sources:
    text = f.read_text(encoding="utf-8")
    require(not flags.search(text), "Unexpected source token " + str(f))
    total += len(text.splitlines())
print("Lean files", len(sources), "lines", total, "implementation modules", len(modules))
audit = Path("Audit.lean").read_text(encoding="utf-8")
requests = re.findall(r"^#print axioms (\S+)", audit, re.M)
require(len(requests) == len(set(requests)), "Repeated audit name")
names = []
for f in modules:
    declared = re.findall(r"^(?:@\[[^]]+\] )?(?:theorem|lemma) ([^\s{]+)",
                          f.read_text(encoding="utf-8"), re.M)
    part = audit.split("-- " + f.name + "\n",1)[1].split("\n-- ",1)[0]
    requested = re.findall(r"^#print axioms (\S+)", part, re.M)
    # Compare suffixes because the local declarations can omit a namespace.
    require(len(declared) == len(requested), "Declaration count " + str(f))
    for name in declared:
        require(any(t.endswith("." + name) for t in requested), "Unaudited " + name)
    names.extend(requested)
require(set(requests) == set(names), "Audit sections do not match the implementation")
allowed = {"propext", "Classical.choice", "Quot.sound"}
def inspect(log):
    found = {}
    for row in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", row)
        require(m, "Unexpected output " + row)
        deps = set(m[2].split(", ")) if m[2] else set()
        require(deps <= allowed and m[1] not in found, "Axiom or duplicate " + row)
        found[m[1]] = tuple(sorted(deps))
    require(list(found) == requests, "Missing or unexpected names in axiom log")
    print("Checked", len(found), "theorems")
    for deps, count in collections.Counter(found.values()).most_common():
        print(count, deps)
    return found

recorded = inspect(Path("AXIOMS.txt").read_text(encoding="utf-8"))
kernel = Path("KERNEL.txt").read_text(encoding="utf-8").splitlines()
require(all("Ternary." + f.stem + " OK" in kernel for f in modules), "Incomplete kernel log")
require(not any("FAILED" in x for x in kernel), "Failed kernel replay")
print("Recorded kernel replays", len(modules))
if args.build or args.kernel:
    subprocess.run(["lake","build","Ternary"],check=True)
    out = subprocess.check_output(["lake","env","lean","Audit.lean"],encoding="utf-8")
    require(inspect(out) == recorded, "New dependency list differs")
    spec = Path("public_check.txt").read_text(encoding="utf-8")
    public = subprocess.run(["lake","env","lean","--stdin"],input=spec,encoding="utf-8",
                            stdout=subprocess.PIPE,check=True).stdout
    require("error:" not in public and "warning:" not in public, "Statement diagnostics")
    require(public.splitlines() == Path("PUBLIC.txt").read_text(encoding="utf-8").splitlines(),
            "Public declarations differ from the recorded Lean output")
    print("Public specification matched, including the fully expanded uniform statement")
if args.kernel:
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for f in modules:
        subprocess.run(["lake","env","leanchecker","-v","Ternary."+f.stem],check=True,env=env)
    print("Replayed",len(modules),"modules")
