"""Rebuild all local Lean modules, or inspect the archived record without running Lean."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def check_files(manifest, inventory):
    expected = set()
    for line in Path(manifest).read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(name in inventory and name not in expected, f"unexpected file {name}")
        expected.add(name)
        require(sha256(Path(name).read_bytes()).hexdigest() == digest, f"hash mismatch {name}")
    require(expected == inventory, f"incomplete inventory {inventory-expected}")
    print("Hash check passed", manifest, len(expected), flush=True)


def sources():
    return {str(p) for pattern in ("lean/*.lean","lean/*.sh","scripts/*.py")
            for p in Path(".").glob(pattern)} | {
                "verify.py","lean-toolchain","lakefile.toml","lake-manifest.json"}


def modules():
    script = Path("lean/check.sh").read_text()
    order = script.split("modules=(\n",1)[1].split("\n)",1)[0].split()
    require(len(set(order))==len(order) and {f"lean/{m}.lean" for m in order}
            == {s for s in sources() if s.endswith(".lean")}, "module inventory")
    return order


def audit(log):
    order = modules()
    expected = []
    for m in order:
        names = re.findall(r"^#print axioms (\S+)$",Path(f"lean/{m}.lean").read_text(),re.M)
        require(names, f"no axiom reports for {m}")
        expected.extend(names)
    require(f"Checked {len(order)} modules and {len(expected)} axiom reports." in log,
            "missing summary")
    require(re.findall(r"^Checking lean/(.*)\.lean$",log,re.M)==order,"check order")
    found = []
    for line in log.splitlines():
        if line.startswith("'"):
            match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.+)\]|does not depend on any axioms)",line)
            require(match, "bad report")
            found.append(match[1])
            if match[2]:
                require(set(match[2].split(", ")) <= ALLOWED,"unexpected axiom")
    require(found == expected and not re.search("warning:|error:|sorryAx",log),"incomplete or suspect record")
    print("Axiom inventory matches", len(order), len(found), flush=True)


def dependencies(env):
    base = os.environ.get("MATHLIB_PACKAGES")
    if base:
        path = Path(base).resolve()
    else:
        subprocess.run(["lake","exe","cache","get"],env=env,check=True)
        path = ROOT/".lake"/"packages"
    paths = []
    for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        repo = path/p["name"]
        rev = subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],text=True).strip()
        require(rev==p["rev"], f"commit mismatch {p['name']}")
        print(p["name"],rev,flush=True)
        paths.append(str(repo/".lake/build/lib/lean"))
    # A read-only binary mirror may be used for I/O locality. A separate
    # audit must establish that it is a faithful copy of the checked cache.
    env["LEAN_PATH"] = env.get("LEAN_BINARY_MIRROR") or os.pathsep.join(paths)


def run(cmd,env):
    result = subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(result.stdout,end="",flush=True)
    result.check_returncode()
    return result.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=("all","records","examples","lean"))
    mode = ap.parse_args().mode
    require(__debug__, "run without -O")
    print(sys.version,flush=True)
    check_files("evidence/source.sha256",sources())
    if mode=="records":
        check_files("evidence/records.sha256",{"evidence/replay.log","evidence/source.sha256",
                    "README.md","VERIFY.md","AI_USE.md"})
        audit(Path("evidence/replay.log").read_text())
        print("Stored records only. No fresh proof or example.")
        return
    env = dict(os.environ)
    env.pop("LEAN_PATH",None)
    env.pop("PYTHONOPTIMIZE",None)
    if mode in ("all","lean"):
        dependencies(env)
        with tempfile.TemporaryDirectory() as scratch:
            env["TMPDIR"]=scratch
            audit(run(["bash","lean/check.sh"],env))
        env.pop("TMPDIR",None)
    if mode in ("all","examples"):
        for script in ("examples","diagnostics"):
            run([sys.executable,"-B","scripts/"+script+".py"],env)
    check_files("evidence/source.sha256",sources())
    print("Fresh checks passed",mode)


if __name__=="__main__":
    main()
