"""Build the included Lean source groups in fresh directories with the pinned Lake environment."""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
F = ROOT / "formal"
TESTING = ["testing-hhw-global-invariant", "testing-stopping", "testing-escape",
           "testing-joint", "testing-sparse"]
def search(g):
    if g in {"cutoff","crossings"}:
        return [g]
    if g in TESTING:
        return TESTING[:TESTING.index(g)+1][::-1]
    return [g] if g == "lean-methods" else [g, "lean-methods"]

def plan():
    paths = {(p.relative_to(F).parts[0], ".".join(p.relative_to(F).with_suffix("").parts[1:])): p
             for p in sorted(F.rglob("*.lean"))
             if F.name == "formal" or p.relative_to(F).parts[0] in {"cutoff","crossings"}}
    edges = {}
    for (group, mod), p in paths.items():
        edges[p] = set()
        imports = re.findall(r"^(?:public |private )?import (?:all )?([\w.]+)", p.read_text(), re.M)
        for name in imports:
            if name.split(".")[0] in {"Mathlib", "Batteries", "Lean", "Init", "Std", "Qq", "Aesop"}:
                continue
            if name == "loading" and p.name == "RealQE.lean":  # English sentence in a block comment
                continue
            dep = next((paths[g,name] for g in search(group) if (g,name) in paths), None)
            if dep is None:
                raise ValueError(f"Unknown import {name} in {p}")
            edges[p].add(dep)
    return edges

def build(args, out):
    graph = plan()
    todo = set(graph)
    if args.groups:
        todo = {p for p in graph if p.relative_to(F).parts[0] in args.groups}
        if set(args.groups) - {p.relative_to(F).parts[0] for p in todo}:
            raise ValueError("unknown group")
        while any(graph[p] - todo for p in todo):
            todo |= set().union(*(graph[p] for p in todo))
    count = len(todo)
    env = os.environ.copy()
    base = env["LEAN_PATH"].split(os.pathsep)
    def run(src):
        rel = src.relative_to(F)
        group = rel.parts[0]
        target = out / rel.with_suffix(".olean")
        target.parent.mkdir(parents=True,exist_ok=True)
        lp = [str(out / g) for g in search(group)] + base
        result = subprocess.run(["lean","-j2","-s","131072","-o",str(target),str(src.relative_to(F/group))],
                    cwd=F/group,env=dict(env,LEAN_PATH=os.pathsep.join(lp)),
                    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if result.returncode or "declaration uses 'sorry'" in result.stdout:
            print("FAIL",rel,result.stdout[-1800:],flush=True)
            return False
        print("OK",rel,flush=True)
        return True
    done, active = set(), {}
    with cf.ThreadPoolExecutor(args.jobs) as pool:
        while todo or active:
            for p in sorted(todo,key=lambda x:(-sum(x in v for v in graph.values()),str(x))):
                if len(active) >= args.jobs:
                    break
                if graph[p] <= done:
                    active[pool.submit(run,p)] = p
                    todo.remove(p)
            if not active:
                break
            for f in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
                p = active.pop(f)
                if f.result():
                    done.add(p)
    print(f"{len(done)}/{count} files elaborated, {len(todo)} blocked")
    return len(done) != count

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", action="store_true", help="Include the separate cutoff and crossings projects")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("groups", nargs="*")
    args = parser.parse_args()
    if args.certificates:
        F = ROOT / "certificates"
        if not args.groups or not set(args.groups) <= {"cutoff","crossings"}:
            parser.error("choose cutoff or crossings")
    with tempfile.TemporaryDirectory() as tmp:
        raise SystemExit(build(args,Path(tmp)))
