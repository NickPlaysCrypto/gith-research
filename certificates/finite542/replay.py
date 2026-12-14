"""Rebuild the exact finite-range proof inside the pinned formal-conjectures lake environment."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
PARENT = "OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3"
EXPECTED = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=3)
args = parser.parse_args()
if args.jobs < 1:
    parser.error("--jobs must be positive")
os.chdir(ROOT)
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(ROOT), env.get("LEAN_PATH", "")])
deps = json.loads((ROOT / "deps.json").read_text())
deps["Core0"] = [PARENT]
deps[PARENT] = []
deps["Audit"] = ["Conclusion"]
logs = ROOT / "logs"
logs.mkdir(exist_ok=True)

def check(module):
    name = Path(*module.split("."))
    src = name.with_suffix(".lean")
    out = name.with_suffix(".olean")
    log = logs / (module + ".log")
    result = subprocess.run(["lean", "-j1", "-DElab.async=false", "-o", out, src],
                            env=env, capture_output=True, text=True)
    messages = result.stdout + result.stderr
    log.write_text(messages)
    if result.returncode or not out.is_file() or "declaration uses `sorry`" in messages:
        raise RuntimeError(f"{module} failed. See {log}")
    if module in ("Conclusion", "Audit") and EXPECTED not in messages.splitlines():
        raise RuntimeError(f"Unexpected axiom audit. See {log}")

checked = set()
remaining = set(deps)
running = {}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while remaining or running:
        for module in sorted(remaining):
            if len(running) >= args.jobs:
                break
            if set(deps[module]) <= checked:
                remaining.remove(module)
                running[pool.submit(check, module)] = module
        if not running:
            raise RuntimeError("Dependency cycle or missing module")
        done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
        for task in done:
            task.result()
            module = running.pop(task)
            checked.add(module)
            print(f"{len(checked)}/{len(deps)}  {module}", flush=True)
print(EXPECTED)
