"""Compile local modules from source and replay each against its imports."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

jobs = int(os.environ.get("JOBS", "2"))
imports = [str(Path(p).resolve()) for p in os.environ["MATHLIB_PATH"].split(os.pathsep) if p]
os.chdir("lean")
sources = {f.stem: f.read_bytes() for f in sorted(Path(".").glob("*.lean"))}
deps = {name: set(re.findall(r"^import (\w+)$", data.decode(), re.M)) & sources.keys()
        for name, data in sources.items()}
claims = {"Main": "arithmetic_broadcast", "SquareRate": "square_rate"}


def run(*args):
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.stdout:
        print(proc.stdout, end="")
    proc.check_returncode()
    return proc.stdout


def compile_module(name):
    output = run("lean", "-DwarningAsError=true", "-o", f"{out}/{name}.olean", f"{name}.lean")
    if "sorryAx" in output:
        raise RuntimeError(f"Placeholder proof in {name}")
    if name in claims:
        expected = (f"'ArithmeticBroadcast.{claims[name]}' depends on axioms: "
                    "[propext, Classical.choice, Quot.sound]")
        if expected not in output.splitlines():
            raise RuntimeError(f"Unexpected axiom report in {name}")


with TemporaryDirectory() as out, ThreadPoolExecutor(max_workers=jobs) as pool:
    os.environ["LEAN_PATH"] = os.pathsep.join([out, *imports])
    pending, built, running, replay = set(sources), set(), {}, []
    while pending or running or replay:
        for name in sorted(pending):
            if len(running) >= jobs:
                break
            if deps[name] <= built:
                pending.remove(name)
                running[pool.submit(compile_module, name)] = name
        while replay and len(running) < jobs:
            running[pool.submit(run, "leanchecker", "-v", replay.pop())] = None
        if not running:
            raise RuntimeError(f"Unresolved dependencies: {pending}")
        for future in wait(running, return_when=FIRST_COMPLETED).done:
            future.result()
            name = running.pop(future)
            if name:
                built.add(name)
                replay.append(name)

for name, data in sources.items():
    if data != Path(f"{name}.lean").read_bytes():
        raise RuntimeError(f"Source changed during verification: {name}")
    print(f"{sha256(data).hexdigest()}  lean/{name}.lean")
print(f"Compiled and replayed {len(sources)} modules. Axiom checks passed for both claims.")
