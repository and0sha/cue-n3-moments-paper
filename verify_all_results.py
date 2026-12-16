"""Reproduce the exact identities, finite computations and numerical checks."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

if not __debug__ or sys.flags.optimize:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
root = Path(__file__).resolve().parent
tasks = ("verify_32", "verify_shifts", "elliptic", "verify_period_shifts",
         "verify_cy_period", "local_data", "gal_exterior", "geom_checks",
         "check_integer", "density", "analytic_checks", "factor_zero",
         "rad_edge", "rad", "wall", "geo_check", "arith", "geo_monodromy",
         "connections")

def run(name):
    return subprocess.run([sys.executable, "-B", "-X", "utf8", "checks/" + name + ".py"],
                          cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace")

if __name__ == "__main__":
    failed = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name, result in zip(tasks, pool.map(run, tasks)):
            print("---", name, "---")
            print(result.stdout, end="", flush=True)
            if result.returncode:
                failed.append(name)
    if failed:
        raise SystemExit("Failed: " + ", ".join(failed))
    print("All checks completed. Numerical comparisons provide evidence only.")
