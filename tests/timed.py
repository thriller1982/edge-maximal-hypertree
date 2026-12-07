"""Use a fresh process per subprocess to measure its wall time and Linux RSS."""
import resource
import subprocess
import sys
import time

name, command = sys.argv[1], sys.argv[2:]
start = time.monotonic()
proc = subprocess.run(command, check=False)
peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f"module={name} seconds={time.monotonic()-start:.3f} peak_rss_kib={peak}", flush=True)
sys.exit(proc.returncode)
