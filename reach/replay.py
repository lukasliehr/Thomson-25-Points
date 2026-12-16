"""Run all reach checks after the four-reference tube verification."""
from pathlib import Path
import subprocess, sys, time

if __name__=="__main__":
    root=Path(__file__).resolve().parent
    t=time.monotonic()
    for module in ['slabs.py','plane.py','switch.py','cover.py','angular.py']:
        print('Checking',module,flush=True)
        subprocess.run([sys.executable,'-B',str(root/module)],check=True)
    print(f"All reach checks passed in {time.monotonic()-t:.2f} seconds.")
