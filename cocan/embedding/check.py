"""Check the embedding model with the usual seg binary and shared sources."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
cocan = here.parent
seg = os.environ.get("SEG") or shutil.which("seg")
if not seg:
    builds = list((cocan.parent / "dist-newstyle/build").glob("*/*/*/x/seg/build/seg/seg"))
    if len(builds) != 1:
        sys.exit("Set SEG to the path of the Unit seg executable.")
    seg = builds[0]

# Unit resolves all imports in the directory of the entry point.
# Local files override the corresponding originals. No source is rewritten.
with tempfile.TemporaryDirectory(prefix="cocan-embedding-") as tmp:
    sources = {f.name: f for folder in (cocan, here) for f in folder.glob("*.seg")}
    for name, source in sources.items():
        (Path(tmp) / name).symlink_to(source)
    result = subprocess.run([seg, Path(tmp) / "All.seg", *sys.argv[1:]])
    sys.exit(result.returncode)
