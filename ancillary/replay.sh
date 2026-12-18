#!/bin/bash
# Run from a clean writable copy. No network or solver is used.
set -euo pipefail
cd "$(dirname "$(realpath "$0")")"
root=$PWD
ulimit -v 3890000
export TMPDIR="$PWD" LC_ALL=C.UTF-8 CUDA_VISIBLE_DEVICES='' OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset PYTHONPATH PYTHONOPTIMIZE PYTHONHOME CUBE_LIB
# Check the entire tree in isolated mode before Python can load local modules.
check_manifest() {
    python3 -IBS - <<'PY'
from pathlib import Path
import os
import re
import sys

if sys.version_info < (3, 10):
    raise SystemExit("Python 3.10 or later is required")
root = Path(".")
manifest = root / "MANIFEST"
if manifest.is_symlink() or not manifest.is_file():
    raise SystemExit("Expected a regular MANIFEST")
expected = {manifest}
for line in manifest.read_text(encoding="ascii").splitlines():
    match = re.fullmatch(r"[a-f0-9]{64}  \./([A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*)", line)
    if not match:
        raise SystemExit(f"Invalid MANIFEST line: {line!r}")
    name = match[1]
    path = Path(name)
    if path in expected or ".." in path.parts or str(path) != name:
        raise SystemExit(f"Invalid or repeated MANIFEST path: {name!r}")
    expected.add(path)
dirs = {d for p in expected for d in p.parents}
def fail(error):
    raise error
for folder, subdirs, files in os.walk(root, onerror=fail):
    for name in subdirs + files:
        path = Path(folder) / name
        if path.is_symlink() or not ((path in dirs and path.is_dir()) or
                                    (path in expected and path.is_file())):
            raise SystemExit(f"Unexpected entry: {path!s}")
PY
    sha256sum --strict --quiet -c MANIFEST
}
check_manifest
# These output paths must be absent at entry. Remove them before the final check.
outputs=("$root"/{wide/pole,prefix/verify,pole/cube.so,distant/proof/{pure.so,cube.so,prior/cube.so}})
for target in "${outputs[@]}"; do
    if [[ -e $target || -L $target ]]; then echo "Build path in use: $target" >&2; exit 1; fi
done
cleanup() {
    rm -f -- "${outputs[@]}"
}
trap cleanup EXIT
mode=${1:-all}
case $mode in all|scalar|angles|sample) ;; *) echo "Use all, scalar, angles or sample" >&2; exit 2;; esac
py() { python3 -EBSu "$@"; }
flags=(-std=c++20 -ffp-contract=off -O3 -Wall -Wextra -D_GLIBCXX_ASSERTIONS -fsanitize=signed-integer-overflow,shift,float-cast-overflow -fno-sanitize-recover=all)
shared=(-march=native -fPIC -shared)
if [[ $mode != angles ]]; then
    py li_audit.py
    (cd distant/proof && g++ "${flags[@]}" "${shared[@]}" pure.cpp -o pure.so && py pure.py)
    for script in base small screens distant poles cases; do py "scalar/$script.py"; done
    echo "PASS scalar checks and pure sign"
fi
if [[ $mode != scalar ]]; then
    count=0
    check() {
        local name=$1
        shift
        echo "Checking $name"
        py "$@"
        count=$((count+1))
    }
    cd "$root/wide"
    g++ "${flags[@]}" pole.cpp -o pole
    for file in *.json; do
        case $file in
            *28*) script=count28;;
            [xt]*) script=pole;;
            *) script=higher;;
        esac
        if [[ $mode == sample && ! $file =~ ^(e28|h23|x35b)\.json$ ]]; then continue; fi
        check "$file" "$script.py" "$file"
    done
    cd "$root/prefix"
    g++ "${flags[@]}" verify.cpp -o verify
    for file in *.json; do
        if [[ $mode == sample && $file != w22.json ]]; then continue; fi
        check "$file" verify.py "$file" 30000 7500000
    done
    cd "$root/pole"
    g++ "${flags[@]}" "${shared[@]}" cube.cpp -o cube.so
    for file in *.json; do
        if [[ $mode == sample && ! $file =~ ^(j90|m370|q73)\.json$ ]]; then continue; fi
        case $file in
            j90.json|i103.json|i123.json) opts=(0 12000000);;
            q66.json|q73.json|p90.json) opts=(10 12000000);;
            *) opts=(10);;
        esac
        check "$file" verify.py "$file" "${opts[@]}"
    done
    for dir in distant/proof/prior distant/proof; do
        cd "$root/$dir"
        g++ "${flags[@]}" "${shared[@]}" cube.cpp -o cube.so
        for file in *.json; do
            if [[ $mode == sample && ! $file =~ ^(tight16|bh)\.json$ ]]; then continue; fi
            check "$file" verify.py "$file" 20000000
        done
    done
    cd "$root"
    if [[ $mode == sample ]]; then test "$count" = 9; else test "$count" = 62; fi
    echo "PASS angular checks for $count volume rows"
fi
cleanup
trap - EXIT
check_manifest
echo "PASS $mode"
