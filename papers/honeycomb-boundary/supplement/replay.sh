#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$(pwd)
if [ -f SHA256SUMS ]; then
    if command -v shasum >/dev/null; then shasum -a 256 -c SHA256SUMS
    else sha256sum -c SHA256SUMS
    fi
fi
work=$(mktemp -d)
echo "Replaying in $work"
cp bounds.py flow.py verify.py span.py krylov.cpp modes.txt second.txt control.txt reference.json rg*.json "$work/"
cd "$work"
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
c++ -std=c++17 -O3 krylov.cpp -o krylov
c++ -std=c++17 -O3 -DPAIRED_CHECK krylov.cpp -o paired
./krylov 2 14 1000033 > second.txt
cmp second.txt "$src/second.txt"
./krylov 2 14 113 > control.txt
cmp control.txt "$src/control.txt"
if [ "${1:-}" = full ]; then
    ./krylov 2 19 > modes.txt &
    job=$!
    ./paired 2 19 1000033 > paired.txt &
    job2=$!
    python3 -B flow.py 1,32 2,32 3,32 4,32 5,32 6,32 7,25 8,25 9,25 10,25 11,25 12,25 > progress.txt
    for f in rg*.json; do cmp "$f" "$src/$f"; done
    wait "$job"
    wait "$job2"
    cmp paired.txt "$src/paired.txt"
    cmp modes.txt "$src/modes.txt"
else
    ./paired 2 14 1000033 > quick-paired.txt
    head -13 "$src/paired.txt" > paired-record.txt
    cmp quick-paired.txt paired-record.txt
    ./krylov 2 14 > quick.txt
    head -13 "$src/modes.txt" > quick-record.txt
    cmp quick.txt quick-record.txt
fi
python3 -B bounds.py > boundcheck.txt
cmp bounds.json "$src/bounds.json"
python3 -B verify.py > verify.txt
cmp verify.txt "$src/verify.txt"
python3 -B span.py > span.txt
cmp span.txt "$src/span.txt"
cat verify.txt span.txt
tail -1 boundcheck.txt
echo "Replay passed"
