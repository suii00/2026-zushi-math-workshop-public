#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
export LEAN_PATH="$PWD/.build${LEAN_PATH:+:$LEAN_PATH}"

printf '$ lean --version\n'
lean --version
printf '\n$ python3 verify_small.py\n'
python3 verify_small.py
printf '\n$ lean -o .build/GaleLowerBound.olean GaleLowerBound.lean\n'
/usr/bin/time -f 'elapsed=%e maxrss=%MKB' \
  lean -o .build/GaleLowerBound.olean GaleLowerBound.lean
printf '\n$ lean -o .build/GaleThree.olean GaleThree.lean\n'
/usr/bin/time -f 'elapsed=%e maxrss=%MKB' \
  lean -o .build/GaleThree.olean GaleThree.lean
printf '\n$ lean -o .build/GaleFive.olean GaleFive.lean\n'
/usr/bin/time -f 'elapsed=%e maxrss=%MKB' \
  lean -o .build/GaleFive.olean GaleFive.lean
