#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 verify.py
control=$(python3 verify.py --self-test)
printf '%s\n' "$control"
printf '%s\n' "$control" | grep -q 'CONTROL_OK'
status=0
fault=$(python3 verify.py --planted-fault 2>&1) || status=$?
printf '%s\n' "$fault"
test "$status" -eq 10
printf '%s\n' "$fault" | grep -q 'VIOLATION:'
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Erdos711/*.lean | sort -u)
lake build
lake build Erdos711.Main Erdos711.UpstreamCheck
