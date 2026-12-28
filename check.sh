#!/bin/bash
# One-command check for the sparse-quantization result.
# Compare two solvers and a separate search over cut sequences.
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")/code"
python3 -B dp.py        # recursive first-cut DP, infinite tail by moments; writes dp.txt
python3 -B masks.py     # independent: pairwise distances + cut masks + tail recurrence
cmp dp.txt ../data/dp.txt
python3 -B audit.py
echo "OK: all checks pass."
