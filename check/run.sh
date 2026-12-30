#!/usr/bin/env bash
# Checks the proof with two kernels that share no code. Needs elan (https://github.com/leanprover/elan),
# git, and about 7 GB of disk for the compiled Mathlib. The checks themselves take about a minute.
set -euo pipefail
cd "$(dirname "$0")/.."
[ "${1:-}" = "--no-cache-get" ] || lake exe cache get
BIN="$(lake env lean --print-prefix)/bin"
THEOREMS="selectionsExtend_compact_closed_iff question_26 question_27 question_28 question_29
  question_30 question_31 question_32 question_33"

echo "== 1. Lean: compile the file and print the axioms"
lake build
echo "== 2. Lean's own kernel again, reading the compiled file (leanchecker-paranoid)"
lake env "$BIN/leanchecker-paranoid" CompactToClosed
echo "accepted"
echo "== 3. nanoda, an independent kernel written in Rust, on the exported proof"
lake env "$BIN/leanexport" CompactToClosed -- $THEOREMS > check/export.ndjson
: > check/nanoda_statements.txt
"$BIN/nanoda_bin" check/nanoda.json
echo "The statements as nanoda reads them are in check/nanoda_statements.txt"
