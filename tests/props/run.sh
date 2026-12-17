#!/bin/sh
# tests/props/run.sh -- property-based and metamorphic tests of the Lean checker
# (segprop, PropTest.lean) over examples/*.seg and the developments in domain/.
# Builds nothing: run `lake build` first.
#
#   tests/props/run.sh            examples and domain developments
#   SEGPROP_CORE=1 tests/props/run.sh    also core/All.seg (several minutes)
#   SEGPROP_MAX=N                 declarations (pairs, triples) sampled per property (default 200)
#
# Prints each file's summary and every violation; exits 1 when a property is violated.
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
SEGPROP="$ROOT/.lake/build/bin/segprop"
MAX=${SEGPROP_MAX:-200}
if [ ! -x "$SEGPROP" ]; then echo "no $SEGPROP: run lake build" >&2; exit 2; fi
files="$ROOT/examples/*.seg $ROOT/domain/*/All.seg"
if [ -n "$SEGPROP_CORE" ]; then files="$files $ROOT/core/All.seg"; fi
total=0; bad=0; nfiles=0
all=$(mktemp); trap 'rm -f "$all"' EXIT
for f in $files; do
  [ -f "$f" ] || continue
  nfiles=$((nfiles + 1))
  rel=${f#"$ROOT"/}
  limit=300; case "$rel" in core/*) limit=1500;; esac
  out=$(cd "$(dirname "$f")" && timeout "$limit" "$SEGPROP" "$(basename "$f")" --max "$MAX" 2>&1)
  code=$?
  printf '%s\n' "$out" >> "$all"
  v=$(printf '%s\n' "$out" | sed -n 's/.* \([0-9][0-9]*\) violations, .*/\1/p' | tail -1)
  if [ -z "$v" ]; then
    echo "$rel: segprop did not finish (exit $code)"
    printf '%s\n' "$out" | tail -5
    bad=$((bad + 1)); continue
  fi
  total=$((total + v))
  if [ "$v" -gt 0 ]; then
    bad=$((bad + 1))
    printf '%s\n' "$out" | sed "s|^All.seg|$rel|; s|^$(basename "$f")|$rel|"
  else
    printf '%s\n' "$out" | tail -1 | sed "s|^All.seg|$rel|; s|^$(basename "$f")|$rel|"
  fi
done
echo "per property, over all files:"
awk '/^  [a-z+-]*: [0-9]* passed, [0-9]* violated, [0-9]* skipped/ {
       p = $1; sub(":", "", p)
       if (!(p in seen)) { seen[p] = 1; order[++n] = p }
       pass[p] += $2; viol[p] += $4; skip[p] += $6 }
     END { for (i = 1; i <= n; i++) { p = order[i]
             printf "  %-14s %6d passed %4d violated %6d skipped\n", p, pass[p], viol[p], skip[p] } }' "$all"
echo "segprop: $nfiles files, $total violations, $bad files with problems"
[ "$bad" -eq 0 ]
