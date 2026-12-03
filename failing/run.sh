#!/bin/bash
# failing/run.sh -- the failing examples: each file shows one mode of
# failure.  Compare with failing/expected:   ./failing/run.sh | diff failing/expected -
# A line  -- ARGS: ..  in a file gives extra options.  Broken.seg is a helper
# (imported by import-broken.seg), not an example.
DIR=$(cd "$(dirname "$0")" && pwd)
SEG="$DIR/../.lake/build/bin/seg"
cd "$DIR"
for f in *.seg; do
  [ "$f" = Broken.seg ] && continue
  args=$(sed -n 's/^-- ARGS: //p' "$f")
  echo "== $f"
  timeout 60 "$SEG" "$f" $args 2>&1 | sed 's/, [0-9.]* s$//'
  echo "exit: ${PIPESTATUS[0]}"
done
