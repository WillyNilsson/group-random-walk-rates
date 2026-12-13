#!/usr/bin/env bash
# Local replay. Dependencies from the pinned public Lean and Mathlib releases.
# ChatGPT/Codex did the technical work, directed by Willy Nilsson.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
lean --version
lake --version
python3 -B check.py
mapfile -t libs < <(awk '/^import Mathlib\./{print $2}' OrderedProducts.lean WeightedCollection.lean LeadingBrackets.lean Residual.lean SortedResidual.lean BlockCoding.lean RatioRank.lean | sort -u)
if [[ "${1:-}" != --cached ]]; then lake exe cache get "${libs[@]}"; fi
lake build
log=$(mktemp)
trap 'rm -f -- "$log"' EXIT
lake env lean Target.lean | tee "$log"
python3 -B check.py --check-deps --report "$log"
for lib in RatioRank OrderedProducts WeightedCollection LeadingBrackets Residual SortedResidual BlockCoding; do
  lake env leanchecker --fresh "$lib"
  echo "Fresh kernel replay passed for $lib"
done
sha256sum OrderedProducts.lean WeightedCollection.lean LeadingBrackets.lean Residual.lean SortedResidual.lean BlockCoding.lean RatioRank.lean Target.lean lake-manifest.json lakefile.toml lean-toolchain

