#!/usr/bin/env bash
set -eu
# Run inside the Lake environment of ../09 (Lean 4.8.0).
round11=$(cd "$(dirname "$0")" && pwd)
round09=$(cd "$round11/../09" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true --root="$round09" -o "$out/Sumner_MixedBrooms.olean" "$round09/Sumner_MixedBrooms.lean"
for mod in Sumner_ReversedSpine Sumner_ReversedSharp Sumner_ReversedSmall; do
  lean -DwarningAsError=true --root="$round11" -o "$out/$mod.olean" "$round11/$mod.lean"
done
lean -DwarningAsError=true "$round11/Sumner_Audit11.lean"
lean -DwarningAsError=true --run "$round11/Sumner_Replay11.lean"
c++ -std=c++17 -O2 "$round11/check_endpoints.cpp" -o "$out/check_endpoints"
"$out/check_endpoints"
