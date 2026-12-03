#!/usr/bin/env bash
set -eu
# Run inside the Lake environment of ../09 (Lean 4.8.0).
round10=$(cd "$(dirname "$0")" && pwd)
round09=$(cd "$round10/../09" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true --root="$round09" -o "$out/Sumner_MixedBrooms.olean" "$round09/Sumner_MixedBrooms.lean"
lean -DwarningAsError=true --root="$round10" -o "$out/Sumner_ThreeChoices.olean" "$round10/Sumner_ThreeChoices.lean"
lean -DwarningAsError=true "$round10/Sumner_Audit10.lean"
lean -DwarningAsError=true --run "$round10/Sumner_Replay10.lean"
python3 "$round10/check_six.py"
