#!/usr/bin/env bash
set -eu
# Run with lake env bash ../12/recheck.sh from rodadas/09.
here=$(cd "$(dirname "$0")" && pwd)
sibling=$(dirname "$here")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
build() {
    lean -DwarningAsError=true --root="$1" -o "$out/$2.olean" "$1/$2.lean"
}
build "$sibling/09" Sumner_MixedBrooms
build "$sibling/11" Sumner_ReversedSpine
build "$sibling/11" Sumner_ReversedSharp
build "$here" Sumner_OneInward
build "$here" Sumner_OneInwardSharp
lean -DwarningAsError=true "$here/Sumner_Audit12.lean"
lean -DwarningAsError=true --run "$here/Sumner_Replay12.lean"
c++ -std=c++17 -O2 "$here/check_endpoints.cpp" -o "$out/check_endpoints"
"$out/check_endpoints"
