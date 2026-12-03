#!/usr/bin/env bash
set -eu
# Run with lake env bash ../13/recheck.sh from rodadas/09.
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
build "$here" Sumner_MixedCentre
build "$here" Sumner_MixedSharp
build "$here" Sumner_LeafOrientations
lean -DwarningAsError=true "$here/Sumner_Audit13.lean"
lean -DwarningAsError=true --run "$here/Sumner_Replay13.lean"
c++ -std=c++17 -O2 "$here/check_pairs.cpp" -o "$out/check_pairs"
"$out/check_pairs"
