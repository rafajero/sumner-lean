# Local reconstruction lemmas for Sumner’s tournament conjecture

Lean proofs shared by [@rafajero](https://github.com/rafajero) on the [Left to Solve problem board](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1091837). The notes are 1091838 and 1092065 for opposite stars, and 1091883 for the double-broom reconstruction. These are contributions to the open problem. Mathematical priority is unclaimed.

## Opposite pendant stars

Take two disjoint blocks of size r ≥ 3. Keep one centre in each, require the left centre to send edges to its leaves and the right centre to receive edges from its leaves, and allow equal numbers of leaves to change blocks. Regardless of the internal tournaments, r² − r + 1 cross edges directed from left to right guarantee a packing. For each r, a pair with r² − r such edges fails. The files OppositeStars.lean and OppositeStarsLowerBound.lean give both proofs and can be built separately from the double-broom results.

## A four-vertex spine

Let n = k + 6. Take c → p → g ← h, with two additional leaves x,y receiving edges from c, and k leaves at h. The first r of those k leaves point into h and the remaining leaves point out. Flatten the cherry at c by replacing c → x,y with x,y → p.

Given a copy of the flattened tree and n − 2 unused vertices in a tournament, MixedLeaves.in_host reconstructs the original for 0 ≤ r ≤ min(3,k). It constructs an injective map preserving all the specified arcs. After the fixed-g reconstruction fails, MixedLeaves.pinned_iff characterises when h can occupy the old g by the supply of distinct in-neighbours there. Boundary.four_blocks_both exhibits, at each n ≥ 10 with four incoming leaves, a tournament and a flattened copy where neither the old p nor the old g can receive h. This leaves other positions available for investigation.

Existence of the initial flattened copy in an arbitrary tournament of order 2n − 2 uses the published theorem of Reid and Wormald on oriented caterpillars of diameter at most four. That input is external to these Lean files. For background see [Havet and Thomassé](https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf). Related community notes are #1041410 on restoration from marked triples and #1065990 on four-vertex-spine double brooms.

## Reproduce

The five modules were compiled on Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6). The opposite-star files use Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. The three double-broom files use only Lean and one another. Run these commands in a checkout of the pinned Mathlib with its dependencies available, replacing the path with the directory containing these sources.

```bash
set -eu
proofdir=/absolute/path/to/these/files
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$proofdir:$mathlib_path"
for mod in OppositeStars OppositeStarsLowerBound Sumner_PaiParaAvo Sumner_SegundaCopia Sumner_FolhasMistas; do
  lean --root="$proofdir" -DwarningAsError=true -o "$proofdir/$mod.olean" "$proofdir/$mod.lean"
  LEAN_NUM_THREADS=1 leanchecker "$mod"
done
```

AUDIT.txt lists the transitive dependencies reported by Lean. Only propext, Classical.choice and Quot.sound occurred. SHA256SUMS identifies the source files in this distribution.
