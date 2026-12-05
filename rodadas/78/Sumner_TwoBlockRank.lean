import Sumner_LeafCovers

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Blocks
open Finset
open scoped Classical
variable {L V : Type} [Fintype L]

private theorem omit_avoid (t : L → Finset V) (C : Finset L) (A : Finset V) :
    omit (avoid t A) C = avoid (omit t C) A := by
  classical
  funext l
  by_cases h : l ∈ C <;> simp [omit,avoid,h]

/-- Two groups of identical rows have disjoint pools covering all eligible sites.
All other rows may be completely arbitrary and may change their assignment. -/
theorem two_blocks (t : L → Finset V) (P M : Finset L) (A B : Finset V)
    (groups : Disjoint P M) (sides : Disjoint A B)
    (pos : ∀ l ∈ P, t l = A) (neg : ∀ l ∈ M, t l = B)
    (within : ∀ l, t l ⊆ A ∪ B) :
    let O := omit (omit t P) M
    rank t = min (min (P.card + M.card + rank O) (A.card + M.card + rank (avoid O A)))
      (min (B.card + P.card + rank (avoid O B)) (A ∪ B).card) := by
  classical
  let O := omit (omit t P) M
  have onM (l) (hl : l ∈ M) : omit t P l = B := by
    have off : l ∉ P := fun h => disjoint_left.mp groups h hl
    simp [omit,off,neg l hl]
  have offA (l) (hl : l ∈ M) : avoid (omit t P) A l = B := by
    ext v
    simp only [avoid,onM l hl,mem_sdiff]
    exact ⟨And.left,fun hv => ⟨hv,fun ha => disjoint_left.mp sides ha hv⟩⟩
  have rest (l) : O l ⊆ A ∪ B := by
    by_cases hp : l ∈ P <;> by_cases hm : l ∈ M <;> simp [O,omit,hp,hm,within l]
  have zero : rank (avoid (avoid O A) B) = 0 := by
    have ub := cover_bound (avoid (avoid O A) B) ∅ ∅ (by
      intro l _ v hv
      obtain ⟨va,nb⟩ := mem_sdiff.mp hv
      obtain ⟨old,na⟩ := mem_sdiff.mp va
      exact False.elim ((mem_union.mp (rest l old)).elim na nb))
    simpa using ub
  have hp := one_block t P A pos
  have hm := one_block (omit t P) M B onM
  have ha := one_block (avoid (omit t P) A) M B offA
  rw [omit_avoid] at ha
  change rank (omit t P) = min (M.card + rank O) (B.card + rank (avoid O B)) at hm
  change rank (avoid (omit t P) A) = min (M.card + rank (avoid O A))
    (B.card + rank (avoid (avoid O A) B)) at ha
  change rank t = min (min (P.card + M.card + rank O) (A.card + M.card + rank (avoid O A)))
      (min (B.card + P.card + rank (avoid O B)) (A ∪ B).card)
  rw [zero,Nat.add_zero] at ha
  rw [card_union_of_disjoint sides]
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Blocks
