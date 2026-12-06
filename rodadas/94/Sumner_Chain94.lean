import Sumner_TwoLeafPools

namespace SumnerLocal.ThreeArmBounds.Round94
open Finset
open scoped Classical

/-- A row is tight if spending one of its sites violates the quota. -/
theorem erase_quota {V : Type} [DecidableEq V] (S : Finset V) (k : ℕ)
    (enough : k ≤ S.card) (w : V) :
    k ≤ (S.erase w).card ↔ (S.card = k → w ∉ S) := by
  by_cases hw : w ∈ S
  · rw [card_erase_of_mem hw]
    simp only [hw, not_true_eq_false, imp_false]
    have pos := card_pos.mpr ⟨w,hw⟩
    omega
  · simp [erase_eq_of_not_mem hw,hw,enough]

/-- Apply to six rows: the two pools and their union at the middle and
at the end of the chain. C encodes arc compatibility at both stages.
The union counts overlaps among forbidden candidates just once. -/
theorem chain_count {I V : Type} [DecidableEq V]
    (rows : Finset I) (S : I → Finset V) (k : I → ℕ) (C : Finset V)
    (enough : ∀ i ∈ rows, k i ≤ (S i).card) :
    (∃ w ∈ C, ∀ i ∈ rows, k i ≤ ((S i).erase w).card) ↔
    (C ∩ ((rows.filter (fun i => (S i).card = k i)).biUnion S)).card < C.card := by
  classical
  let bad := (rows.filter (fun i => (S i).card = k i)).biUnion S
  have ok (w : V) : (∀ i ∈ rows, k i ≤ ((S i).erase w).card) ↔ w ∉ bad := by
    constructor
    · intro h hb
      obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hb
      obtain ⟨mem,eq⟩ := mem_filter.mp hi
      exact (erase_quota _ _ (enough i mem) _).mp (h i mem) eq hw
    · intro h i hi
      apply (erase_quota _ _ (enough i hi) _).mpr
      intro eq hw
      exact h (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,eq⟩,hw⟩)
  change _ ↔ (C ∩ bad).card < C.card
  constructor
  · rintro ⟨w,hw,h⟩
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left _ _,fun eq =>
      (ok w).mp h (mem_inter.mp (eq.symm ▸ hw)).2⟩
  · intro lt
    by_contra none
    have sub : C ⊆ C ∩ bad := by
      intro w hw
      apply mem_inter.mpr
      refine ⟨hw,?_⟩
      by_contra h
      exact none ⟨w,hw,(ok w).mpr h⟩
    exact (Nat.not_le_of_lt lt) (card_le_card sub)

/-- A sufficient bound using only individual losses, even when rows overlap. -/
theorem chain_of_sum {I V : Type} [DecidableEq V] (rows : Finset I)
    (S : I → Finset V) (k : I → ℕ) (C : Finset V)
    (enough : ∀ i ∈ rows, k i ≤ (S i).card)
    (budget : (∑ i ∈ rows.filter (fun i => (S i).card = k i), (C ∩ S i).card) < C.card) :
    ∃ w ∈ C, ∀ i ∈ rows, k i ≤ ((S i).erase w).card := by
  classical
  apply (chain_count rows S k C enough).mpr
  let tight := rows.filter (fun i => (S i).card = k i)
  have sub : C ∩ tight.biUnion S ⊆ tight.biUnion (fun i => C ∩ S i) := by
    intro w hw
    obtain ⟨hc,hu⟩ := mem_inter.mp hw
    obtain ⟨i,hi,hs⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hc,hs⟩⟩
  exact lt_of_le_of_lt ((card_le_card sub).trans card_biUnion_le) budget

set_option linter.hashCommand false
#print axioms chain_of_sum
#print axioms erase_quota
#print axioms chain_count
end SumnerLocal.ThreeArmBounds.Round94
