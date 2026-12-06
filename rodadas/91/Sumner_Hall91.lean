import Sumner_Exchange90
import Sumner_TwoLeafPools

namespace SumnerLocal.ThreeArmBounds.Round91
open Finset
open scoped Classical

theorem allocation_iff {V : Type} [DecidableEq V] (A B : Finset V) (r s : ℕ) :
    (∃ f : Fin r ↪ V, ∃ g : Fin s ↪ V, (∀ i,f i ∈ A) ∧ (∀ j,g j ∈ B) ∧
      ∀ i j,f i ≠ g j) ↔ r ≤ A.card ∧ s ≤ B.card ∧ r+s ≤ (A∪B).card := by
  constructor
  · rintro ⟨f,g,hf,hg,apart⟩
    have a : univ.map f ⊆ A := by intro x h; obtain ⟨i,_,rfl⟩ := mem_map.mp h; exact hf i
    have b : univ.map g ⊆ B := by intro x h; obtain ⟨i,_,rfl⟩ := mem_map.mp h; exact hg i
    have dis : Disjoint (univ.map f) (univ.map g) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      obtain ⟨j,_,h⟩ := mem_map.mp hy
      exact apart i j h.symm
    have u := card_le_card (union_subset_union a b)
    rw [card_union_of_disjoint dis] at u
    simpa using And.intro (card_le_card a) (And.intro (card_le_card b) u)
  · rintro ⟨a,b,u⟩
    exact TwoParents.allocate A B r s a b u

/-- For each Hall row, preserving its old achievable quota and reaching a
new quota is an exact one-site test, once the core move preserves its arcs.
F contains the old free sites; w is consumed and t is released. -/
theorem swap_quota {V : Type} (row : V → Prop) (F : Finset V) {w t : V}
    (hw : w ∈ F) (ht : t ∉ F) (k : ℕ) :
    k ≤ ((insert t (F.erase w)).filter row).card ↔
    k + (if row w then 1 else 0) ≤ (F.filter row).card + (if row t then 1 else 0) := by
  have h := Pivot.Round90.swap_score (fun (_ : V) y => row y) F hw ht w
  rw [← h]
  exact Nat.add_le_add_iff_right.symm

set_option linter.hashCommand false
#print axioms allocation_iff
#print axioms swap_quota
end SumnerLocal.ThreeArmBounds.Round91
