import Sumner_TwoLeafPools

namespace SumnerLocal.ThreeArmBounds.Round92
open Finset
open scoped Classical

/-- N consists of free neutral sites. X,Y are its sites compatible with the
two adjacent spine arcs. A,B are the current free pools; t is the occupied
site being released, with eligibility L,R. The chosen neutral site is
removed from both pools explicitly. -/
theorem repair_of_degree_sum {V : Type} [DecidableEq V]
    (A B L R N X Y : Finset V) (t : V) (r s : ℕ)
    (left : r ≤ A.card) (right : s ≤ B.card) (gap : r+s ≤ (A∪B).card+1)
    (used : t ∉ A∪B) (useful : t ∈ L∪R)
    (neutral : Disjoint N (A∪B)) (hx : X ⊆ N) (hy : Y ⊆ N)
    (degree : N.card < X.card + Y.card) :
    ∃ w ∈ X ∩ Y, ∃ f : Fin r ↪ V, ∃ g : Fin s ↪ V,
      (∀ i, f i ∈ (A.erase w) ∪ ({t} ∩ L)) ∧
      (∀ j, g j ∈ (B.erase w) ∪ ({t} ∩ R)) ∧ ∀ i j, f i ≠ g j := by
  classical
  have overlap : (X ∩ Y).Nonempty := by
    by_contra h
    have dis : Disjoint X Y := disjoint_left.mpr (fun a ax ay => h ⟨a,mem_inter.mpr ⟨ax,ay⟩⟩)
    have le := card_le_card (union_subset hx hy)
    rw [card_union_of_disjoint dis] at le
    omega
  obtain ⟨w,hw⟩ := overlap
  have off := disjoint_left.mp neutral (hx (mem_inter.mp hw).1)
  have wa : w ∉ A := fun h => off (mem_union_left _ h)
  have wb : w ∉ B := fun h => off (mem_union_right _ h)
  refine ⟨w,hw,?_⟩
  rw [erase_eq_of_not_mem wa,erase_eq_of_not_mem wb]
  apply TwoParents.allocate
  · exact left.trans (card_le_card (subset_union_left A _))
  · exact right.trans (card_le_card (subset_union_left B _))
  · have inc : insert t (A∪B) ⊆ (A ∪ ({t} ∩ L)) ∪ (B ∪ ({t} ∩ R)) := by
      intro x h
      rcases mem_insert.mp h with eq|ab
      · subst x
        rcases mem_union.mp useful with l|r'
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_singleton_self _,l⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨mem_singleton_self _,r'⟩))
      · rcases mem_union.mp ab with a|b
        · exact mem_union_left _ (mem_union_left _ a)
        · exact mem_union_right _ (mem_union_left _ b)
    have le := card_le_card inc
    rw [card_insert_of_not_mem used] at le
    exact gap.trans le

set_option linter.hashCommand false
#print axioms repair_of_degree_sum
end SumnerLocal.ThreeArmBounds.Round92
