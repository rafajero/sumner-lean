import Sumner_TwoLeafPools

namespace SumnerLocal.Round99
open Finset

/-- The old supporters lie in the repaired free set. A one-sided change
to the neighbor set cannot invalidate a tight right quota of the repair
while the original free set still meets it. One arc reversal gives a
one-sided change (addition, deletion, or equality) in each fixed row. -/
theorem tight_pool_protection {V : Type*} [DecidableEq V]
    (F G N M : Finset V) (k : Nat) (tight : (F ∩ N).card = k)
    (shared : F ∩ N ⊆ G) (oneSided : N ⊆ M ∨ M ⊆ N)
    (original : k ≤ (F ∩ M).card) : k ≤ (G ∩ M).card := by
  rcases oneSided with grows | shrinks
  · rw [← tight]
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨shared hx,grows (mem_inter.mp hx).2⟩
  · have sub : F ∩ M ⊆ F ∩ N := inter_subset_inter (Subset.rfl) shrinks
    have eq : F ∩ M = F ∩ N := eq_of_subset_of_card_le sub (tight ▸ original)
    apply original.trans (card_le_card ?_)
    intro x hx
    exact mem_inter.mpr ⟨shared (eq ▸ hx), (mem_inter.mp hx).2⟩

/-- If two witnesses have disjoint sets of moves which invalidate them,
at least one survives any single move. -/
theorem surviving_pair {E : Type*} (a b : E → Prop) (ha hb : Set E)
    (ca : ∀ e, ¬ a e → e ∈ ha) (cb : ∀ e, ¬ b e → e ∈ hb)
    (apart : Disjoint ha hb) (e : E) : a e ∨ b e := by
  classical
  by_contra h
  exact Set.disjoint_left.mp apart (ca e (fun t => h (Or.inl t))) (cb e (fun t => h (Or.inr t)))

set_option linter.hashCommand false
#print axioms tight_pool_protection
#print axioms surviving_pair
end SumnerLocal.Round99
