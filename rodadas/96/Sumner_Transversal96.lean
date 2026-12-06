import Sumner_TwoLeafPools

namespace SumnerLocal.Round96
open Finset
open scoped BigOperators Classical
/-- Pointwise sharp lower bound for independent choices in disjoint blocks.
The anchor contributes a fixed score a. For an exterior x, each pick avoids x.
Disjointness is only needed when interpreting the sum as a set cardinal. -/
theorem transversal_quota {I V : Type*} [Fintype I]
    (x : V) (B : I → Set V) (edge : V → Prop) [DecidablePred edge]
    (available : ∀ i, ∃ y ∈ B i, y ≠ x) (a k : Nat) :
    (∀ f : I → V, (∀ i, f i ∈ B i ∧ f i ≠ x) →
      k ≤ a + ∑ i, (if edge (f i) then 1 else 0)) ↔
    k ≤ a + ∑ i, (if (∀ y ∈ B i, y ≠ x → edge y) then 1 else 0) := by
  classical
  let forced (i : I) := ∀ y ∈ B i, y ≠ x → edge y
  have pick (i : I) : ∃ y, (y ∈ B i ∧ y ≠ x) ∧ (edge y ↔ forced i) := by
    by_cases h : forced i
    · obtain ⟨y,hy,hx⟩ := available i
      exact ⟨y,⟨hy,hx⟩,⟨fun _ => h, fun _ => h y hy hx⟩⟩
    · change ¬ ∀ y ∈ B i, y ≠ x → edge y at h
      push_neg at h
      obtain ⟨y,hy,hx,hn⟩ := h
      exact ⟨y,⟨hy,hx⟩,⟨fun he => (hn he).elim, fun hf => hf y hy hx⟩⟩
  constructor
  · intro h
    let f := fun i => Classical.choose (pick i)
    have hp := h f (fun i => (Classical.choose_spec (pick i)).1)
    convert hp using 2
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, (Classical.choose_spec (pick i)).2, forced]
  · intro h f hf
    apply le_trans h (Nat.add_le_add_left (Finset.sum_le_sum _) _)
    intro i _
    by_cases he : ∀ y ∈ B i, y ≠ x → edge y
    · rw [if_pos he, if_pos (he (f i) (hf i).1 (hf i).2)]
    · simp [he]

set_option linter.hashCommand false
#print axioms transversal_quota
end SumnerLocal.Round96
