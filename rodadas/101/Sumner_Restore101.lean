import Sumner_TwoLeafPools
namespace SumnerLocal.Round101
/-- Reversing a crossing arc in the favorable direction increases only its
exterior endpoint's support count, by one. This characterizes restoration
of any previously failed uniform reserve under that change. -/
theorem restore_iff {V : Type*} (d d' : V → Nat) (x : V) (k : Nat)
    (failed : ¬ ∀ y, k ≤ d y) (gain : d' x = d x + 1)
    (same : ∀ y, y ≠ x → d' y = d y) :
    (∀ y, k ≤ d' y) ↔ d x + 1 = k ∧ ∀ y, y ≠ x → k ≤ d y := by
  constructor
  · intro h
    have rest : ∀ y, y ≠ x → k ≤ d y := fun y hy => (same y hy) ▸ h y
    have deficit : ¬ k ≤ d x := by
      intro hx
      apply failed
      intro y
      by_cases hy : y = x
      · simpa [hy] using hx
      · exact rest y hy
    have := h x
    exact ⟨by omega, rest⟩
  · rintro ⟨hx, rest⟩ y
    by_cases hy : y = x
    · subst y
      omega
    · rw [same y hy]
      exact rest y hy
set_option linter.hashCommand false
#print axioms restore_iff
end SumnerLocal.Round101
