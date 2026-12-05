import Sumner_FamilyPivots85

namespace SumnerLocal.ThreeArmBounds.Pivot.Round85
open MixedBrooms SinkExtension

private def schedule (r s : ℕ) : Fin 3 → Rule (whole r s) :=
  ([pivot0 r s, pivot1 r s, pivot4 r s] : List (Rule (whole r s))).get

/-- At 4 the right branch enters the pivot and the growing left branch leaves it. -/
theorem window_bound (r s M : ℕ)
    (zeroOne : max (max (2*s+19) (s+20)) (14+r+s) + (2*r+5) ≤ M)
    (oneFour : (2*s+15) + (2*r+13) ≤ M)
    (room : 2*(2*s+11)+3 ≤ M) : Universal (whole r s) M := by
  apply by_window (schedule r s) M (2*s+11) 2 (by omega)
  intro z lo hi
  by_cases left : z.val < 2*r+5
  · refine ⟨0,?_⟩
    change 2 ≤ z.val ∧ z.val + max (max (2*s+19) (s+20)) (14+r+s) < M
    omega
  by_cases mid : z.val < 2*r+13
  · refine ⟨1,?_⟩
    change 2*r+5 ≤ z.val ∧ z.val + (2*s+15) < M
    omega
  · refine ⟨2,?_⟩
    change 2*r+13 ≤ z.val ∧ z.val + max (2*s+11) (s+10) < M
    omega

theorem diagonal (t : ℕ) : Universal (whole t t) (4*t+28) := by
  apply window_bound <;> omega

theorem test_three : Universal (whole 3 3) 40 := diagonal 3

theorem incoming_side (r s : ℕ) (h : s≤r+3) : Universal (whole r s) (2*(17+r+s)-2) := by
  intro V _ R ht size
  by_cases near : r≤s+13
  · exact window_bound r s _ (by omega) (by omega) (by omega) R ht size
  · exact single (pivot0 r s) R ht (by
      change (2*max (max (2*s+19) (s+20)) (14+r+s)-1)+(2*2-1)+1 ≤ _
      omega)

end SumnerLocal.ThreeArmBounds.Pivot.Round85
