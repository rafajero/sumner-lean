import Sumner_PendantFamilies

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies
open MixedBrooms SinkExtension LeafTransfer
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

/-- The stronger bound holds everywhere outside the five named pairs.
Both hypotheses are automatic when at least one branch-side leaf is added. -/
theorem sharp_except_five (i : Fin 63) (r t : ℕ)
    (first : (closed.get i).site.id="c16-029982737" → t≠0 ∨ 2<r)
    (second : (closed.get i).site.id="c16-226798825" → t≠0 ∨ 1<r) :
    Universal (PendantPivot.Growth (edge (closed.get i).site.tree) (closed.get i).site.pivot
      (closed.get i).site.outgoing r t) (29+2*r+2*t) := by
  intro V _ R ht size
  by_cases a : i=7
  · subst i
    have ok := first rfl
    by_cases room : 3≤r+2*t
    · exact PendantCases.at_margin 7 r t 0 room R ht size
    · have counts : r=0 ∧ t=1 := by omega
      rcases counts with ⟨rfl,rfl⟩
      exact PendantCorners07.corner7r0t1e0 R ht size
  by_cases b : i=60
  · subst i
    have ok := second rfl
    exact PendantCases.at_margin 60 r t 0 (by change 2≤_; omega) R ht size
  have free : ∀ j : Fin 63, j≠7 → j≠60 → (closed.get j).extra=0 := by decide
  exact strong i (free i a b) r t R ht size

end SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies
