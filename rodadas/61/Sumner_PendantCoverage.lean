import Sumner_PendantCases

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open Finset MixedBrooms SinkExtension LeafTransfer
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

/-- Every pruned tree used in these applications has its ordinary Sumner bound. -/
theorem cores_free (i : Fin 63) (t : ℕ) : (catalog.get i).prunedExtra t=0 :=
  (show ∀ j : Fin 63, (catalog.get j).prunedExtra t=0 from of_decide_eq_true rfl) i

theorem at_margin (i : Fin 63) (r t extra : ℕ) (h : (catalog.get i).margin≤r+2*t+extra) :
    Universal (PendantPivot.Growth (edge (catalog.get i).tree) (catalog.get i).pivot
      (catalog.get i).outgoing r t) (29+2*r+2*t+extra) :=
  all_sites i r t extra h (by rw [cores_free]; exact Nat.zero_le _)

theorem outside_positive (i : Fin 57) (r t : ℕ) (ht : 1≤t) :
    Universal (PendantPivot.Growth (edge (catalog.get (i.natAdd 6)).tree) (catalog.get (i.natAdd 6)).pivot
      (catalog.get (i.natAdd 6)).outgoing r t) (30+2*r+2*t) :=
  outside_from_one i r t ht (by rw [cores_free]; decide)

structure Closed where
  site : PendantPivot.Record
  extra : ℕ
  allCounts : ∀ r t, Universal (PendantPivot.Growth (edge site.tree) site.pivot site.outgoing r t)
    (29+2*r+2*t+extra)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
