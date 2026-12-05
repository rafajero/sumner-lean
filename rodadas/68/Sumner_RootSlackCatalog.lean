import Sumner_RootSlackGroup0
import Sumner_RootSlackGroup1
import Sumner_RootSlackGroup2
import Sumner_RootSlackGroup3

namespace SumnerLocal.ThreeArmBounds.Pivot.RootSlack
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def catalog : List Site := [RootSlackGroup0.site00, RootSlackGroup0.site01, RootSlackGroup0.site02, RootSlackGroup0.site03, RootSlackGroup0.site04, RootSlackGroup0.site05, RootSlackGroup0.site06, RootSlackGroup0.site07, RootSlackGroup0.site08, RootSlackGroup0.site09, RootSlackGroup1.site10, RootSlackGroup1.site11, RootSlackGroup1.site12, RootSlackGroup1.site13, RootSlackGroup1.site14, RootSlackGroup1.site15, RootSlackGroup1.site16, RootSlackGroup1.site17, RootSlackGroup1.site18, RootSlackGroup1.site19, RootSlackGroup2.site20, RootSlackGroup2.site21, RootSlackGroup2.site22, RootSlackGroup2.site23, RootSlackGroup2.site24, RootSlackGroup2.site25, RootSlackGroup2.site26, RootSlackGroup2.site27, RootSlackGroup2.site28, RootSlackGroup2.site29, RootSlackGroup3.site30, RootSlackGroup3.site31, RootSlackGroup3.site32, RootSlackGroup3.site33, RootSlackGroup3.site34, RootSlackGroup3.site35, RootSlackGroup3.site36, RootSlackGroup3.site37, RootSlackGroup3.site38, RootSlackGroup3.site39]

theorem all_40 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (i : Fin 40) (r t q : ℕ) (enough : (catalog.get i).minimum+q ≤ t)
    (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootOptions (PendantPivot.Growth (edge (catalog.get i).tree) (catalog.get i).pivot
      (catalog.get i).outgoing r t) (.inl (.inl (catalog.get i).pivot))
      (.inl (.inl (catalog.get i).root)) R (q+1) :=
  (catalog.get i).certified R ht r t q enough size

theorem maximum_threshold (i : Fin 40) : (catalog.get i).minimum ≤ 12 := by
  have all : ∀ j : Fin 40, (catalog.get j).minimum ≤ 12 := by decide
  exact all i

theorem uniform {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (i : Fin 40) (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootOptions (PendantPivot.Growth (edge (catalog.get i).tree) (catalog.get i).pivot
      (catalog.get i).outgoing r t) (.inl (.inl (catalog.get i).pivot))
      (.inl (.inl (catalog.get i).root)) R (q+1) :=
  all_40 R ht i r t q (by have := maximum_threshold i; omega) size

end SumnerLocal.ThreeArmBounds.Pivot.RootSlack
