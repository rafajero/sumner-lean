import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer25x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g704p9 : Rule (edge g704) :=
  labelled_rule g704 g708 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    29 0 (by exact @boundg708) (by exact @boundg14) (by decide) (by decide)

theorem case226798826v0o (r t extra : ℕ) (_margin : 2≤r+2*t+extra) (ok : prunedExtra226798826v0o t≤extra) :
    Universal (PendantPivot.Growth (edge g757) 0 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g757)) (p:=0) (edge g758) roots226798826v0o 1
    ⟨label226798826v0o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=1+r) (t:=t) (extra:=extra) (edge g758) roots226798826v0o (by exact @boundg758)
    (by omega) (by decide) (fun h => by exact @short226798826v0o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots226798826v0o.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case226798831v0o (r t extra : ℕ) (_margin : 2≤r+2*t+extra) (ok : prunedExtra226798831v0o t≤extra) :
    Universal (PendantPivot.Growth (edge g855) 0 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g855)) (p:=0) (edge g856) roots226798831v0o 1
    ⟨label226798831v0o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=1+r) (t:=t) (extra:=extra) (edge g856) roots226798831v0o (by exact @boundg856)
    (by omega) (by decide) (fun h => by exact @short226798831v0o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots226798831v0o.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
