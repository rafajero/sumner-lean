import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer29x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem case226798820v0o (r t extra : ℕ) (_margin : 2≤r+2*t+extra) (ok : prunedExtra226798820v0o t≤extra) :
    Universal (PendantPivot.Growth (edge g658) 0 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g658)) (p:=0) (edge g659) roots226798820v0o 1
    ⟨label226798820v0o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=1+r) (t:=t) (extra:=extra) (edge g659) roots226798820v0o (by exact @boundg659)
    (by omega) (by decide) (fun h => by exact @short226798820v0o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots226798820v0o.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
