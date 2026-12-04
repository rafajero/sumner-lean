import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer27x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem pruned226798820v0on3 : Universal (PendantPivot.Forward (edge g659) roots226798820v0o 3) 34 :=
  PendantPivot.pruned_certificate (edge g659) roots226798820v0o g704 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed226798820v0on3e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
