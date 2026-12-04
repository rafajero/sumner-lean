import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer23x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g708p9 : Rule (edge g708) :=
  labelled_rule g708 g713 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg713) (by exact @boundg14) (by decide) (by decide)

theorem pruned226798826v0on3 : Universal (PendantPivot.Forward (edge g758) roots226798826v0o 3) 34 :=
  PendantPivot.pruned_certificate (edge g758) roots226798826v0o g822 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed226798826v0on3e0)

theorem pruned226798831v0on2 : Universal (PendantPivot.Forward (edge g856) roots226798831v0o 2) 32 :=
  PendantPivot.pruned_certificate (edge g856) roots226798831v0o g891 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed226798831v0on2e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
