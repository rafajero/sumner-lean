import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer08x03
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer10x02
import Sumner_PendantPiecesLayer11x02
import Sumner_PendantPiecesLayer20x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem pruned226798820v0on0 : Universal (PendantPivot.Forward (edge g659) roots226798820v0o 0) 28 :=
  PendantPivot.pruned_certificate (edge g659) roots226798820v0o g661 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed226798820v0on0e0)

theorem pruned226798820v0on2 : Universal (PendantPivot.Forward (edge g659) roots226798820v0o 2) 32 :=
  PendantPivot.pruned_certificate (edge g659) roots226798820v0o g690 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed226798820v0on2e0)

theorem boundg717 : Universal (edge g717) 24 :=
  by_window ([g717p1, g717p8, g717p2] : List (Rule (edge g717))).get 24 12 0 (by decide) (by decide)

theorem fixed226798826v0on1e0 : Universal (edge g771) 30 :=
  by_window ([g771p8, g771p2] : List (Rule (edge g771))).get 30 14 0 (by decide) (by decide)

theorem boundg827 : Universal (edge g827) 29 :=
  ScoreSeed.by_scores ([g827p0, g827p7, g827p2] : List (Rule (edge g827))).get 29 14 15 (by decide) middle55

theorem fixed226798831v0on1e0 : Universal (edge g865) 30 :=
  by_window ([g865p1, g865p2] : List (Rule (edge g865))).get 30 15 0 (by decide) (by decide)

theorem boundg893 : Universal (edge g893) 25 :=
  ScoreSeed.by_scores ([g893p0, g893p7, g893p2, g893p1] : List (Rule (edge g893))).get 25 11 15 (by decide) middle63

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
