import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer10x02
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer22x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg713 : Universal (edge g713) 26 :=
  ScoreSeed.by_scores ([g713p0, g713p1, g713p8, g713p9] : List (Rule (edge g713))).get 26 12 14 (by decide) middle43

theorem fixed226798826v0on3e0 : Universal (edge g822) 34 :=
  by_window ([g822p8, g822p2] : List (Rule (edge g822))).get 34 17 0 (by decide) (by decide)

theorem fixed226798831v0on2e0 : Universal (edge g891) 32 :=
  by_window ([g891p1, g891p2] : List (Rule (edge g891))).get 32 16 0 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
