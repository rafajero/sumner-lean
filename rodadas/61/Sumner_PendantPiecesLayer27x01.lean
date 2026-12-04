import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer26x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem fixed226798820v0on3e0 : Universal (edge g704) 34 :=
  by_window ([g704p8, g704p9, g704p1] : List (Rule (edge g704))).get 34 17 0 (by decide) (by decide)

noncomputable def site226798826v0o : PendantPivot.Record :=
  ⟨"c16-226798826",g757,0,true,2,prunedExtra226798826v0o,fun r t extra h ok => by exact @case226798826v0o r t extra h ok⟩

noncomputable def site226798831v0o : PendantPivot.Record :=
  ⟨"c16-226798831",g855,0,true,2,prunedExtra226798831v0o,fun r t extra h ok => by exact @case226798831v0o r t extra h ok⟩

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
