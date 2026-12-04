import Sumner_LeafCertificates
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer21x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg909 : Universal (edge g909) 24 :=
  ScoreSeed.by_scores ([g909p8, g909p0, g909p3] : List (Rule (edge g909))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g909) (E:=edge g910) (by decide) middle148 (by decide))

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
