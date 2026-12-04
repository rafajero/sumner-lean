import Sumner_LeafCertificates
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer16x01
import Sumner_PureSitesLayer19x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385220v10 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,10,true,8,LeafCertificates.tail PortBatch.entry028385220.tree 10 true g467 24 8
    (by exact @PortBatch.case028385220) (by exact @boundg467) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385220v11 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,11,true,8,LeafCertificates.tail PortBatch.entry028385220.tree 11 true g467 24 8
    (by exact @PortBatch.case028385220) (by exact @boundg467) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg573 : Universal (edge g573) 24 :=
  ScoreSeed.by_scores ([g573p2, g573p1, g573p3, g573p10] : List (Rule (edge g573))).get 24 9 13 (by decide) middle78

noncomputable def site028385221v11 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,11,false,8,LeafCertificates.tail PortBatch.entry028385221.tree 11 false g467 24 8
    (by exact @PortBatch.case028385221) (by exact @boundg467) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385221v12 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,12,false,8,LeafCertificates.tail PortBatch.entry028385221.tree 12 false g467 24 8
    (by exact @PortBatch.case028385221) (by exact @boundg467) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385221v13 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,13,false,8,LeafCertificates.tail PortBatch.entry028385221.tree 13 false g467 24 8
    (by exact @PortBatch.case028385221) (by exact @boundg467) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg913 : Universal (edge g913) 22 :=
  ScoreSeed.by_scores ([g913p7, g913p0, g913p3] : List (Rule (edge g913))).get 22 8 12 (by decide) (PortOrder.turn_middle (D:=edge g913) (E:=edge g914) (by decide) middle149 (by decide))

theorem boundg973 : Universal (edge g973) 25 :=
  ScoreSeed.by_scores ([g973p0, g973p8, g973p3] : List (Rule (edge g973))).get 25 9 13 (by decide) middle159

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
