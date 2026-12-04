import Sumner_LeafCertificates
import Sumner_PureSites01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer20x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385221v10 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,10,true,8,LeafCertificates.tail PortBatch.entry028385221.tree 10 true g573 24 8
    (by exact @PortBatch.case028385221) (by exact @boundg573) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g909p3 : Rule (edge g909) :=
  labelled_rule g909 g3 g913 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg913) (by decide) (by decide)

noncomputable def site028387622v10 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,10,true,9,LeafCertificates.tail PortBatch.entry028387622.tree 10 true g973 25 9
    (by exact @PortBatch.case028387622) (by exact @boundg973) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
