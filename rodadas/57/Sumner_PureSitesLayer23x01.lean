import Sumner_LeafCertificates
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer22x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028387621v10 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,10,true,8,LeafCertificates.tail PortBatch.entry028387621.tree 10 true g909 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg909) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387621v11 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,11,true,8,LeafCertificates.tail PortBatch.entry028387621.tree 11 true g909 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg909) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387622v11 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,11,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 11 false g909 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg909) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387622v12 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,12,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 12 false g909 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg909) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387622v13 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,13,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 13 false g909 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg909) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
