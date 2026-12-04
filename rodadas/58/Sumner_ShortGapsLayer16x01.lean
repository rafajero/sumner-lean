import Sumner_LeafGap
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer15x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem gap314128340v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314128340.tree) 3 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314128340.tree 3 true g645 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314128340v3n2) (by decide)

theorem gap327143148v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry327143148.tree) 2 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry327143148.tree 2 false g744 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed327143148v2n2) (by decide)

theorem gap327143148v9n2 : Universal (LeafTransfer.Add (edge PortBatch.entry327143148.tree) 9 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry327143148.tree 9 true g744 (Sum.elim ([1, 0, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8]).get ([16, 17]).get) true
    (by decide) (by decide) (by decide) (by exact @fixed327143148v2n2) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
