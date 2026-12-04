import Sumner_LeafGap
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer14x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem gap125394024v6n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394024.tree) 6 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394024.tree 6 false g222 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394024v6n1) (by decide)

theorem gap125394024v6n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125394024.tree) 6 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125394024.tree 6 false g231 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394024v6n2) (by decide)

theorem gap125394024v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry125394024.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry125394024.tree 11 false g222 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394024v6n1) (by decide)

theorem gap125394024v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry125394024.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry125394024.tree 11 false g231 (Sum.elim ([0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed125394024v6n2) (by decide)

theorem gap215010824v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 2 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry215010824.tree 2 false g348 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215010824v2n2) (by decide)

theorem fixed314128340v3n2 : Universal (edge g645) 34 :=
  PortOrder.by_crossing ([g645p10] : List (Rule (edge g645))).get ([a121] : List (PortOrder.Rule (edge g645))).get 34 17 (by decide) (by decide) (by decide)

theorem gap314131412v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314131412.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314131412.tree 11 false g686 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314131412v11n2) (by decide)

theorem gap326495930v5n2 : Universal (LeafTransfer.Add (edge PortBatch.entry326495930.tree) 5 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry326495930.tree 5 false g730 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed326495930v5n2) (by decide)

theorem gap326495930v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry326495930.tree) 12 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry326495930.tree 12 true g730 (Sum.elim ([1, 0, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8]).get ([16, 17]).get) true
    (by decide) (by decide) (by decide) (by exact @fixed326495930v5n2) (by decide)

theorem fixed327143148v2n2 : Universal (edge g744) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g744))).get ([a150] : List (PortOrder.Rule (edge g744))).get 34 17 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
