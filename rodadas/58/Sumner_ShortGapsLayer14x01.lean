import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer13x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem gap124415537v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry124415537.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry124415537.tree 11 false g151 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed124415537v11n1) (by decide)

theorem fixed125394024v6n1 : Universal (edge g222) 32 :=
  PortOrder.by_crossing ([g222p3] : List (Rule (edge g222))).get ([a37] : List (PortOrder.Rule (edge g222))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed125394024v6n2 : Universal (edge g231) 34 :=
  PortOrder.by_crossing ([g231p3] : List (Rule (edge g231))).get ([a38] : List (PortOrder.Rule (edge g231))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed215010824v2n2 : Universal (edge g348) 34 :=
  ScoreSeed.by_scores ([g348p1, g348p0] : List (Rule (edge g348))).get 34 16 18 (by decide) middle22

theorem gap224681313v2n2 : Universal (LeafTransfer.Add (edge PortBatch.entry224681313.tree) 2 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry224681313.tree 2 true g497 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224681313v2n2) (by decide)

theorem gap314065084v3n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314065084.tree) 3 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314065084.tree 3 false g609 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314065084v3n2) (by decide)

theorem gap314065084v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314065084.tree) 12 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314065084.tree 12 false g621 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314065084v12n2) (by decide)

def g645p10 : Rule (edge g645) :=
  labelled_rule g645 g646 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg646) (by exact @boundg1) (by decide) (by decide)

theorem fixed314131412v11n2 : Universal (edge g686) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g686))).get ([a131] : List (PortOrder.Rule (edge g686))).get 34 17 (by decide) (by decide) (by decide)

theorem gap320113264v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry320113264.tree) 12 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry320113264.tree 12 false g705 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed320113264v12n2) (by decide)

theorem gap320113304v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry320113304.tree) 12 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry320113304.tree 12 false g713 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed320113304v12n2) (by decide)

theorem fixed326495930v5n2 : Universal (edge g730) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g730))).get ([a144] : List (PortOrder.Rule (edge g730))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def a150 : PortOrder.Rule (edge g744) :=
  PortOrder.labelled g744 (PortOrder.four 0 13 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 16 0)
    (PortOrder.forests g1 g745 g49 g1) (PortOrder.four_bounds g1 g745 g49 g1 (by exact @boundg1) (by exact @boundg745) (by exact @boundg49) (by exact @boundg1))
    a150roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g744.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g745 g49 g1) p)) (a150roles e.1) (a150roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
