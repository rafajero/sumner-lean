import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer11x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem fixed313775104v3n2 : Universal (edge g585) 34 :=
  PortOrder.by_crossing ([g585p1] : List (Rule (edge g585))).get ([a106] : List (PortOrder.Rule (edge g585))).get 34 17 (by decide) (by decide) (by decide)

def g609p1 : Rule (edge g609) :=
  labelled_rule g609 g1 g610 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg1) (by exact @boundg610) (by decide) (by decide)

noncomputable def a116 : PortOrder.Rule (edge g621) :=
  PortOrder.labelled g621 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g49 g622 g1) (PortOrder.four_bounds g1 g49 g622 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg622) (by exact @boundg1))
    a116roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g621.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g622 g1) p)) (a116roles e.1) (a116roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed314128340v3n1 : Universal (edge g633) 32 :=
  PortOrder.by_crossing ([g633p10] : List (Rule (edge g633))).get ([a120] : List (PortOrder.Rule (edge g633))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg647 : Universal (edge g647) 18 :=
  ScoreSeed.by_scores ([g647p2, g647p3, g647p1] : List (Rule (edge g647))).get 18 8 10 (by decide) (PortOrder.turn_middle (D:=edge g647) (E:=edge g648) (by decide) middle41 (by decide))

theorem gap314128340v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314128340.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314128340.tree 11 false g655 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314128340v11n2) (by decide)

theorem fixed314131412v3n1 : Universal (edge g664) 32 :=
  PortOrder.by_crossing ([g664p10] : List (Rule (edge g664))).get ([a126] : List (PortOrder.Rule (edge g664))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed314131412v3n2 : Universal (edge g675) 34 :=
  PortOrder.by_crossing ([g675p1] : List (Rule (edge g675))).get ([a127] : List (PortOrder.Rule (edge g675))).get 34 17 (by decide) (by decide) (by decide)

theorem gap314131412v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314131412.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314131412.tree 11 false g683 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314131412v11n1) (by decide)

theorem boundg687 : Universal (edge g687) 14 :=
  combine_pieces g687 g688 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg688) (by exact @boundg29) (by decide) (by decide)

noncomputable def a136 : PortOrder.Rule (edge g705) :=
  PortOrder.labelled g705 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g706 g23 g1) (PortOrder.four_bounds g1 g706 g23 g1 (by exact @boundg1) (by exact @boundg706) (by exact @boundg23) (by exact @boundg1))
    a136roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g705.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g706 g23 g1) p)) (a136roles e.1) (a136roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap320113268v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry320113268.tree) 12 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry320113268.tree 12 false g709 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed320113268v12n2) (by decide)

noncomputable def a140 : PortOrder.Rule (edge g713) :=
  PortOrder.labelled g713 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g714 g23 g1) (PortOrder.four_bounds g1 g714 g23 g1 (by exact @boundg1) (by exact @boundg714) (by exact @boundg23) (by exact @boundg1))
    a140roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g713.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g714 g23 g1) p)) (a140roles e.1) (a140roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap320113308v12n2 : Universal (LeafTransfer.Add (edge PortBatch.entry320113308.tree) 12 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry320113308.tree 12 false g717 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed320113308v12n2) (by decide)

theorem gap326495930v5n1 : Universal (LeafTransfer.Add (edge PortBatch.entry326495930.tree) 5 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry326495930.tree 5 false g728 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed326495930v5n1) (by decide)

theorem boundg731 : Universal (edge g731) 16 :=
  LeafCertificates.relabel g731 g706 ([0, 5, 6, 7, 8, 9, 10, 11, 2, 1, 3, 4, 12, 13]).get false (by decide) (by decide) (by exact @boundg706) (by decide)

theorem gap326495930v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry326495930.tree) 12 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry326495930.tree 12 true g728 (Sum.elim ([1, 0, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8]).get ([16]).get) true
    (by decide) (by decide) (by decide) (by exact @fixed326495930v5n1) (by decide)

theorem fixed326495960v5n2 : Universal (edge g738) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g738))).get ([a147] : List (PortOrder.Rule (edge g738))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed327143148v2n1 : Universal (edge g742) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g742))).get ([a149] : List (PortOrder.Rule (edge g742))).get 32 16 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
