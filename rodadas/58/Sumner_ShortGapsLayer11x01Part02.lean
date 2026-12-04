import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer06x01
import Sumner_ShortGapsLayer08x01
import Sumner_ShortGapsLayer10x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def a92 : PortOrder.Rule (edge g540) :=
  PortOrder.labelled g540 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g23 g541 g1) (PortOrder.four_bounds g1 g23 g541 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg541) (by exact @boundg1))
    a92roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g540.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g541 g1) p)) (a92roles e.1) (a92roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a98 : PortOrder.Rule (edge g553) :=
  PortOrder.labelled g553 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g23 g554 g1) (PortOrder.four_bounds g1 g23 g554 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg554) (by exact @boundg1))
    a98roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g553.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g554 g1) p)) (a98roles e.1) (a98roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed313765118v3n2 : Universal (edge g564) 34 :=
  PortOrder.by_crossing ([g564p1] : List (Rule (edge g564))).get ([a101] : List (PortOrder.Rule (edge g564))).get 34 17 (by decide) (by decide) (by decide)

def g585p1 : Rule (edge g585) :=
  labelled_rule g585 g586 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @boundg586) (by exact @boundg1) (by decide) (by decide)

theorem gap314065084v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314065084.tree) 3 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314065084.tree 3 false g604 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314065084v3n1) (by decide)

theorem boundg610 : Universal (edge g610) 21 :=
  combine_pieces g610 g606 g611 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 14 (by exact @boundg606) (by exact @boundg611) (by decide) (by decide)

theorem gap314065084v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314065084.tree) 12 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314065084.tree 12 false g618 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314065084v12n1) (by decide)

theorem boundg622 : Universal (edge g622) 14 :=
  combine_pieces g622 g623 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg623) (by exact @boundg5) (by decide) (by decide)

theorem gap314128340v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314128340.tree) 0 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314128340.tree 0 false g624 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314128340v0n1) (by decide)

def g633p10 : Rule (edge g633) :=
  labelled_rule g633 g634 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg634) (by exact @boundg1) (by decide) (by decide)

def g647p1 : Rule (edge g647) :=
  labelled_rule g647 g651 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg651) (by exact @boundg1) (by decide) (by decide)

theorem fixed314128340v11n2 : Universal (edge g655) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g655))).get ([a123] : List (PortOrder.Rule (edge g655))).get 34 17 (by decide) (by decide) (by decide)

def g664p10 : Rule (edge g664) :=
  labelled_rule g664 g665 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg665) (by exact @boundg1) (by decide) (by decide)

def g675p1 : Rule (edge g675) :=
  labelled_rule g675 g676 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @boundg676) (by exact @boundg1) (by decide) (by decide)

theorem fixed314131412v11n1 : Universal (edge g683) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g683))).get ([a130] : List (PortOrder.Rule (edge g683))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg688 : Universal (edge g688) 14 :=
  LeafCertificates.relabel g688 g611 ([5, 6, 0, 1, 2, 3, 4, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg611) (by decide)

theorem gap318015378v0n2 : Universal (LeafTransfer.Add (edge PortBatch.entry318015378.tree) 0 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry318015378.tree 0 true g691 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed318015378v0n2) (by decide)

theorem gap318015378v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry318015378.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry318015378.tree 2 true g693 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed318015378v2n1) (by decide)

theorem gap318015378v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry318015378.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry318015378.tree 7 true g693 (Sum.elim ([0, 1, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed318015378v2n1) (by decide)

theorem gap320113264v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry320113264.tree) 12 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry320113264.tree 12 false g703 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed320113264v12n1) (by decide)

theorem boundg706 : Universal (edge g706) 16 :=
  LeafCertificates.relabel g706 g541 ([3, 8, 9, 10, 11, 2, 1, 0, 4, 5, 6, 7, 12, 13]).get false (by decide) (by decide) (by exact @boundg541) (by decide)

theorem fixed320113268v12n2 : Universal (edge g709) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g709))).get ([a138] : List (PortOrder.Rule (edge g709))).get 34 17 (by decide) (by decide) (by decide)

theorem gap320113304v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry320113304.tree) 12 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry320113304.tree 12 false g711 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed320113304v12n1) (by decide)

theorem boundg714 : Universal (edge g714) 16 :=
  LeafCertificates.relabel g714 g554 ([3, 8, 9, 10, 11, 2, 1, 0, 4, 5, 6, 7, 12, 13]).get false (by decide) (by decide) (by exact @boundg554) (by decide)

theorem fixed320113308v12n2 : Universal (edge g717) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g717))).get ([a142] : List (PortOrder.Rule (edge g717))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed326495930v5n1 : Universal (edge g728) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g728))).get ([a143] : List (PortOrder.Rule (edge g728))).get 32 16 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
