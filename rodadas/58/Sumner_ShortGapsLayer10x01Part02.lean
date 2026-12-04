import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer05x01
import Sumner_ShortGapsLayer07x01
import Sumner_ShortGapsLayer09x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg468 : Universal (edge g468) 18 :=
  combine_pieces g468 g469 g464 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 8, .inl 9]).get
    14 8 (by exact @boundg469) (by exact @boundg464) (by decide) (by decide)

theorem gap224619416v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry224619416.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry224619416.tree 2 true g470 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224619416v2n1) (by decide)

theorem boundg476 : Universal (edge g476) 18 :=
  combine_pieces g476 g469 g472 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 8, .inl 9]).get
    14 8 (by exact @boundg469) (by exact @boundg472) (by decide) (by decide)

theorem gap224681309v2n1 : Universal (LeafTransfer.Add (edge PortBatch.entry224681309.tree) 2 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry224681309.tree 2 true g477 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224681309v2n1) (by decide)

theorem boundg483 : Universal (edge g483) 18 :=
  combine_pieces g483 g469 g479 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 8, .inl 9]).get
    14 8 (by exact @boundg469) (by exact @boundg479) (by decide) (by decide)

noncomputable def a81 : PortOrder.Rule (edge g489) :=
  PortOrder.labelled g489 (PortOrder.four 0 13 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 16 0)
    (PortOrder.forests g1 g490 g49 g1) (PortOrder.four_bounds g1 g490 g49 g1 (by exact @boundg1) (by exact @boundg490) (by exact @boundg49) (by exact @boundg1))
    a81roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g489.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g490 g49 g1) p)) (a81roles e.1) (a81roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed224681313v2n1 : Universal (edge g493) 32 :=
  PortOrder.by_crossing ([g493p0] : List (Rule (edge g493))).get ([a82] : List (PortOrder.Rule (edge g493))).get 32 16 (by decide) (by decide) (by decide)

theorem gap224681313v12n1 : Universal (LeafTransfer.Add (edge PortBatch.entry224681313.tree) 12 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry224681313.tree 12 false g499 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed224681313v12n1) (by decide)

noncomputable def a85 : PortOrder.Rule (edge g504) :=
  PortOrder.labelled g504 (PortOrder.four 0 13 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 16 0)
    (PortOrder.forests g1 g505 g49 g1) (PortOrder.four_bounds g1 g505 g49 g1 (by exact @boundg1) (by exact @boundg505) (by exact @boundg49) (by exact @boundg1))
    a85roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g504.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g505 g49 g1) p)) (a85roles e.1) (a85roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap303733016v4n1 : Universal (LeafTransfer.Add (edge PortBatch.entry303733016.tree) 4 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry303733016.tree 4 false g537 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733016v4n1) (by decide)

theorem boundg541 : Universal (edge g541) 16 :=
  combine_pieces g541 g542 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 6 (by exact @boundg542) (by exact @boundg43) (by decide) (by decide)

theorem gap303733019v4n1 : Universal (LeafTransfer.Add (edge PortBatch.entry303733019.tree) 4 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry303733019.tree 4 false g551 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733019v4n1) (by decide)

theorem boundg554 : Universal (edge g554) 16 :=
  combine_pieces g554 g542 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 6 (by exact @boundg542) (by exact @boundg69) (by decide) (by decide)

def g564p1 : Rule (edge g564) :=
  labelled_rule g564 g1 g565 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg1) (by exact @boundg565) (by decide) (by decide)

theorem gap313765118v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry313765118.tree) 11 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry313765118.tree 11 false g568 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313765118v11n1) (by decide)

theorem gap313765118v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry313765118.tree) 11 false 2) 34 :=
  LeafCertificates.expanded PortBatch.entry313765118.tree 11 false g570 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313765118v11n2) (by decide)

theorem gap313775104v3n1 : Universal (LeafTransfer.Add (edge PortBatch.entry313775104.tree) 3 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry313775104.tree 3 true g580 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313775104v3n1) (by decide)

theorem boundg586 : Universal (edge g586) 21 :=
  combine_pieces g586 g587 g583 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 10 (by exact @boundg587) (by exact @boundg583) (by decide) (by decide)

theorem gap313775104v7n1 : Universal (LeafTransfer.Add (edge PortBatch.entry313775104.tree) 7 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry313775104.tree 7 true g580 (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313775104v3n1) (by decide)

theorem gap313775104v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry313775104.tree) 11 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry313775104.tree 11 true g588 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed313775104v11n1) (by decide)

theorem gap314065084v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314065084.tree) 0 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314065084.tree 0 true g595 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314065084v0n1) (by decide)

theorem fixed314065084v3n1 : Universal (edge g604) 32 :=
  PortOrder.by_crossing ([g604p1] : List (Rule (edge g604))).get ([a111] : List (PortOrder.Rule (edge g604))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg611 : Universal (edge g611) 14 :=
  LeafCertificates.relabel g611 g469 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg469) (by decide)

theorem gap314065084v11n1 : Universal (LeafTransfer.Add (edge PortBatch.entry314065084.tree) 11 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry314065084.tree 11 true g612 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314065084v11n1) (by decide)

theorem gap314065084v11n2 : Universal (LeafTransfer.Add (edge PortBatch.entry314065084.tree) 11 true 2) 34 :=
  LeafCertificates.expanded PortBatch.entry314065084.tree 11 true g615 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed314065084v11n2) (by decide)

theorem fixed314065084v12n1 : Universal (edge g618) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g618))).get ([a115] : List (PortOrder.Rule (edge g618))).get 32 16 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
