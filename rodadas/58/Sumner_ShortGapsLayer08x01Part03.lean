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

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem fixed215330815v3n1 : Universal (edge g457) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g457))).get ([a72] : List (PortOrder.Rule (edge g457))).get 32 16 (by decide) (by decide) (by decide)

def g461p0 : Rule (edge g461) :=
  labelled_rule g461 g462 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg462) (by exact @boundg1) (by decide) (by decide)

def g470p0 : Rule (edge g470) :=
  labelled_rule g470 g471 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg471) (by exact @boundg1) (by decide) (by decide)

def g477p0 : Rule (edge g477) :=
  labelled_rule g477 g478 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg478) (by exact @boundg1) (by decide) (by decide)

theorem fixed224681309v12n1 : Universal (edge g484) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g484))).get ([a80] : List (PortOrder.Rule (edge g484))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg491 : Universal (edge g491) 14 :=
  by_window ([g491p4, g491p1] : List (Rule (edge g491))).get 14 0 7 (by decide) (by decide)

theorem boundg494 : Universal (edge g494) 17 :=
  LeafCertificates.relabel g494 g471 ([0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 14, 9, 8, 10, 11, 15]).get false (by decide) (by decide) (by exact @boundg471) (by decide)

noncomputable def a84 : PortOrder.Rule (edge g499) :=
  PortOrder.labelled g499 (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g500 g49 g1) (PortOrder.four_bounds g1 g500 g49 g1 (by exact @boundg1) (by exact @boundg500) (by exact @boundg49) (by exact @boundg1))
    a84roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g499.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g500 g49 g1) p)) (a84roles e.1) (a84roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg506 : Universal (edge g506) 14 :=
  by_window ([g506p4, g506p2] : List (Rule (edge g506))).get 14 0 7 (by decide) (by decide)

theorem gap303733016v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry303733016.tree) 0 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry303733016.tree 0 false g508 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733016v0n1) (by decide)

theorem fixed303733016v1n1 : Universal (edge g519) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g519))).get ([a88] : List (PortOrder.Rule (edge g519))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed303733016v3n1 : Universal (edge g525) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g525))).get ([a89] : List (PortOrder.Rule (edge g525))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed303733016v3n2 : Universal (edge g531) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g531))).get ([a90] : List (PortOrder.Rule (edge g531))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def a91 : PortOrder.Rule (edge g537) :=
  PortOrder.labelled g537 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g538 g1) (PortOrder.four_bounds g1 g23 g538 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg538) (by exact @boundg1))
    a91roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g537.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g538 g1) p)) (a91roles e.1) (a91roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem gap303733019v0n1 : Universal (LeafTransfer.Add (edge PortBatch.entry303733019.tree) 0 false 1) 32 :=
  LeafCertificates.expanded PortBatch.entry303733019.tree 0 false g543 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed303733019v0n1) (by decide)

theorem fixed303733019v1n1 : Universal (edge g545) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g545))).get ([a94] : List (PortOrder.Rule (edge g545))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed303733019v3n1 : Universal (edge g547) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g547))).get ([a95] : List (PortOrder.Rule (edge g547))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed303733019v3n2 : Universal (edge g549) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g549))).get ([a96] : List (PortOrder.Rule (edge g549))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def a97 : PortOrder.Rule (edge g551) :=
  PortOrder.labelled g551 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g552 g1) (PortOrder.four_bounds g1 g23 g552 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg552) (by exact @boundg1))
    a97roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g551.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g552 g1) p)) (a97roles e.1) (a97roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed313765118v1n1 : Universal (edge g555) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g555))).get ([a99] : List (PortOrder.Rule (edge g555))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed313765118v3n1 : Universal (edge g557) 32 :=
  PortOrder.by_crossing ([g557p1] : List (Rule (edge g557))).get ([a100] : List (PortOrder.Rule (edge g557))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg566 : Universal (edge g566) 16 :=
  by_window ([g566p1, g566p5] : List (Rule (edge g566))).get 16 0 8 (by decide) (by decide)

noncomputable def a102 : PortOrder.Rule (edge g568) :=
  PortOrder.labelled g568 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g49 g569 g1) (PortOrder.four_bounds g1 g49 g569 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg569) (by exact @boundg1))
    a102roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g568.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g569 g1) p)) (a102roles e.1) (a102roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a103 : PortOrder.Rule (edge g570) :=
  PortOrder.labelled g570 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g49 g571 g1) (PortOrder.four_bounds g1 g49 g571 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg571) (by exact @boundg1))
    a103roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g570.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g571 g1) p)) (a103roles e.1) (a103roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed313775104v1n1 : Universal (edge g572) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g572))).get ([a104] : List (PortOrder.Rule (edge g572))).get 32 16 (by decide) (by decide) (by decide)

def g580p1 : Rule (edge g580) :=
  labelled_rule g580 g581 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg581) (by exact @boundg1) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
