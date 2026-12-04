import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer06x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg372 : Universal (edge g372) 16 :=
  by_window ([g372p2, g372p0] : List (Rule (edge g372))).get 16 8 0 (by decide) (by decide)

theorem gap215010824v10n1 : Universal (LeafTransfer.Add (edge PortBatch.entry215010824.tree) 10 true 1) 32 :=
  LeafCertificates.expanded PortBatch.entry215010824.tree 10 true g373 (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) false
    (by decide) (by decide) (by decide) (by exact @fixed215010824v10n1) (by decide)

def g389p1 : Rule (edge g389) :=
  labelled_rule g389 g390 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg390) (by exact @boundg1) (by decide) (by decide)

def g400p2 : Rule (edge g400) :=
  labelled_rule g400 g1 g403 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg403) (by decide) (by decide)

theorem fixed215330812v0n1 : Universal (edge g417) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g417))).get ([a63] : List (PortOrder.Rule (edge g417))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a66 : PortOrder.Rule (edge g433) :=
  PortOrder.labelled g433 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g434 g23 g1) (PortOrder.four_bounds g1 g434 g23 g1 (by exact @boundg1) (by exact @boundg434) (by exact @boundg23) (by exact @boundg1))
    a66roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g433.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g434 g23 g1) p)) (a66roles e.1) (a66roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g440p1 : Rule (edge g440) :=
  labelled_rule g440 g1 g441 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg1) (by exact @boundg441) (by decide) (by decide)

theorem fixed215330815v0n1 : Universal (edge g443) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g443))).get ([a68] : List (PortOrder.Rule (edge g443))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a69 : PortOrder.Rule (edge g445) :=
  PortOrder.labelled g445 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g446 g23 g1) (PortOrder.four_bounds g1 g446 g23 g1 (by exact @boundg1) (by exact @boundg446) (by exact @boundg23) (by exact @boundg1))
    a69roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g445.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g446 g23 g1) p)) (a69roles e.1) (a69roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a72 : PortOrder.Rule (edge g457) :=
  PortOrder.labelled g457 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g458 g23 g1) (PortOrder.four_bounds g1 g458 g23 g1 (by exact @boundg1) (by exact @boundg458) (by exact @boundg23) (by exact @boundg1))
    a72roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g457.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g458 g23 g1) p)) (a72roles e.1) (a72roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg462 : Universal (edge g462) 17 :=
  combine_pieces g462 g463 g464 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 8]).get
    14 8 (by exact @boundg463) (by exact @boundg464) (by decide) (by decide)

theorem boundg471 : Universal (edge g471) 17 :=
  combine_pieces g471 g463 g472 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 8]).get
    14 8 (by exact @boundg463) (by exact @boundg472) (by decide) (by decide)

theorem boundg478 : Universal (edge g478) 17 :=
  combine_pieces g478 g463 g479 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 8]).get
    14 8 (by exact @boundg463) (by exact @boundg479) (by decide) (by decide)

noncomputable def a80 : PortOrder.Rule (edge g484) :=
  PortOrder.labelled g484 (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g485 g49 g1) (PortOrder.four_bounds g1 g485 g49 g1 (by exact @boundg1) (by exact @boundg485) (by exact @boundg49) (by exact @boundg1))
    a80roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g484.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g485 g49 g1) p)) (a80roles e.1) (a80roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g491p1 : Rule (edge g491) :=
  labelled_rule g491 g1 g492 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg1) (by exact @boundg492) (by decide) (by decide)

theorem boundg500 : Universal (edge g500) 14 :=
  combine_pieces g500 g501 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg501) (by exact @boundg29) (by decide) (by decide)

def g506p2 : Rule (edge g506) :=
  labelled_rule g506 g1 g507 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg507) (by decide) (by decide)

theorem fixed303733016v0n1 : Universal (edge g508) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g508))).get ([a86] : List (PortOrder.Rule (edge g508))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a88 : PortOrder.Rule (edge g519) :=
  PortOrder.labelled g519 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g520 g1) (PortOrder.four_bounds g1 g23 g520 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg520) (by exact @boundg1))
    a88roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g519.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g520 g1) p)) (a88roles e.1) (a88roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a89 : PortOrder.Rule (edge g525) :=
  PortOrder.labelled g525 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g526 g1) (PortOrder.four_bounds g1 g23 g526 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg526) (by exact @boundg1))
    a89roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g525.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g526 g1) p)) (a89roles e.1) (a89roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a90 : PortOrder.Rule (edge g531) :=
  PortOrder.labelled g531 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g23 g532 g1) (PortOrder.four_bounds g1 g23 g532 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg532) (by exact @boundg1))
    a90roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g531.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g532 g1) p)) (a90roles e.1) (a90roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg538 : Universal (edge g538) 15 :=
  combine_pieces g538 g539 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg539) (by exact @boundg43) (by decide) (by decide)

theorem fixed303733019v0n1 : Universal (edge g543) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g543))).get ([a93] : List (PortOrder.Rule (edge g543))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a94 : PortOrder.Rule (edge g545) :=
  PortOrder.labelled g545 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g546 g1) (PortOrder.four_bounds g1 g23 g546 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg546) (by exact @boundg1))
    a94roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g545.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g546 g1) p)) (a94roles e.1) (a94roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a95 : PortOrder.Rule (edge g547) :=
  PortOrder.labelled g547 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g23 g548 g1) (PortOrder.four_bounds g1 g23 g548 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg548) (by exact @boundg1))
    a95roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g547.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g548 g1) p)) (a95roles e.1) (a95roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a96 : PortOrder.Rule (edge g549) :=
  PortOrder.labelled g549 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g23 g550 g1) (PortOrder.four_bounds g1 g23 g550 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg550) (by exact @boundg1))
    a96roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g549.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g550 g1) p)) (a96roles e.1) (a96roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
