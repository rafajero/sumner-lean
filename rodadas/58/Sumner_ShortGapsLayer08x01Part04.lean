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

noncomputable def a107 : PortOrder.Rule (edge g588) :=
  PortOrder.labelled g588 (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g589 g49 g1) (PortOrder.four_bounds g1 g589 g49 g1 (by exact @boundg1) (by exact @boundg589) (by exact @boundg49) (by exact @boundg1))
    a107roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g588.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g589 g49 g1) p)) (a107roles e.1) (a107roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a108 : PortOrder.Rule (edge g595) :=
  PortOrder.labelled g595 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g49 g596 g1) (PortOrder.four_bounds g1 g49 g596 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg596) (by exact @boundg1))
    a108roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g595.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g596 g1) p)) (a108roles e.1) (a108roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed314065084v1n1 : Universal (edge g598) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g598))).get ([a109] : List (PortOrder.Rule (edge g598))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg605 : Universal (edge g605) 21 :=
  combine_pieces g605 g606 g607 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    12 14 (by exact @boundg606) (by exact @boundg607) (by decide) (by decide)

noncomputable def a113 : PortOrder.Rule (edge g612) :=
  PortOrder.labelled g612 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g49 g613 g1) (PortOrder.four_bounds g1 g49 g613 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg613) (by exact @boundg1))
    a113roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g612.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g613 g1) p)) (a113roles e.1) (a113roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a114 : PortOrder.Rule (edge g615) :=
  PortOrder.labelled g615 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g49 g616 g1) (PortOrder.four_bounds g1 g49 g616 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg616) (by exact @boundg1))
    a114roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g615.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g616 g1) p)) (a114roles e.1) (a114roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg619 : Universal (edge g619) 14 :=
  combine_pieces g619 g620 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg620) (by exact @boundg5) (by decide) (by decide)

theorem boundg625 : Universal (edge g625) 14 :=
  combine_pieces g625 g626 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg626) (by exact @boundg29) (by decide) (by decide)

noncomputable def a118 : PortOrder.Rule (edge g627) :=
  PortOrder.labelled g627 (PortOrder.four 0 12 3 0) (PortOrder.four 0 15 3 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g628 g49 g1) (PortOrder.four_bounds g1 g628 g49 g1 (by exact @boundg1) (by exact @boundg628) (by exact @boundg49) (by exact @boundg1))
    a118roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g627.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g628 g49 g1) p)) (a118roles e.1) (a118roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a119 : PortOrder.Rule (edge g630) :=
  PortOrder.labelled g630 (PortOrder.four 0 13 3 0) (PortOrder.four 0 16 3 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g631 g49 g1) (PortOrder.four_bounds g1 g631 g49 g1 (by exact @boundg1) (by exact @boundg631) (by exact @boundg49) (by exact @boundg1))
    a119roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g630.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g631 g49 g1) p)) (a119roles e.1) (a119roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g635p1 : Rule (edge g635) :=
  labelled_rule g635 g643 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg643) (by exact @boundg1) (by decide) (by decide)

noncomputable def a122 : PortOrder.Rule (edge g652) :=
  PortOrder.labelled g652 (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g653 g49 g1) (PortOrder.four_bounds g1 g653 g49 g1 (by exact @boundg1) (by exact @boundg653) (by exact @boundg49) (by exact @boundg1))
    a122roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g652.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g653 g49 g1) p)) (a122roles e.1) (a122roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg657 : Universal (edge g657) 14 :=
  LeafCertificates.relabel g657 g63 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg63) (by decide)

theorem fixed314131412v1n1 : Universal (edge g658) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g658))).get ([a124] : List (PortOrder.Rule (edge g658))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def a125 : PortOrder.Rule (edge g661) :=
  PortOrder.labelled g661 (PortOrder.four 0 13 3 0) (PortOrder.four 0 16 3 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g662 g49 g1) (PortOrder.four_bounds g1 g662 g49 g1 (by exact @boundg1) (by exact @boundg662) (by exact @boundg49) (by exact @boundg1))
    a125roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g661.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g662 g49 g1) p)) (a125roles e.1) (a125roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g666p1 : Rule (edge g666) :=
  labelled_rule g666 g673 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg673) (by exact @boundg1) (by decide) (by decide)

theorem boundg685 : Universal (edge g685) 14 :=
  LeafCertificates.relabel g685 g607 ([5, 6, 0, 1, 2, 3, 4, 7, 8]).get false (by decide) (by decide) (by exact @boundg607) (by decide)

theorem fixed318015378v0n1 : Universal (edge g689) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g689))).get ([a132] : List (PortOrder.Rule (edge g689))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg692 : Universal (edge g692) 15 :=
  LeafCertificates.relabel g692 g321 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4, 10, 11]).get false (by decide) (by decide) (by exact @boundg321) (by decide)

theorem boundg694 : Universal (edge g694) 20 :=
  combine_pieces g694 g695 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11]).get
    20 6 (by exact @boundg695) (by exact @boundg43) (by decide) (by decide)

theorem boundg704 : Universal (edge g704) 15 :=
  LeafCertificates.relabel g704 g538 ([3, 8, 9, 10, 11, 2, 1, 0, 4, 5, 6, 7, 12]).get false (by decide) (by decide) (by exact @boundg538) (by decide)

noncomputable def a137 : PortOrder.Rule (edge g707) :=
  PortOrder.labelled g707 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g708 g23 g1) (PortOrder.four_bounds g1 g708 g23 g1 (by exact @boundg1) (by exact @boundg708) (by exact @boundg23) (by exact @boundg1))
    a137roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g707.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g708 g23 g1) p)) (a137roles e.1) (a137roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg712 : Universal (edge g712) 15 :=
  LeafCertificates.relabel g712 g552 ([3, 8, 9, 10, 11, 2, 1, 0, 4, 5, 6, 7, 12]).get false (by decide) (by decide) (by exact @boundg552) (by decide)

noncomputable def a141 : PortOrder.Rule (edge g715) :=
  PortOrder.labelled g715 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g716 g23 g1) (PortOrder.four_bounds g1 g716 g23 g1 (by exact @boundg1) (by exact @boundg716) (by exact @boundg23) (by exact @boundg1))
    a141roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g715.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g716 g23 g1) p)) (a141roles e.1) (a141roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg736 : Universal (edge g736) 15 :=
  LeafCertificates.relabel g736 g708 ([0, 5, 6, 7, 8, 9, 10, 11, 2, 1, 3, 4, 12]).get false (by decide) (by decide) (by exact @boundg708) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
