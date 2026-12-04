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

theorem boundg552 : Universal (edge g552) 15 :=
  combine_pieces g552 g539 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg539) (by exact @boundg69) (by decide) (by decide)

noncomputable def a99 : PortOrder.Rule (edge g555) :=
  PortOrder.labelled g555 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g49 g556 g1) (PortOrder.four_bounds g1 g49 g556 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg556) (by exact @boundg1))
    a99roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g555.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g556 g1) p)) (a99roles e.1) (a99roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g557p1 : Rule (edge g557) :=
  labelled_rule g557 g1 g558 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg1) (by exact @boundg558) (by decide) (by decide)

def g566p5 : Rule (edge g566) :=
  labelled_rule g566 g1 g567 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg1) (by exact @boundg567) (by decide) (by decide)

theorem boundg569 : Universal (edge g569) 14 :=
  combine_pieces g569 g15 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg15) (by exact @boundg45) (by decide) (by decide)

theorem boundg571 : Universal (edge g571) 15 :=
  combine_pieces g571 g22 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg22) (by exact @boundg45) (by decide) (by decide)

noncomputable def a104 : PortOrder.Rule (edge g572) :=
  PortOrder.labelled g572 (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g573 g49 g1) (PortOrder.four_bounds g1 g573 g49 g1 (by exact @boundg1) (by exact @boundg573) (by exact @boundg49) (by exact @boundg1))
    a104roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g572.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g573 g49 g1) p)) (a104roles e.1) (a104roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg581 : Universal (edge g581) 20 :=
  combine_pieces g581 g582 g583 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 10 (by exact @boundg582) (by exact @boundg583) (by decide) (by decide)

theorem boundg589 : Universal (edge g589) 14 :=
  combine_pieces g589 g590 g398 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg590) (by exact @boundg398) (by decide) (by decide)

theorem boundg596 : Universal (edge g596) 15 :=
  combine_pieces g596 g597 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 4 (by exact @boundg597) (by exact @boundg5) (by decide) (by decide)

noncomputable def a109 : PortOrder.Rule (edge g598) :=
  PortOrder.labelled g598 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g49 g599 g1) (PortOrder.four_bounds g1 g49 g599 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg599) (by exact @boundg1))
    a109roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g598.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g599 g1) p)) (a109roles e.1) (a109roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg607 : Universal (edge g607) 14 :=
  LeafCertificates.relabel g607 g463 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg463) (by decide)

theorem boundg613 : Universal (edge g613) 14 :=
  combine_pieces g613 g614 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg614) (by exact @boundg5) (by decide) (by decide)

theorem boundg616 : Universal (edge g616) 15 :=
  combine_pieces g616 g617 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg617) (by exact @boundg5) (by decide) (by decide)

theorem boundg620 : Universal (edge g620) 14 :=
  LeafCertificates.relabel g620 g539 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg539) (by decide)

theorem boundg626 : Universal (edge g626) 14 :=
  LeafCertificates.relabel g626 g52 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg52) (by decide)

theorem boundg628 : Universal (edge g628) 15 :=
  combine_pieces g628 g629 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 4 (by exact @boundg629) (by exact @boundg29) (by decide) (by decide)

theorem boundg631 : Universal (edge g631) 16 :=
  combine_pieces g631 g632 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg632) (by exact @boundg29) (by decide) (by decide)

theorem boundg643 : Universal (edge g643) 14 :=
  combine_pieces g643 g463 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 1 (by exact @boundg463) (by exact @boundg6) (by decide) (by decide)

theorem boundg653 : Universal (edge g653) 14 :=
  combine_pieces g653 g654 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg654) (by exact @boundg29) (by decide) (by decide)

noncomputable def a124 : PortOrder.Rule (edge g658) :=
  PortOrder.labelled g658 (PortOrder.four 0 12 3 0) (PortOrder.four 0 15 3 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g659 g49 g1) (PortOrder.four_bounds g1 g659 g49 g1 (by exact @boundg1) (by exact @boundg659) (by exact @boundg49) (by exact @boundg1))
    a124roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g658.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g659 g49 g1) p)) (a124roles e.1) (a124roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg662 : Universal (edge g662) 16 :=
  combine_pieces g662 g663 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg663) (by exact @boundg29) (by decide) (by decide)

theorem boundg673 : Universal (edge g673) 14 :=
  combine_pieces g673 g463 g317 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 1, .inl 8]).get
    14 2 (by exact @boundg463) (by exact @boundg317) (by decide) (by decide)

noncomputable def a132 : PortOrder.Rule (edge g689) :=
  PortOrder.labelled g689 (PortOrder.four 0 11 4 0) (PortOrder.four 0 14 4 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g690 g305 g1) (PortOrder.four_bounds g1 g690 g305 g1 (by exact @boundg1) (by exact @boundg690) (by exact @boundg305) (by exact @boundg1))
    a132roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g689.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g690 g305 g1) p)) (a132roles e.1) (a132roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg695 : Universal (edge g695) 20 :=
  by_window ([g695p1, g695p3] : List (Rule (edge g695))).get 20 10 0 (by decide) (by decide)

theorem boundg708 : Universal (edge g708) 15 :=
  combine_pieces g708 g501 g43 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg501) (by exact @boundg43) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
