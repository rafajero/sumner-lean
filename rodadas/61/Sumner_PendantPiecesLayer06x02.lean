import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x04
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x10
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x01
import Sumner_PendantPiecesLayer05x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def a43 : PortOrder.Rule (edge g367) :=
  PortOrder.labelled g367 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g14 g98 g356 g14) (PortOrder.four_bounds g14 g98 g356 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg356) (by exact @boundg14))
    a43roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g367.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g356 g14) p)) (a43roles e.1) (a43roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg369 : Universal (edge g369) 18 :=
  combine_pieces g369 g101 g356 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5]).get
    10 12 (by exact @boundg101) (by exact @boundg356) (by decide) (by decide)

def g379p0 : Rule (edge g379) :=
  labelled_rule g379 g380 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg380) (by exact @boundg14) (by decide) (by decide)

theorem boundg387 : Universal (edge g387) 12 :=
  combine_pieces g387 g140 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg140) (by exact @boundg55) (by decide) (by decide)

noncomputable def a44 : PortOrder.Rule (edge g388) :=
  PortOrder.labelled g388 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g380 g14) (PortOrder.four_bounds g14 g22 g380 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg380) (by exact @boundg14))
    a44roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g388.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g380 g14) p)) (a44roles e.1) (a44roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a45 : PortOrder.Rule (edge g389) :=
  PortOrder.labelled g389 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g380 g14) (PortOrder.four_bounds g14 g45 g380 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg380) (by exact @boundg14))
    a45roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g389.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g380 g14) p)) (a45roles e.1) (a45roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g402p0 : Rule (edge g402) :=
  labelled_rule g402 g403 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg403) (by exact @boundg14) (by decide) (by decide)

theorem boundg406 : Universal (edge g406) 12 :=
  combine_pieces g406 g140 g22 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg140) (by exact @boundg22) (by decide) (by decide)

theorem boundg420 : Universal (edge g420) 12 :=
  LeafCertificates.relabel g420 g356 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg356) (by decide)

def g421p5 : Rule (edge g421) :=
  labelled_rule g421 g19 g422 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg19) (by exact @boundg422) (by decide) (by decide)

theorem boundg447 : Universal (edge g447) 12 :=
  LeafCertificates.relabel g447 g380 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg380) (by decide)

def g454p1 : Rule (edge g454) :=
  labelled_rule g454 g14 g456 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg14) (by exact @boundg456) (by decide) (by decide)

def g473p1 : Rule (edge g473) :=
  labelled_rule g473 g55 g474 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @boundg55) (by exact @boundg474) (by decide) (by decide)

def g473p0 : Rule (edge g473) :=
  labelled_rule g473 g475 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg475) (by exact @boundg14) (by decide) (by decide)

noncomputable def a54 : PortOrder.Rule (edge g479) :=
  PortOrder.labelled g479 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g475 g14) (PortOrder.four_bounds g14 g22 g475 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg475) (by exact @boundg14))
    a54roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g479.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g475 g14) p)) (a54roles e.1) (a54roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a55 : PortOrder.Rule (edge g480) :=
  PortOrder.labelled g480 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g475 g14) (PortOrder.four_bounds g14 g45 g475 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg475) (by exact @boundg14))
    a55roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g480.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g475 g14) p)) (a55roles e.1) (a55roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g484p1 : Rule (edge g484) :=
  labelled_rule g484 g485 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg485) (by exact @boundg14) (by decide) (by decide)

theorem boundg504 : Universal (edge g504) 13 :=
  by_window ([g504p2, g504p0] : List (Rule (edge g504))).get 13 0 6 (by decide) (by decide)

theorem boundg507 : Universal (edge g507) 14 :=
  LeafCertificates.relabel g507 g485 ([0, 11, 1, 2, 3, 6, 7, 4, 5, 8, 12, 9, 10]).get false (by decide) (by decide) (by exact @boundg485) (by decide)

theorem boundg509 : Universal (edge g509) 12 :=
  LeafCertificates.relabel g509 g475 ([6, 0, 1, 2, 3, 4, 5, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg475) (by decide)

def g517p7 : Rule (edge g517) :=
  labelled_rule g517 g521 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inr (.inl 0), .inr (.inl 1)]).get
    10 2 (by exact @boundg521) (by exact @boundg55) (by decide) (by decide)

theorem boundg535 : Universal (edge g535) 12 :=
  LeafCertificates.relabel g535 g303 ([3, 5, 6, 7, 8, 9, 0, 4, 1, 2]).get false (by decide) (by decide) (by exact @boundg303) (by decide)

theorem boundg548 : Universal (edge g548) 13 :=
  LeafCertificates.relabel g548 g313 ([0, 4, 6, 7, 1, 5, 2, 3, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg313) (by decide)

theorem boundg555 : Universal (edge g555) 13 :=
  combine_pieces g555 g556 g69 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg556) (by exact @boundg69) (by decide) (by decide)

theorem boundg561 : Universal (edge g561) 15 :=
  ScoreSeed.by_scores ([g561p0, g561p3, g561p2] : List (Rule (edge g561))).get 15 6 7 (by decide) middle26

theorem boundg566 : Universal (edge g566) 15 :=
  combine_pieces g566 g556 g48 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    12 8 (by exact @boundg556) (by exact @boundg48) (by decide) (by decide)

noncomputable def a65 : PortOrder.Rule (edge g559) :=
  PortOrder.labelled g559 (PortOrder.four 2 7 4 0) (PortOrder.four 2 12 6 0) (PortOrder.four 13 12 13 0)
    (PortOrder.forests g55 g556 g69 g14) (PortOrder.four_bounds g55 g556 g69 g14 (by exact @boundg55) (by exact @boundg556) (by exact @boundg69) (by exact @boundg14))
    a65roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g559.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g55 g556 g69 g14) p)) (a65roles e.1) (a65roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg575 : Universal (edge g575) 10 :=
  combine_pieces g575 g57 g576 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 5 (by exact @boundg57) (by exact @boundg576) (by decide) (by decide)

theorem boundg577 : Universal (edge g577) 17 :=
  combine_pieces g577 g556 g101 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5]).get
    12 10 (by exact @boundg556) (by exact @boundg101) (by decide) (by decide)

def g581p2 : Rule (edge g581) :=
  labelled_rule g581 g584 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg584) (by exact @boundg14) (by decide) (by decide)

theorem boundg582 : Universal (edge g582) 10 :=
  LeafCertificates.relabel g582 g216 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg216) (by decide)

theorem boundg586 : Universal (edge g586) 19 :=
  combine_pieces g586 g109 g556 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @boundg109) (by exact @boundg556) (by decide) (by decide)

theorem boundg590 : Universal (edge g590) 10 :=
  combine_pieces g590 g591 g98 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4]).get
    7 5 (by exact @boundg591) (by exact @boundg98) (by decide) (by decide)

theorem boundg592 : Universal (edge g592) 11 :=
  combine_pieces g592 g101 g576 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5]).get
    10 5 (by exact @boundg101) (by exact @boundg576) (by decide) (by decide)

def g594p3 : Rule (edge g594) :=
  labelled_rule g594 g596 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg596) (by exact @boundg14) (by decide) (by decide)

def g600p2 : Rule (edge g600) :=
  labelled_rule g600 g602 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg602) (by exact @boundg14) (by decide) (by decide)

theorem boundg603 : Universal (edge g603) 20 :=
  combine_pieces g603 g114 g556 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @boundg114) (by exact @boundg556) (by decide) (by decide)

theorem boundg607 : Universal (edge g607) 11 :=
  combine_pieces g607 g591 g106 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 6 (by exact @boundg591) (by exact @boundg106) (by decide) (by decide)

theorem boundg608 : Universal (edge g608) 12 :=
  combine_pieces g608 g109 g576 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 5 (by exact @boundg109) (by exact @boundg576) (by decide) (by decide)

theorem pruned224216168v1on1 : Universal (PendantPivot.Forward (edge g610) roots224216168v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g610) roots224216168v1o g613 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed224216168v1on1e0)

theorem pruned224216168v1on2 : Universal (PendantPivot.Forward (edge g610) roots224216168v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g610) roots224216168v1o g615 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed224216168v1on2e0)

theorem boundg618 : Universal (edge g618) 16 :=
  combine_pieces g618 g619 g57 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @boundg619) (by exact @boundg57) (by decide) (by decide)

theorem boundg624 : Universal (edge g624) 13 :=
  combine_pieces g624 g619 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    13 1 (by exact @boundg619) (by exact @boundg19) (by decide) (by decide)

theorem boundg626 : Universal (edge g626) 13 :=
  combine_pieces g626 g619 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg619) (by exact @boundg55) (by decide) (by decide)

theorem boundg628 : Universal (edge g628) 16 :=
  combine_pieces g628 g619 g48 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @boundg619) (by exact @boundg48) (by decide) (by decide)

theorem boundg633 : Universal (edge g633) 5 :=
  LeafCertificates.relabel g633 g576 ([2, 1, 3, 0]).get false (by decide) (by decide) (by exact @boundg576) (by decide)

def g634p8 : Rule (edge g634) :=
  labelled_rule g634 g635 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg635) (by exact @boundg14) (by decide) (by decide)

def g641p1 : Rule (edge g641) :=
  labelled_rule g641 g643 g19 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    12 1 (by exact @boundg643) (by exact @boundg19) (by decide) (by decide)

theorem boundg648 : Universal (edge g648) 10 :=
  by_window ([g648p0, g648p1] : List (Rule (edge g648))).get 10 0 3 (by decide) (by decide)

def g649p3 : Rule (edge g649) :=
  labelled_rule g649 g653 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg653) (by exact @boundg14) (by decide) (by decide)

def g661p8 : Rule (edge g661) :=
  labelled_rule g661 g662 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9]).get
    13 4 (by exact @boundg662) (by exact @boundg45) (by decide) (by decide)

def g664p8 : Rule (edge g664) :=
  labelled_rule g664 g662 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9]).get
    13 3 (by exact @boundg662) (by exact @boundg22) (by decide) (by decide)

def g665p8 : Rule (edge g665) :=
  labelled_rule g665 g662 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9]).get
    13 2 (by exact @boundg662) (by exact @boundg55) (by decide) (by decide)

def g667p7 : Rule (edge g667) :=
  labelled_rule g667 g668 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8]).get
    11 2 (by exact @boundg668) (by exact @boundg55) (by decide) (by decide)

def g674p0 : Rule (edge g674) :=
  labelled_rule g674 g14 g676 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg14) (by exact @boundg676) (by decide) (by decide)

def g679p0 : Rule (edge g679) :=
  labelled_rule g679 g14 g680 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg14) (by exact @boundg680) (by decide) (by decide)

def g681p0 : Rule (edge g681) :=
  labelled_rule g681 g14 g682 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg14) (by exact @boundg682) (by decide) (by decide)

def g684p0 : Rule (edge g684) :=
  labelled_rule g684 g14 g685 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg14) (by exact @boundg685) (by decide) (by decide)

def g684p1 : Rule (edge g684) :=
  labelled_rule g684 g687 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 5 (by exact @boundg687) (by exact @boundg98) (by decide) (by decide)

def g692p0 : Rule (edge g692) :=
  labelled_rule g692 g14 g693 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg14) (by exact @boundg693) (by decide) (by decide)

theorem boundg696 : Universal (edge g696) 9 :=
  LeafCertificates.relabel g696 g474 ([3, 0, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @boundg474) (by decide)

def g697p0 : Rule (edge g697) :=
  labelled_rule g697 g14 g698 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg14) (by exact @boundg698) (by decide) (by decide)

def g697p1 : Rule (edge g697) :=
  labelled_rule g697 g700 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg700) (by exact @boundg106) (by decide) (by decide)

def g702p1 : Rule (edge g702) :=
  labelled_rule g702 g687 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg687) (by exact @boundg106) (by decide) (by decide)

def g706p0 : Rule (edge g706) :=
  labelled_rule g706 g14 g707 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg14) (by exact @boundg707) (by decide) (by decide)

theorem boundg709 : Universal (edge g709) 16 :=
  combine_pieces g709 g109 g710 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 9 (by exact @boundg109) (by exact @boundg710) (by decide) (by decide)

def g711p0 : Rule (edge g711) :=
  labelled_rule g711 g14 g710 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg710) (by decide) (by decide)

def g711p1 : Rule (edge g711) :=
  labelled_rule g711 g712 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @boundg712) (by exact @boundg22) (by decide) (by decide)

def g713p0 : Rule (edge g713) :=
  labelled_rule g713 g14 g714 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg14) (by exact @boundg714) (by decide) (by decide)

def g716p1 : Rule (edge g716) :=
  labelled_rule g716 g712 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 2 (by exact @boundg712) (by exact @boundg55) (by decide) (by decide)

def g718p1 : Rule (edge g718) :=
  labelled_rule g718 g712 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg712) (by exact @boundg19) (by decide) (by decide)

def g718p5 : Rule (edge g718) :=
  labelled_rule g718 g719 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    10 0 (by exact @boundg719) (by exact @boundg14) (by decide) (by decide)

def g720p0 : Rule (edge g720) :=
  labelled_rule g720 g14 g721 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg14) (by exact @boundg721) (by decide) (by decide)

def g724p0 : Rule (edge g724) :=
  labelled_rule g724 g14 g725 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg14) (by exact @boundg725) (by decide) (by decide)

theorem boundg730 : Universal (edge g730) 8 :=
  LeafCertificates.relabel g730 g422 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg422) (by decide)

theorem boundg733 : Universal (edge g733) 13 :=
  combine_pieces g733 g734 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7]).get
    13 2 (by exact @boundg734) (by exact @boundg55) (by decide) (by decide)

def g740p3 : Rule (edge g740) :=
  labelled_rule g740 g743 g19 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg743) (by exact @boundg19) (by decide) (by decide)

def g748p1 : Rule (edge g748) :=
  labelled_rule g748 g712 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg712) (by exact @boundg45) (by decide) (by decide)

def g748p0 : Rule (edge g748) :=
  labelled_rule g748 g14 g749 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg14) (by exact @boundg749) (by decide) (by decide)

theorem boundg751 : Universal (edge g751) 18 :=
  combine_pieces g751 g752 g752 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    11 11 (by exact @boundg752) (by exact @boundg752) (by decide) (by decide)

theorem boundg758 : Universal (edge g758) 18 :=
  combine_pieces g758 g752 g660 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    11 11 (by exact @boundg752) (by exact @boundg660) (by decide) (by decide)

def g759p8 : Rule (edge g759) :=
  labelled_rule g759 g760 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9]).get
    13 4 (by exact @boundg760) (by exact @boundg45) (by decide) (by decide)

theorem boundg763 : Universal (edge g763) 11 :=
  combine_pieces g763 g764 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg764) (by exact @boundg55) (by decide) (by decide)

def g767p1 : Rule (edge g767) :=
  labelled_rule g767 g769 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg769) (by exact @boundg55) (by decide) (by decide)

def g765p1 : Rule (edge g765) :=
  labelled_rule g765 g769 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @boundg769) (by exact @boundg22) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
