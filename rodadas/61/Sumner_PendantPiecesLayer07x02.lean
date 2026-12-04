import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x10
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer06x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def a52 : PortOrder.Rule (edge g457) :=
  PortOrder.labelled g457 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g447 g14) (PortOrder.four_bounds g14 g22 g447 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg447) (by exact @boundg14))
    a52roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g457.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g447 g14) p)) (a52roles e.1) (a52roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a53 : PortOrder.Rule (edge g458) :=
  PortOrder.labelled g458 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g447 g14) (PortOrder.four_bounds g14 g45 g447 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg447) (by exact @boundg14))
    a53roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g458.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g447 g14) p)) (a53roles e.1) (a53roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed030184721v11on0e0 : Universal (edge g479) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g479))).get ([a54] : List (PortOrder.Rule (edge g479))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184721v11on1e0 : Universal (edge g480) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g480))).get ([a55] : List (PortOrder.Rule (edge g480))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg486 : Universal (edge g486) 12 :=
  combine_pieces g486 g170 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg170) (by exact @boundg55) (by decide) (by decide)

def g502p5 : Rule (edge g502) :=
  labelled_rule g502 g14 g504 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg14) (by exact @boundg504) (by decide) (by decide)

def g506p2 : Rule (edge g506) :=
  labelled_rule g506 g507 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg507) (by exact @boundg14) (by decide) (by decide)

noncomputable def a56 : PortOrder.Rule (edge g508) :=
  PortOrder.labelled g508 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g509 g14) (PortOrder.four_bounds g14 g22 g509 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg509) (by exact @boundg14))
    a56roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g508.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g509 g14) p)) (a56roles e.1) (a56roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a57 : PortOrder.Rule (edge g510) :=
  PortOrder.labelled g510 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g509 g14) (PortOrder.four_bounds g14 g45 g509 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg509) (by exact @boundg14))
    a57roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g510.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g509 g14) p)) (a57roles e.1) (a57roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg519 : Universal (edge g519) 12 :=
  LeafCertificates.relabel g519 g509 ([8, 1, 4, 5, 2, 3, 6, 9, 0, 7]).get false (by decide) (by decide) (by exact @boundg509) (by decide)

def g532p1 : Rule (edge g532) :=
  labelled_rule g532 g535 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg535) (by exact @boundg14) (by decide) (by decide)

noncomputable def a60 : PortOrder.Rule (edge g536) :=
  PortOrder.labelled g536 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g14 g55 g535 g14) (PortOrder.four_bounds g14 g55 g535 g14 (by exact @boundg14) (by exact @boundg55) (by exact @boundg535) (by exact @boundg14))
    a60roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g536.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g55 g535 g14) p)) (a60roles e.1) (a60roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a61 : PortOrder.Rule (edge g537) :=
  PortOrder.labelled g537 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g535 g14) (PortOrder.four_bounds g14 g22 g535 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg535) (by exact @boundg14))
    a61roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g537.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g535 g14) p)) (a61roles e.1) (a61roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a62 : PortOrder.Rule (edge g538) :=
  PortOrder.labelled g538 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g535 g14) (PortOrder.four_bounds g14 g45 g535 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg535) (by exact @boundg14))
    a62roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g538.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g535 g14) p)) (a62roles e.1) (a62roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a63 : PortOrder.Rule (edge g539) :=
  PortOrder.labelled g539 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g14 g98 g535 g14) (PortOrder.four_bounds g14 g98 g535 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg535) (by exact @boundg14))
    a63roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g539.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g535 g14) p)) (a63roles e.1) (a63roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg544 : Universal (edge g544) 18 :=
  LeafCertificates.relabel g544 g308 ([0, 4, 6, 7, 9, 10, 11, 12, 13, 1, 5, 2, 3, 8, 14, 15]).get false (by decide) (by decide) (by exact @boundg308) (by decide)

def g546p2 : Rule (edge g546) :=
  labelled_rule g546 g548 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg548) (by exact @boundg14) (by decide) (by decide)

noncomputable def a64 : PortOrder.Rule (edge g549) :=
  PortOrder.labelled g549 (PortOrder.four 0 6 10 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests g14 g106 g535 g14) (PortOrder.four_bounds g14 g106 g535 g14 (by exact @boundg14) (by exact @boundg106) (by exact @boundg535) (by exact @boundg14))
    a64roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g549.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g106 g535 g14) p)) (a64roles e.1) (a64roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg551 : Universal (edge g551) 19 :=
  combine_pieces g551 g109 g535 ([.inl 0, .inr 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @boundg109) (by exact @boundg535) (by decide) (by decide)

def g554p2 : Rule (edge g554) :=
  labelled_rule g554 g55 g555 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @boundg55) (by exact @boundg555) (by decide) (by decide)

theorem boundg560 : Universal (edge g560) 15 :=
  combine_pieces g560 g561 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inl 9]).get
    15 4 (by exact @boundg561) (by exact @boundg45) (by decide) (by decide)

def g559p2 : Rule (edge g559) :=
  labelled_rule g559 g55 g566 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 15 (by exact @boundg55) (by exact @boundg566) (by decide) (by decide)

def g572p4 : Rule (edge g572) :=
  labelled_rule g572 g14 g575 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg14) (by exact @boundg575) (by decide) (by decide)

def g569p2 : Rule (edge g569) :=
  labelled_rule g569 g55 g577 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 17 (by exact @boundg55) (by exact @boundg577) (by decide) (by decide)

theorem boundg581 : Universal (edge g581) 17 :=
  ScoreSeed.by_scores ([g581p0, g581p2] : List (Rule (edge g581))).get 17 7 8 (by decide) middle29

def g578p2 : Rule (edge g578) :=
  labelled_rule g578 g55 g586 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    2 19 (by exact @boundg55) (by exact @boundg586) (by decide) (by decide)

def g589p0 : Rule (edge g589) :=
  labelled_rule g589 g14 g590 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg590) (by decide) (by decide)

def g589p3 : Rule (edge g589) :=
  labelled_rule g589 g592 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg592) (by exact @boundg14) (by decide) (by decide)

theorem boundg594 : Universal (edge g594) 20 :=
  ScoreSeed.by_scores ([g594p0, g594p3] : List (Rule (edge g594))).get 20 9 10 (by decide) middle31

theorem boundg600 : Universal (edge g600) 19 :=
  ScoreSeed.by_scores ([g600p0, g600p2] : List (Rule (edge g600))).get 19 7 9 (by decide) middle32

def g597p2 : Rule (edge g597) :=
  labelled_rule g597 g55 g603 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    2 20 (by exact @boundg55) (by exact @boundg603) (by decide) (by decide)

def g606p0 : Rule (edge g606) :=
  labelled_rule g606 g14 g607 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg607) (by decide) (by decide)

def g606p3 : Rule (edge g606) :=
  labelled_rule g606 g608 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg608) (by exact @boundg14) (by decide) (by decide)

theorem short224216168v1o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra224216168v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g610) roots224216168v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216168v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216168v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216168v1on2 R ht (by omega)

noncomputable def a68 : PortOrder.Rule (edge g623) :=
  PortOrder.labelled g623 (PortOrder.four 0 9 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g14 g624 g45 g14) (PortOrder.four_bounds g14 g624 g45 g14 (by exact @boundg14) (by exact @boundg624) (by exact @boundg45) (by exact @boundg14))
    a68roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g623.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g624 g45 g14) p)) (a68roles e.1) (a68roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a69 : PortOrder.Rule (edge g625) :=
  PortOrder.labelled g625 (PortOrder.four 0 10 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 14 0)
    (PortOrder.forests g14 g626 g45 g14) (PortOrder.four_bounds g14 g626 g45 g14 (by exact @boundg14) (by exact @boundg626) (by exact @boundg45) (by exact @boundg14))
    a69roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g625.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g626 g45 g14) p)) (a69roles e.1) (a69roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g631p2 : Rule (edge g631) :=
  labelled_rule g631 g633 g45 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3]).get
    5 4 (by exact @boundg633) (by exact @boundg45) (by decide) (by decide)

theorem fixed224216674v1in1e0 : Universal (edge g634) 28 := by
  intro V _ R ht size; exact single g634p8 R ht (by change 28≤_; omega)

theorem boundg647 : Universal (edge g647) 10 :=
  combine_pieces g647 g648 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6]).get
    10 1 (by exact @boundg648) (by exact @boundg19) (by decide) (by decide)

theorem boundg649 : Universal (edge g649) 14 :=
  ScoreSeed.by_scores ([g649p0, g649p1, g649p3] : List (Rule (edge g649))).get 14 6 7 (by decide) middle36

noncomputable def a70 : PortOrder.Rule (edge g639) :=
  PortOrder.labelled g639 (PortOrder.four 0 7 6 1) (PortOrder.four 0 8 10 1) (PortOrder.four 0 14 10 14)
    (PortOrder.forests g14 g53 g582 g19) (PortOrder.four_bounds g14 g53 g582 g19 (by exact @boundg14) (by exact @boundg53) (by exact @boundg582) (by exact @boundg19))
    a70roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g639.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g53 g582 g19) p)) (a70roles e.1) (a70roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg674 : Universal (edge g674) 14 :=
  by_window ([g674p1, g674p0] : List (Rule (edge g674))).get 14 0 6 (by decide) (by decide)

theorem boundg679 : Universal (edge g679) 12 :=
  by_window ([g679p1, g679p0] : List (Rule (edge g679))).get 12 0 5 (by decide) (by decide)

theorem boundg692 : Universal (edge g692) 16 :=
  by_window ([g692p1, g692p0] : List (Rule (edge g692))).get 16 0 6 (by decide) (by decide)

theorem boundg695 : Universal (edge g695) 16 :=
  combine_pieces g695 g109 g696 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 9 (by exact @boundg109) (by exact @boundg696) (by decide) (by decide)

def g703p0 : Rule (edge g703) :=
  labelled_rule g703 g14 g696 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg14) (by exact @boundg696) (by decide) (by decide)

theorem boundg706 : Universal (edge g706) 18 :=
  by_window ([g706p0, g706p1] : List (Rule (edge g706))).get 18 0 6 (by decide) (by decide)

def g708p0 : Rule (edge g708) :=
  labelled_rule g708 g14 g709 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg14) (by exact @boundg709) (by decide) (by decide)

theorem boundg711 : Universal (edge g711) 15 :=
  by_window ([g711p0, g711p1] : List (Rule (edge g711))).get 15 0 3 (by decide) (by decide)

theorem boundg716 : Universal (edge g716) 14 :=
  by_window ([g716p0, g716p1] : List (Rule (edge g716))).get 14 0 2 (by decide) (by decide)

theorem boundg718 : Universal (edge g718) 12 :=
  by_window ([g718p1, g718p5] : List (Rule (edge g718))).get 12 6 0 (by decide) (by decide)

theorem boundg724 : Universal (edge g724) 16 :=
  by_window ([g724p0, g724p1] : List (Rule (edge g724))).get 16 0 5 (by decide) (by decide)

def g729p0 : Rule (edge g729) :=
  labelled_rule g729 g14 g730 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg730) (by decide) (by decide)

def g731p5 : Rule (edge g731) :=
  labelled_rule g731 g733 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg733) (by exact @boundg19) (by decide) (by decide)

theorem boundg748 : Universal (edge g748) 17 :=
  by_window ([g748p1, g748p0] : List (Rule (edge g748))).get 17 0 4 (by decide) (by decide)

theorem case226798825v0o (r t extra : ℕ) (_margin : 2≤r+2*t+extra) (ok : prunedExtra226798825v0o t≤extra) :
    Universal (PendantPivot.Growth (edge g750) 0 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g750)) (p:=0) (edge g751) roots226798825v0o 1
    ⟨label226798825v0o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=1+r) (t:=t) (extra:=extra) (edge g751) roots226798825v0o (by exact @boundg751)
    (by omega) (by decide) (fun h => by exact @short226798825v0o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots226798825v0o.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

def g762p7 : Rule (edge g762) :=
  labelled_rule g762 g763 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8]).get
    11 4 (by exact @boundg763) (by exact @boundg45) (by decide) (by decide)

theorem boundg766 : Universal (edge g766) 9 :=
  LeafCertificates.relabel g766 g696 ([4, 0, 1, 2, 3, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg696) (by decide)

theorem boundg767 : Universal (edge g767) 17 :=
  by_window ([g767p5, g767p1] : List (Rule (edge g767))).get 17 7 2 (by decide) (by decide)

def g773p0 : Rule (edge g773) :=
  labelled_rule g773 g14 g775 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg14) (by exact @boundg775) (by decide) (by decide)

def g776p7 : Rule (edge g776) :=
  labelled_rule g776 g777 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    12 4 (by exact @boundg777) (by exact @boundg45) (by decide) (by decide)

def g780p7 : Rule (edge g780) :=
  labelled_rule g780 g777 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9]).get
    12 3 (by exact @boundg777) (by exact @boundg22) (by decide) (by decide)

def g783p1 : Rule (edge g783) :=
  labelled_rule g783 g785 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg785) (by exact @boundg45) (by decide) (by decide)

def g783p7 : Rule (edge g783) :=
  labelled_rule g783 g777 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9]).get
    12 2 (by exact @boundg777) (by exact @boundg55) (by decide) (by decide)

def g786p7 : Rule (edge g786) :=
  labelled_rule g786 g777 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @boundg777) (by exact @boundg19) (by decide) (by decide)

theorem boundg791 : Universal (edge g791) 10 :=
  combine_pieces g791 g792 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    10 2 (by exact @boundg792) (by exact @boundg55) (by decide) (by decide)

def g794p2 : Rule (edge g794) :=
  labelled_rule g794 g797 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg797) (by exact @boundg14) (by decide) (by decide)

def g805p0 : Rule (edge g805) :=
  labelled_rule g805 g14 g807 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg14) (by exact @boundg807) (by decide) (by decide)

def g810p0 : Rule (edge g810) :=
  labelled_rule g810 g14 g811 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg14) (by exact @boundg811) (by decide) (by decide)

theorem boundg821 : Universal (edge g821) 11 :=
  LeafCertificates.relabel g821 g763 ([1, 2, 3, 4, 5, 0, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg763) (by decide)

def g824p0 : Rule (edge g824) :=
  labelled_rule g824 g14 g825 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg14) (by exact @boundg825) (by decide) (by decide)

def g827p0 : Rule (edge g827) :=
  labelled_rule g827 g14 g828 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg14) (by exact @boundg828) (by decide) (by decide)

theorem boundg831 : Universal (edge g831) 15 :=
  by_window ([g831p0, g831p1] : List (Rule (edge g831))).get 15 0 4 (by decide) (by decide)

def g841p0 : Rule (edge g841) :=
  labelled_rule g841 g14 g842 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg14) (by exact @boundg842) (by decide) (by decide)

def g845p0 : Rule (edge g845) :=
  labelled_rule g845 g14 g846 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg14) (by exact @boundg846) (by decide) (by decide)

def g865p1 : Rule (edge g865) :=
  labelled_rule g865 g866 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 4 (by exact @boundg866) (by exact @boundg45) (by decide) (by decide)

def g869p7 : Rule (edge g869) :=
  labelled_rule g869 g871 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg871) (by exact @boundg45) (by decide) (by decide)

def g873p6 : Rule (edge g873) :=
  labelled_rule g873 g874 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8]).get
    10 4 (by exact @boundg874) (by exact @boundg45) (by decide) (by decide)

def g873p1 : Rule (edge g873) :=
  labelled_rule g873 g866 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg866) (by exact @boundg55) (by decide) (by decide)

def g875p0 : Rule (edge g875) :=
  labelled_rule g875 g14 g877 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg14) (by exact @boundg877) (by decide) (by decide)

def g875p6 : Rule (edge g875) :=
  labelled_rule g875 g874 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8]).get
    10 3 (by exact @boundg874) (by exact @boundg22) (by decide) (by decide)

theorem boundg880 : Universal (edge g880) 13 :=
  LeafCertificates.relabel g880 g871 ([0, 7, 8, 1, 2, 3, 4, 5, 6, 9]).get false (by decide) (by decide) (by exact @boundg871) (by decide)

theorem boundg884 : Universal (edge g884) 10 :=
  LeafCertificates.relabel g884 g874 ([0, 6, 7, 1, 2, 3, 4, 5, 8]).get false (by decide) (by decide) (by exact @boundg874) (by decide)

def g869p1 : Rule (edge g869) :=
  labelled_rule g869 g866 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg866) (by exact @boundg22) (by decide) (by decide)

theorem boundg894 : Universal (edge g894) 16 :=
  combine_pieces g894 g660 g696 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6, .inr 7]).get
    11 9 (by exact @boundg660) (by exact @boundg696) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
