import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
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
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer07x01
import Sumner_PendantPiecesLayer07x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem fixed030184709v6on0e0 : Universal (edge g405) 26 := by
  intro V _ R ht size; exact single g405p2 R ht (by change 25≤_; omega)

noncomputable def a46 : PortOrder.Rule (edge g407) :=
  PortOrder.labelled g407 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g401 g14) (PortOrder.four_bounds g14 g22 g401 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg401) (by exact @boundg14))
    a46roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g407.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g401 g14) p)) (a46roles e.1) (a46roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a47 : PortOrder.Rule (edge g408) :=
  PortOrder.labelled g408 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g401 g14) (PortOrder.four_bounds g14 g45 g401 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg401) (by exact @boundg14))
    a47roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g408.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g401 g14) p)) (a47roles e.1) (a47roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g418p5 : Rule (edge g418) :=
  labelled_rule g418 g14 g421 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg14) (by exact @boundg421) (by decide) (by decide)

theorem fixed030184714v1on0e0 : Universal (edge g423) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g423))).get ([a48] : List (PortOrder.Rule (edge g423))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184714v1on1e0 : Universal (edge g424) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g424))).get ([a49] : List (PortOrder.Rule (edge g424))).get 30 15 (by decide) (by decide) (by decide)

def g425p1 : Rule (edge g425) :=
  labelled_rule g425 g427 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg427) (by exact @boundg14) (by decide) (by decide)

theorem fixed030184716v1on0e0 : Universal (edge g440) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g440))).get ([a51] : List (PortOrder.Rule (edge g440))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg449 : Universal (edge g449) 8 :=
  combine_pieces g449 g450 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    7 3 (by exact @boundg450) (by exact @boundg22) (by decide) (by decide)

theorem boundg452 : Universal (edge g452) 7 :=
  LeafCertificates.relabel g452 g450 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg450) (by decide)

def g448p4 : Rule (edge g448) :=
  labelled_rule g448 g14 g454 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg14) (by exact @boundg454) (by decide) (by decide)

theorem fixed030184716v6on0e0 : Universal (edge g457) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g457))).get ([a52] : List (PortOrder.Rule (edge g457))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184716v6on1e0 : Universal (edge g458) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g458))).get ([a53] : List (PortOrder.Rule (edge g458))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg465 : Universal (edge g465) 12 :=
  combine_pieces g465 g335 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @boundg335) (by exact @boundg22) (by decide) (by decide)

theorem boundg477 : Universal (edge g477) 7 :=
  combine_pieces g477 g450 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg450) (by exact @boundg55) (by decide) (by decide)

theorem boundg478 : Universal (edge g478) 12 :=
  LeafCertificates.relabel g478 g335 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg335) (by decide)

theorem pruned030184721v11on0 : Universal (PendantPivot.Forward (edge g472) roots030184721v11o 0) 28 :=
  PendantPivot.pruned_certificate (edge g472) roots030184721v11o g479 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184721v11on0e0)

theorem pruned030184721v11on1 : Universal (PendantPivot.Forward (edge g472) roots030184721v11o 1) 30 :=
  PendantPivot.pruned_certificate (edge g472) roots030184721v11o g480 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184721v11on1e0)

def g484p4 : Rule (edge g484) :=
  labelled_rule g484 g55 g486 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 12 (by exact @boundg55) (by exact @boundg486) (by decide) (by decide)

theorem fixed030184722v1on1e0 : Universal (edge g487) 28 :=
  LeafCertificates.relabel g487 g479 ([0, 1, 12, 13, 2, 5, 6, 3, 4, 7, 10, 11, 8, 9, 14]).get false (by decide) (by decide) (by exact @fixed030184721v11on0e0) (by decide)

theorem fixed030184722v1on2e0 : Universal (edge g488) 30 :=
  LeafCertificates.relabel g488 g480 ([0, 1, 12, 13, 2, 5, 6, 3, 4, 7, 10, 11, 8, 9, 14, 15]).get false (by decide) (by decide) (by exact @fixed030184721v11on1e0) (by decide)

theorem fixed030184722v6on1e0 : Universal (edge g491) 28 :=
  LeafCertificates.relabel g491 g479 ([0, 1, 2, 5, 6, 3, 4, 12, 13, 7, 10, 11, 8, 9, 14]).get false (by decide) (by decide) (by exact @fixed030184721v11on0e0) (by decide)

theorem fixed030184722v6on2e0 : Universal (edge g492) 30 :=
  LeafCertificates.relabel g492 g480 ([0, 1, 2, 5, 6, 3, 4, 12, 13, 7, 10, 11, 8, 9, 14, 15]).get false (by decide) (by decide) (by exact @fixed030184721v11on1e0) (by decide)

theorem fixed030184722v11on1e0 : Universal (edge g495) 28 :=
  LeafCertificates.relabel g495 g479 ([0, 1, 2, 5, 6, 3, 4, 7, 10, 11, 8, 9, 12, 13, 14]).get false (by decide) (by decide) (by exact @fixed030184721v11on0e0) (by decide)

theorem fixed030184722v11on2e0 : Universal (edge g496) 30 :=
  LeafCertificates.relabel g496 g480 ([0, 1, 2, 5, 6, 3, 4, 7, 10, 11, 8, 9, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @fixed030184721v11on1e0) (by decide)

def g502p0 : Rule (edge g502) :=
  labelled_rule g502 g503 g450 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 7 (by exact @boundg503) (by exact @boundg450) (by decide) (by decide)

def g506p1 : Rule (edge g506) :=
  labelled_rule g506 g503 g335 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 12 (by exact @boundg503) (by exact @boundg335) (by decide) (by decide)

theorem fixed131402546v2on1e0 : Universal (edge g508) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g508))).get ([a56] : List (PortOrder.Rule (edge g508))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed131402546v2on2e0 : Universal (edge g510) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g510))).get ([a57] : List (PortOrder.Rule (edge g510))).get 30 15 (by decide) (by decide) (by decide)

def g517p1 : Rule (edge g517) :=
  labelled_rule g517 g519 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg519) (by exact @boundg14) (by decide) (by decide)

noncomputable def a58 : PortOrder.Rule (edge g525) :=
  PortOrder.labelled g525 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g14 g55 g519 g14) (PortOrder.four_bounds g14 g55 g519 g14 (by exact @boundg14) (by exact @boundg55) (by exact @boundg519) (by exact @boundg14))
    a58roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g525.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g55 g519 g14) p)) (a58roles e.1) (a58roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a59 : PortOrder.Rule (edge g526) :=
  PortOrder.labelled g526 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g519 g14) (PortOrder.four_bounds g14 g22 g519 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg519) (by exact @boundg14))
    a59roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g526.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g519 g14) p)) (a59roles e.1) (a59roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg532 : Universal (edge g532) 18 :=
  ScoreSeed.by_scores ([g532p2, g532p1] : List (Rule (edge g532))).get 18 6 9 (by decide) middle24

theorem fixed131402672v2in0e0 : Universal (edge g536) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g536))).get ([a60] : List (PortOrder.Rule (edge g536))).get 26 13 (by decide) (by decide) (by decide)

theorem fixed131402672v2in1e0 : Universal (edge g537) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g537))).get ([a61] : List (PortOrder.Rule (edge g537))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed131402672v2in2e0 : Universal (edge g538) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g538))).get ([a62] : List (PortOrder.Rule (edge g538))).get 30 15 (by decide) (by decide) (by decide)

def g539p2 : Rule (edge g539) :=
  labelled_rule g539 g544 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg544) (by exact @boundg14) (by decide) (by decide)

theorem boundg546 : Universal (edge g546) 20 :=
  ScoreSeed.by_scores ([g546p0, g546p2] : List (Rule (edge g546))).get 20 7 10 (by decide) middle25

def g549p2 : Rule (edge g549) :=
  labelled_rule g549 g551 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg551) (by exact @boundg14) (by decide) (by decide)

theorem fixed213639142v3on0e0 : Universal (edge g554) 26 :=
  by_window ([g554p2, g554p8] : List (Rule (edge g554))).get 26 0 13 (by decide) (by decide)

def g559p9 : Rule (edge g559) :=
  labelled_rule g559 g560 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg560) (by exact @boundg14) (by decide) (by decide)

theorem boundg572 : Universal (edge g572) 17 :=
  ScoreSeed.by_scores ([g572p5, g572p4] : List (Rule (edge g572))).get 17 8 9 (by decide) (PortOrder.turn_middle (D:=edge g572) (E:=edge g573) (by decide) middle28 (by decide))

theorem boundg580 : Universal (edge g580) 20 :=
  combine_pieces g580 g581 g582 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 7, .inl 8, .inl 9]).get
    17 10 (by exact @boundg581) (by exact @boundg582) (by decide) (by decide)

theorem boundg589 : Universal (edge g589) 18 :=
  ScoreSeed.by_scores ([g589p0, g589p3] : List (Rule (edge g589))).get 18 7 9 (by decide) middle30

theorem boundg593 : Universal (edge g593) 20 :=
  combine_pieces g593 g594 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @boundg594) (by exact @boundg45) (by decide) (by decide)

theorem boundg599 : Universal (edge g599) 21 :=
  combine_pieces g599 g600 g582 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 10 (by exact @boundg600) (by exact @boundg582) (by decide) (by decide)

theorem boundg606 : Universal (edge g606) 20 :=
  ScoreSeed.by_scores ([g606p0, g606p3] : List (Rule (edge g606))).get 20 8 10 (by decide) middle33

theorem case224216168v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra224216168v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g609) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g609)) (p:=1) (edge g610) roots224216168v1o 2
    ⟨label224216168v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g610) roots224216168v1o (by exact @boundg610)
    (by omega) (by decide) (fun h => by exact @short224216168v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots224216168v1o.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed224216634v1in1e0 : Universal (edge g623) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g623))).get ([a68] : List (PortOrder.Rule (edge g623))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed224216634v1in2e0 : Universal (edge g625) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g625))).get ([a69] : List (PortOrder.Rule (edge g625))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg631 : Universal (edge g631) 13 :=
  by_window ([g631p0, g631p2] : List (Rule (edge g631))).get 13 0 4 (by decide) (by decide)

theorem pruned224216674v1in1 : Universal (PendantPivot.Forward (edge g628) roots224216674v1i 1) 28 :=
  PendantPivot.pruned_certificate (edge g628) roots224216674v1i g634 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed224216674v1in1e0)

def g644p1 : Rule (edge g644) :=
  labelled_rule g644 g647 g19 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    10 1 (by exact @boundg647) (by exact @boundg19) (by decide) (by decide)

def g644p3 : Rule (edge g644) :=
  labelled_rule g644 g649 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg649) (by exact @boundg14) (by decide) (by decide)

theorem boundg673 : Universal (edge g673) 14 :=
  combine_pieces g673 g674 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    14 2 (by exact @boundg674) (by exact @boundg55) (by decide) (by decide)

theorem boundg678 : Universal (edge g678) 12 :=
  combine_pieces g678 g679 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    12 2 (by exact @boundg679) (by exact @boundg55) (by decide) (by decide)

theorem boundg691 : Universal (edge g691) 16 :=
  combine_pieces g691 g692 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9]).get
    16 2 (by exact @boundg692) (by exact @boundg55) (by decide) (by decide)

def g694p0 : Rule (edge g694) :=
  labelled_rule g694 g14 g695 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg14) (by exact @boundg695) (by decide) (by decide)

theorem boundg703 : Universal (edge g703) 14 :=
  by_window ([g703p1, g703p0] : List (Rule (edge g703))).get 14 0 3 (by decide) (by decide)

theorem boundg705 : Universal (edge g705) 18 :=
  combine_pieces g705 g706 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10]).get
    18 2 (by exact @boundg706) (by exact @boundg55) (by decide) (by decide)

def g708p1 : Rule (edge g708) :=
  labelled_rule g708 g711 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @boundg711) (by exact @boundg106) (by decide) (by decide)

def g713p1 : Rule (edge g713) :=
  labelled_rule g713 g716 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg716) (by exact @boundg106) (by decide) (by decide)

def g717p1 : Rule (edge g717) :=
  labelled_rule g717 g718 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg718) (by exact @boundg106) (by decide) (by decide)

def g720p1 : Rule (edge g720) :=
  labelled_rule g720 g718 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 5 (by exact @boundg718) (by exact @boundg98) (by decide) (by decide)

theorem boundg723 : Universal (edge g723) 16 :=
  combine_pieces g723 g724 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @boundg724) (by exact @boundg55) (by decide) (by decide)

theorem boundg729 : Universal (edge g729) 14 :=
  by_window ([g729p0, g729p1] : List (Rule (edge g729))).get 14 0 4 (by decide) (by decide)

def g726p1 : Rule (edge g726) :=
  labelled_rule g726 g718 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg718) (by exact @boundg45) (by decide) (by decide)

def g731p1 : Rule (edge g731) :=
  labelled_rule g731 g718 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg718) (by exact @boundg22) (by decide) (by decide)

def g745p1 : Rule (edge g745) :=
  labelled_rule g745 g718 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg718) (by exact @boundg14) (by decide) (by decide)

def g704p1 : Rule (edge g704) :=
  labelled_rule g704 g748 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @boundg748) (by exact @boundg106) (by decide) (by decide)

noncomputable def site226798825v0o : PendantPivot.Record :=
  ⟨"c16-226798825",g750,0,true,2,prunedExtra226798825v0o,fun r t extra h ok => by exact @case226798825v0o r t extra h ok⟩

def g765p6 : Rule (edge g765) :=
  labelled_rule g765 g766 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7]).get
    9 4 (by exact @boundg766) (by exact @boundg45) (by decide) (by decide)

def g765p2 : Rule (edge g765) :=
  labelled_rule g765 g767 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg767) (by exact @boundg14) (by decide) (by decide)

theorem boundg773 : Universal (edge g773) 14 :=
  by_window ([g773p1, g773p0] : List (Rule (edge g773))).get 14 0 5 (by decide) (by decide)

def g788p6 : Rule (edge g788) :=
  labelled_rule g788 g791 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg791) (by exact @boundg19) (by decide) (by decide)

theorem boundg794 : Universal (edge g794) 14 :=
  ScoreSeed.by_scores ([g794p0, g794p5, g794p2] : List (Rule (edge g794))).get 14 6 8 (by decide) middle53

theorem boundg805 : Universal (edge g805) 15 :=
  by_window ([g805p1, g805p0] : List (Rule (edge g805))).get 15 0 5 (by decide) (by decide)

theorem boundg810 : Universal (edge g810) 13 :=
  by_window ([g810p1, g810p0] : List (Rule (edge g810))).get 13 0 4 (by decide) (by decide)

def g820p0 : Rule (edge g820) :=
  labelled_rule g820 g14 g821 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg14) (by exact @boundg821) (by decide) (by decide)

theorem boundg824 : Universal (edge g824) 17 :=
  by_window ([g824p0, g824p1] : List (Rule (edge g824))).get 17 0 5 (by decide) (by decide)

theorem boundg830 : Universal (edge g830) 15 :=
  combine_pieces g830 g831 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8, .inl 9]).get
    15 2 (by exact @boundg831) (by exact @boundg55) (by decide) (by decide)

theorem boundg840 : Universal (edge g840) 17 :=
  combine_pieces g840 g748 g19 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @boundg748) (by exact @boundg19) (by decide) (by decide)

theorem boundg850 : Universal (edge g850) 15 :=
  combine_pieces g850 g711 g19 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @boundg711) (by exact @boundg19) (by decide) (by decide)

theorem boundg862 : Universal (edge g862) 9 :=
  LeafCertificates.relabel g862 g766 ([2, 1, 0, 5, 3, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg766) (by decide)

def g878p1 : Rule (edge g878) :=
  labelled_rule g878 g880 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg880) (by exact @boundg19) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
