import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x05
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
import Sumner_PendantPiecesLayer02x02
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer03x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg563 : Universal (edge g563) 9 :=
  combine_pieces g563 g69 g564 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inr 2, .inr 3, .inr 4, .inl 3]).get
    6 5 (by exact @boundg69) (by exact @boundg564) (by decide) (by decide)

theorem boundg583 : Universal (edge g583) 9 :=
  combine_pieces g583 g503 g98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    5 5 (by exact @boundg503) (by exact @boundg98) (by decide) (by decide)

theorem boundg595 : Universal (edge g595) 11 :=
  LeafCertificates.relabel g595 g547 ([0, 4, 5, 2, 3, 6, 7, 1, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg547) (by decide)

theorem boundg601 : Universal (edge g601) 10 :=
  combine_pieces g601 g503 g106 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    5 6 (by exact @boundg503) (by exact @boundg106) (by decide) (by decide)

theorem boundg610 : Universal (edge g610) 16 :=
  combine_pieces g610 g611 g57 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @boundg611) (by exact @boundg57) (by decide) (by decide)

theorem pruned224216168v1on0 : Universal (PendantPivot.Forward (edge g610) roots224216168v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g610) roots224216168v1o g612 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed224216168v1on0e0)

noncomputable def a66 : PortOrder.Rule (edge g613) :=
  PortOrder.labelled g613 (PortOrder.four 0 9 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g14 g614 g45 g14) (PortOrder.four_bounds g14 g614 g45 g14 (by exact @boundg14) (by exact @boundg614) (by exact @boundg45) (by exact @boundg14))
    a66roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g613.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g614 g45 g14) p)) (a66roles e.1) (a66roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a67 : PortOrder.Rule (edge g615) :=
  PortOrder.labelled g615 (PortOrder.four 0 10 4 0) (PortOrder.four 0 13 4 0) (PortOrder.four 0 13 14 0)
    (PortOrder.forests g14 g616 g45 g14) (PortOrder.four_bounds g14 g616 g45 g14 (by exact @boundg14) (by exact @boundg616) (by exact @boundg45) (by exact @boundg14))
    a67roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g615.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g616 g45 g14) p)) (a67roles e.1) (a67roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g619p1 : Rule (edge g619) :=
  labelled_rule g619 g14 g621 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg14) (by exact @boundg621) (by decide) (by decide)

theorem pruned224216634v1in0 : Universal (PendantPivot.Forward (edge g618) roots224216634v1i 0) 26 :=
  PendantPivot.pruned_certificate (edge g618) roots224216634v1i g622 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed224216634v1in0e0)

theorem boundg636 : Universal (edge g636) 14 :=
  by_window ([g636p0, g636p2] : List (Rule (edge g636))).get 14 0 4 (by decide) (by decide)

theorem boundg645 : Universal (edge g645) 9 :=
  combine_pieces g645 g69 g646 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg69) (by exact @boundg646) (by decide) (by decide)

def g649p0 : Rule (edge g649) :=
  labelled_rule g649 g14 g650 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg650) (by decide) (by decide)

def g649p1 : Rule (edge g649) :=
  labelled_rule g649 g651 g19 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg651) (by exact @boundg19) (by decide) (by decide)

def g653p0 : Rule (edge g653) :=
  labelled_rule g653 g14 g654 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg14) (by exact @boundg654) (by decide) (by decide)

def g653p1 : Rule (edge g653) :=
  labelled_rule g653 g656 g19 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    7 1 (by exact @boundg656) (by exact @boundg19) (by decide) (by decide)

theorem boundg660 : Universal (edge g660) 11 :=
  by_window ([g660p0] : List (Rule (edge g660))).get 11 2 4 (by decide) (by decide)

theorem boundg663 : Universal (edge g663) 13 :=
  by_window ([g663p1] : List (Rule (edge g663))).get 13 1 6 (by decide) (by decide)

theorem boundg666 : Universal (edge g666) 9 :=
  LeafCertificates.relabel g666 g302 ([0, 1, 4, 5, 2, 3]).get true (by decide) (by decide) (by exact @boundg302) (by decide)

theorem boundg669 : Universal (edge g669) 11 :=
  by_window ([g669p1] : List (Rule (edge g669))).get 11 1 5 (by decide) (by decide)

theorem boundg671 : Universal (edge g671) 11 :=
  by_window ([g671p1] : List (Rule (edge g671))).get 11 3 3 (by decide) (by decide)

theorem boundg686 : Universal (edge g686) 7 :=
  LeafCertificates.relabel g686 g359 ([1, 0, 4, 2, 3, 5]).get false (by decide) (by decide) (by exact @boundg359) (by decide)

def g688p1 : Rule (edge g688) :=
  labelled_rule g688 g689 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg689) (by exact @boundg98) (by decide) (by decide)

def g700p1 : Rule (edge g700) :=
  labelled_rule g700 g701 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg701) (by exact @boundg55) (by decide) (by decide)

def g703p1 : Rule (edge g703) :=
  labelled_rule g703 g701 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg701) (by exact @boundg22) (by decide) (by decide)

def g706p1 : Rule (edge g706) :=
  labelled_rule g706 g69 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg69) (by exact @boundg106) (by decide) (by decide)

def g719p1 : Rule (edge g719) :=
  labelled_rule g719 g701 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg701) (by exact @boundg19) (by decide) (by decide)

def g719p5 : Rule (edge g719) :=
  labelled_rule g719 g689 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5]).get
    8 0 (by exact @boundg689) (by exact @boundg14) (by decide) (by decide)

def g724p1 : Rule (edge g724) :=
  labelled_rule g724 g69 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @boundg69) (by exact @boundg98) (by decide) (by decide)

def g726p0 : Rule (edge g726) :=
  labelled_rule g726 g14 g727 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg14) (by exact @boundg727) (by decide) (by decide)

def g729p1 : Rule (edge g729) :=
  labelled_rule g729 g69 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg69) (by exact @boundg45) (by decide) (by decide)

theorem boundg732 : Universal (edge g732) 11 :=
  combine_pieces g732 g69 g722 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg69) (by exact @boundg722) (by decide) (by decide)

def g734p0 : Rule (edge g734) :=
  labelled_rule g734 g14 g735 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg14) (by exact @boundg735) (by decide) (by decide)

def g734p1 : Rule (edge g734) :=
  labelled_rule g734 g69 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    6 3 (by exact @boundg69) (by exact @boundg22) (by decide) (by decide)

def g736p0 : Rule (edge g736) :=
  labelled_rule g736 g14 g737 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg737) (by decide) (by decide)

def g736p4 : Rule (edge g736) :=
  labelled_rule g736 g738 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg738) (by exact @boundg19) (by decide) (by decide)

theorem boundg741 : Universal (edge g741) 9 :=
  combine_pieces g741 g503 g742 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    5 5 (by exact @boundg503) (by exact @boundg742) (by decide) (by decide)

theorem boundg744 : Universal (edge g744) 10 :=
  by_window ([g744p0] : List (Rule (edge g744))).get 10 0 5 (by decide) (by decide)

def g745p2 : Rule (edge g745) :=
  labelled_rule g745 g747 g19 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg747) (by exact @boundg19) (by decide) (by decide)

theorem pruned226798825v0on0 : Universal (PendantPivot.Forward (edge g751) roots226798825v0o 0) 28 :=
  PendantPivot.pruned_certificate (edge g751) roots226798825v0o g753 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed226798825v0on0e0)

theorem pruned226798825v0on1 : Universal (PendantPivot.Forward (edge g751) roots226798825v0o 1) 30 :=
  PendantPivot.pruned_certificate (edge g751) roots226798825v0o g754 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed226798825v0on1e0)

theorem pruned226798825v0on2 : Universal (PendantPivot.Forward (edge g751) roots226798825v0o 2) 32 :=
  PendantPivot.pruned_certificate (edge g751) roots226798825v0o g755 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed226798825v0on2e0)

theorem pruned226798825v0on3 : Universal (PendantPivot.Forward (edge g751) roots226798825v0o 3) 34 :=
  PendantPivot.pruned_certificate (edge g751) roots226798825v0o g756 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed226798825v0on3e0)

theorem boundg761 : Universal (edge g761) 13 :=
  by_window ([g761p1] : List (Rule (edge g761))).get 13 2 5 (by decide) (by decide)

def g767p5 : Rule (edge g767) :=
  labelled_rule g767 g768 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6]).get
    7 4 (by exact @boundg768) (by exact @boundg45) (by decide) (by decide)

theorem boundg770 : Universal (edge g770) 13 :=
  by_window ([g770p1] : List (Rule (edge g770))).get 13 3 4 (by decide) (by decide)

def g778p0 : Rule (edge g778) :=
  labelled_rule g778 g14 g779 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg14) (by exact @boundg779) (by decide) (by decide)

theorem boundg781 : Universal (edge g781) 15 :=
  combine_pieces g781 g782 g683 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    9 9 (by exact @boundg782) (by exact @boundg683) (by decide) (by decide)

theorem boundg787 : Universal (edge g787) 8 :=
  combine_pieces g787 g689 g19 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg689) (by exact @boundg19) (by decide) (by decide)

theorem boundg793 : Universal (edge g793) 7 :=
  LeafCertificates.relabel g793 g383 ([1, 0, 3, 4, 2, 5]).get false (by decide) (by decide) (by exact @boundg383) (by decide)

theorem boundg795 : Universal (edge g795) 9 :=
  combine_pieces g795 g453 g790 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    5 5 (by exact @boundg453) (by exact @boundg790) (by decide) (by decide)

def g794p5 : Rule (edge g794) :=
  labelled_rule g794 g796 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg796) (by exact @boundg19) (by decide) (by decide)

theorem boundg799 : Universal (edge g799) 8 :=
  combine_pieces g799 g503 g800 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    5 4 (by exact @boundg503) (by exact @boundg800) (by decide) (by decide)

def g805p1 : Rule (edge g805) :=
  labelled_rule g805 g806 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @boundg806) (by exact @boundg98) (by decide) (by decide)

def g810p1 : Rule (edge g810) :=
  labelled_rule g810 g806 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg806) (by exact @boundg45) (by decide) (by decide)

def g814p1 : Rule (edge g814) :=
  labelled_rule g814 g806 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg806) (by exact @boundg22) (by decide) (by decide)

def g816p5 : Rule (edge g816) :=
  labelled_rule g816 g817 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg817) (by exact @boundg45) (by decide) (by decide)

def g820p1 : Rule (edge g820) :=
  labelled_rule g820 g701 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg701) (by exact @boundg45) (by decide) (by decide)

def g824p1 : Rule (edge g824) :=
  labelled_rule g824 g826 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg826) (by exact @boundg98) (by decide) (by decide)

def g831p1 : Rule (edge g831) :=
  labelled_rule g831 g826 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg826) (by exact @boundg45) (by decide) (by decide)

def g836p1 : Rule (edge g836) :=
  labelled_rule g836 g826 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg826) (by exact @boundg22) (by decide) (by decide)

def g837p5 : Rule (edge g837) :=
  labelled_rule g837 g838 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg838) (by exact @boundg45) (by decide) (by decide)

def g841p5 : Rule (edge g841) :=
  labelled_rule g841 g838 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 3 (by exact @boundg838) (by exact @boundg22) (by decide) (by decide)

theorem boundg848 : Universal (edge g848) 10 :=
  combine_pieces g848 g849 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg849) (by exact @boundg55) (by decide) (by decide)

theorem boundg852 : Universal (edge g852) 8 :=
  combine_pieces g852 g853 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    8 2 (by exact @boundg853) (by exact @boundg55) (by decide) (by decide)

def g867p1 : Rule (edge g867) :=
  labelled_rule g867 g868 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg868) (by exact @boundg45) (by decide) (by decide)

def g872p1 : Rule (edge g872) :=
  labelled_rule g872 g868 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg868) (by exact @boundg22) (by decide) (by decide)

theorem boundg879 : Universal (edge g879) 8 :=
  combine_pieces g879 g689 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    8 2 (by exact @boundg689) (by exact @boundg55) (by decide) (by decide)

theorem boundg888 : Universal (edge g888) 4 :=
  LeafCertificates.relabel g888 g806 ([0, 2, 3, 1]).get true (by decide) (by decide) (by exact @boundg806) (by decide)

def g885p4 : Rule (edge g885) :=
  labelled_rule g885 g889 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg889) (by exact @boundg55) (by decide) (by decide)

def g916p4 : Rule (edge g916) :=
  labelled_rule g916 g919 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg919) (by exact @boundg45) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
