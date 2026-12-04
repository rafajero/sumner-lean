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
import Sumner_PendantPiecesLayer02x02
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg521 : Universal (edge g521) 10 :=
  combine_pieces g521 g522 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg522) (by exact @boundg19) (by decide) (by decide)

theorem boundg556 : Universal (edge g556) 12 :=
  LeafCertificates.relabel g556 g80 ([2, 1, 0, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg80) (by decide)

def g554p8 : Rule (edge g554) :=
  labelled_rule g554 g14 g557 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg14) (by exact @boundg557) (by decide) (by decide)

def g561p3 : Rule (edge g561) :=
  labelled_rule g561 g563 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg563) (by exact @boundg14) (by decide) (by decide)

theorem boundg576 : Universal (edge g576) 5 :=
  LeafCertificates.relabel g576 g543 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg543) (by decide)

def g581p0 : Rule (edge g581) :=
  labelled_rule g581 g14 g583 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg583) (by decide) (by decide)

theorem boundg584 : Universal (edge g584) 10 :=
  combine_pieces g584 g101 g585 ([.inl 0, .inr 0, .inl 1, .inl 2, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg101) (by exact @boundg585) (by decide) (by decide)

theorem boundg591 : Universal (edge g591) 7 :=
  LeafCertificates.relabel g591 g314 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg314) (by decide)

def g594p0 : Rule (edge g594) :=
  labelled_rule g594 g14 g595 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg595) (by decide) (by decide)

theorem boundg596 : Universal (edge g596) 11 :=
  combine_pieces g596 g101 g564 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5]).get
    10 5 (by exact @boundg101) (by exact @boundg564) (by decide) (by decide)

def g600p0 : Rule (edge g600) :=
  labelled_rule g600 g14 g601 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg601) (by decide) (by decide)

theorem boundg602 : Universal (edge g602) 12 :=
  combine_pieces g602 g109 g585 ([.inl 0, .inr 0, .inl 1, .inl 2, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg109) (by exact @boundg585) (by decide) (by decide)

theorem fixed224216168v1on1e0 : Universal (edge g613) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g613))).get ([a66] : List (PortOrder.Rule (edge g613))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed224216168v1on2e0 : Universal (edge g615) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g615))).get ([a67] : List (PortOrder.Rule (edge g615))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg619 : Universal (edge g619) 13 :=
  ScoreSeed.by_scores ([g619p2, g619p1] : List (Rule (edge g619))).get 13 6 7 (by decide) middle34

theorem boundg635 : Universal (edge g635) 14 :=
  combine_pieces g635 g636 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 4 (by exact @boundg636) (by exact @boundg45) (by decide) (by decide)

theorem boundg643 : Universal (edge g643) 12 :=
  combine_pieces g643 g56 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7]).get
    12 1 (by exact @boundg56) (by exact @boundg19) (by decide) (by decide)

def g644p0 : Rule (edge g644) :=
  labelled_rule g644 g14 g645 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg645) (by decide) (by decide)

def g648p0 : Rule (edge g648) :=
  labelled_rule g648 g14 g171 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg14) (by exact @boundg171) (by decide) (by decide)

theorem boundg653 : Universal (edge g653) 12 :=
  ScoreSeed.by_scores ([g653p0, g653p1, g653p3] : List (Rule (edge g653))).get 12 5 6 (by decide) middle37

theorem boundg659 : Universal (edge g659) 18 :=
  combine_pieces g659 g109 g660 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 11 (by exact @boundg109) (by exact @boundg660) (by decide) (by decide)

theorem boundg662 : Universal (edge g662) 13 :=
  combine_pieces g662 g663 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg663) (by exact @boundg55) (by decide) (by decide)

def g665p1 : Rule (edge g665) :=
  labelled_rule g665 g666 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @boundg666) (by exact @boundg106) (by decide) (by decide)

theorem boundg668 : Universal (edge g668) 11 :=
  combine_pieces g668 g669 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg669) (by exact @boundg55) (by decide) (by decide)

def g667p1 : Rule (edge g667) :=
  labelled_rule g667 g666 g98 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 5 (by exact @boundg666) (by exact @boundg98) (by decide) (by decide)

def g664p1 : Rule (edge g664) :=
  labelled_rule g664 g671 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @boundg671) (by exact @boundg106) (by decide) (by decide)

theorem boundg676 : Universal (edge g676) 12 :=
  combine_pieces g676 g109 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    12 1 (by exact @boundg109) (by exact @boundg19) (by decide) (by decide)

theorem boundg680 : Universal (edge g680) 10 :=
  combine_pieces g680 g101 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    10 1 (by exact @boundg101) (by exact @boundg19) (by decide) (by decide)

theorem boundg682 : Universal (edge g682) 15 :=
  combine_pieces g682 g101 g683 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 9 (by exact @boundg101) (by exact @boundg683) (by decide) (by decide)

theorem boundg685 : Universal (edge g685) 13 :=
  combine_pieces g685 g101 g686 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 7 (by exact @boundg101) (by exact @boundg686) (by decide) (by decide)

theorem boundg687 : Universal (edge g687) 10 :=
  LeafCertificates.relabel g687 g522 ([1, 2, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @boundg522) (by decide)

theorem boundg693 : Universal (edge g693) 12 :=
  combine_pieces g693 g109 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    12 2 (by exact @boundg109) (by exact @boundg55) (by decide) (by decide)

theorem boundg698 : Universal (edge g698) 14 :=
  combine_pieces g698 g109 g699 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 7 (by exact @boundg109) (by exact @boundg699) (by decide) (by decide)

theorem boundg700 : Universal (edge g700) 12 :=
  by_window ([g700p0, g700p1] : List (Rule (edge g700))).get 12 0 2 (by decide) (by decide)

theorem boundg707 : Universal (edge g707) 12 :=
  combine_pieces g707 g109 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @boundg109) (by exact @boundg22) (by decide) (by decide)

theorem boundg710 : Universal (edge g710) 9 :=
  LeafCertificates.relabel g710 g446 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg446) (by decide)

theorem boundg712 : Universal (edge g712) 6 :=
  LeafCertificates.relabel g712 g171 ([0, 4, 5, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg171) (by decide)

theorem boundg714 : Universal (edge g714) 15 :=
  combine_pieces g714 g109 g715 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 8 (by exact @boundg109) (by exact @boundg715) (by decide) (by decide)

theorem boundg719 : Universal (edge g719) 10 :=
  by_window ([g719p1, g719p5] : List (Rule (edge g719))).get 10 5 0 (by decide) (by decide)

theorem boundg721 : Universal (edge g721) 13 :=
  combine_pieces g721 g101 g722 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 7 (by exact @boundg101) (by exact @boundg722) (by decide) (by decide)

theorem boundg725 : Universal (edge g725) 10 :=
  combine_pieces g725 g101 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg101) (by exact @boundg22) (by decide) (by decide)

def g731p0 : Rule (edge g731) :=
  labelled_rule g731 g14 g732 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg732) (by decide) (by decide)

theorem boundg734 : Universal (edge g734) 13 :=
  by_window ([g734p0, g734p1] : List (Rule (edge g734))).get 13 0 3 (by decide) (by decide)

def g740p0 : Rule (edge g740) :=
  labelled_rule g740 g14 g741 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg741) (by decide) (by decide)

theorem boundg743 : Universal (edge g743) 10 :=
  combine_pieces g743 g744 g55 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    10 2 (by exact @boundg744) (by exact @boundg55) (by decide) (by decide)

theorem boundg749 : Universal (edge g749) 11 :=
  combine_pieces g749 g660 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg660) (by exact @boundg22) (by decide) (by decide)

theorem boundg752 : Universal (edge g752) 11 :=
  LeafCertificates.relabel g752 g669 ([1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @boundg669) (by decide)

theorem short226798825v0o (j ext : ℕ) (h : 14+j<18) (ok : prunedExtra226798825v0o j≤ext) :
    Universal (PendantPivot.Forward (edge g751) roots226798825v0o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798825v0on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798825v0on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798825v0on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798825v0on3 R ht (by omega)

theorem boundg760 : Universal (edge g760) 13 :=
  combine_pieces g760 g761 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg761) (by exact @boundg55) (by decide) (by decide)

theorem boundg764 : Universal (edge g764) 11 :=
  LeafCertificates.relabel g764 g660 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @boundg660) (by decide)

theorem boundg769 : Universal (edge g769) 13 :=
  combine_pieces g769 g770 g19 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 1 (by exact @boundg770) (by exact @boundg19) (by decide) (by decide)

theorem boundg778 : Universal (edge g778) 12 :=
  by_window ([g778p1, g778p0] : List (Rule (edge g778))).get 12 0 4 (by decide) (by decide)

def g780p0 : Rule (edge g780) :=
  labelled_rule g780 g14 g781 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg14) (by exact @boundg781) (by decide) (by decide)

theorem boundg784 : Universal (edge g784) 13 :=
  combine_pieces g784 g782 g686 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 7 (by exact @boundg782) (by exact @boundg686) (by decide) (by decide)

def g786p1 : Rule (edge g786) :=
  labelled_rule g786 g787 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg787) (by exact @boundg45) (by decide) (by decide)

def g788p1 : Rule (edge g788) :=
  labelled_rule g788 g787 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg787) (by exact @boundg22) (by decide) (by decide)

def g792p0 : Rule (edge g792) :=
  labelled_rule g792 g14 g793 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg14) (by exact @boundg793) (by decide) (by decide)

def g794p0 : Rule (edge g794) :=
  labelled_rule g794 g14 g795 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg795) (by decide) (by decide)

def g797p0 : Rule (edge g797) :=
  labelled_rule g797 g14 g799 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg799) (by decide) (by decide)

theorem boundg829 : Universal (edge g829) 9 :=
  LeafCertificates.relabel g829 g419 ([4, 0, 5, 6, 7, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg419) (by decide)

theorem boundg843 : Universal (edge g843) 9 :=
  LeafCertificates.relabel g843 g666 ([1, 0, 4, 5, 2, 3]).get true (by decide) (by decide) (by exact @boundg666) (by decide)

def g845p4 : Rule (edge g845) :=
  labelled_rule g845 g848 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 3 (by exact @boundg848) (by exact @boundg22) (by decide) (by decide)

def g851p4 : Rule (edge g851) :=
  labelled_rule g851 g852 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @boundg852) (by exact @boundg22) (by decide) (by decide)

theorem boundg856 : Universal (edge g856) 18 :=
  combine_pieces g856 g660 g660 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    11 11 (by exact @boundg660) (by exact @boundg660) (by decide) (by decide)

theorem boundg858 : Universal (edge g858) 13 :=
  combine_pieces g858 g770 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 2 (by exact @boundg770) (by exact @boundg55) (by decide) (by decide)

theorem boundg860 : Universal (edge g860) 11 :=
  combine_pieces g860 g671 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg671) (by exact @boundg55) (by decide) (by decide)

theorem boundg867 : Universal (edge g867) 15 :=
  by_window ([g867p1] : List (Rule (edge g867))).get 15 4 4 (by decide) (by decide)

theorem boundg870 : Universal (edge g870) 16 :=
  combine_pieces g870 g660 g683 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6]).get
    11 9 (by exact @boundg660) (by exact @boundg683) (by decide) (by decide)

theorem boundg872 : Universal (edge g872) 13 :=
  by_window ([g872p1] : List (Rule (edge g872))).get 13 4 3 (by decide) (by decide)

def g878p5 : Rule (edge g878) :=
  labelled_rule g878 g879 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @boundg879) (by exact @boundg22) (by decide) (by decide)

theorem boundg883 : Universal (edge g883) 10 :=
  combine_pieces g883 g314 g790 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg314) (by exact @boundg790) (by decide) (by decide)

def g881p5 : Rule (edge g881) :=
  labelled_rule g881 g879 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg879) (by exact @boundg55) (by decide) (by decide)

theorem boundg887 : Universal (edge g887) 9 :=
  combine_pieces g887 g314 g888 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg314) (by exact @boundg888) (by decide) (by decide)

theorem boundg897 : Universal (edge g897) 14 :=
  combine_pieces g897 g660 g699 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5, .inr 6]).get
    11 7 (by exact @boundg660) (by exact @boundg699) (by decide) (by decide)

theorem boundg911 : Universal (edge g911) 15 :=
  combine_pieces g911 g660 g715 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5, .inr 6, .inr 7]).get
    11 8 (by exact @boundg660) (by exact @boundg715) (by decide) (by decide)

theorem boundg914 : Universal (edge g914) 14 :=
  combine_pieces g914 g660 g722 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6]).get
    11 7 (by exact @boundg660) (by exact @boundg722) (by decide) (by decide)

theorem boundg917 : Universal (edge g917) 13 :=
  combine_pieces g917 g660 g918 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3, .inr 4, .inr 5]).get
    11 6 (by exact @boundg660) (by exact @boundg918) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
