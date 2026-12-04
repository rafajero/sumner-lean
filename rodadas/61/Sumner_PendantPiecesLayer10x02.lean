import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x10
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer09x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g539p0 : Rule (edge g539) :=
  labelled_rule g539 g14 g540 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg14) (by exact @boundg540) (by decide) (by decide)

theorem boundg542 : Universal (edge g542) 22 :=
  LeafCertificates.relabel g542 g250 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]).get false (by decide) (by decide) (by exact @boundg250) (by decide)

def g539p5 : Rule (edge g539) :=
  labelled_rule g539 g14 g545 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg14) (by exact @boundg545) (by decide) (by decide)

def g549p0 : Rule (edge g549) :=
  labelled_rule g549 g14 g550 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg14) (by exact @boundg550) (by decide) (by decide)

theorem boundg553 : Universal (edge g553) 18 :=
  LeafCertificates.relabel g553 g531 ([0, 9, 10, 2, 3, 11, 12, 1, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg531) (by decide)

theorem boundg567 : Universal (edge g567) 18 :=
  combine_pieces g567 g568 g22 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2]).get
    18 3 (by exact @boundg568) (by exact @boundg22) (by decide) (by decide)

theorem boundg570 : Universal (edge g570) 18 :=
  combine_pieces g570 g568 g45 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3]).get
    18 4 (by exact @boundg568) (by exact @boundg45) (by decide) (by decide)

def g569p3 : Rule (edge g569) :=
  labelled_rule g569 g571 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @boundg571) (by exact @boundg14) (by decide) (by decide)

theorem boundg579 : Universal (edge g579) 18 :=
  LeafCertificates.relabel g579 g540 ([0, 9, 10, 2, 3, 11, 12, 1, 4, 5, 6, 7, 8, 13, 14, 15]).get true (by decide) (by decide) (by exact @boundg540) (by decide)

def g578p3 : Rule (edge g578) :=
  labelled_rule g578 g587 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg587) (by exact @boundg14) (by decide) (by decide)

def g578p8 : Rule (edge g578) :=
  labelled_rule g578 g14 g588 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg14) (by exact @boundg588) (by decide) (by decide)

theorem boundg598 : Universal (edge g598) 18 :=
  LeafCertificates.relabel g598 g550 ([0, 9, 10, 2, 3, 11, 12, 1, 4, 5, 6, 7, 8, 13, 14, 15, 16]).get true (by decide) (by decide) (by exact @boundg550) (by decide)

def g597p3 : Rule (edge g597) :=
  labelled_rule g597 g604 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    22 0 (by exact @boundg604) (by exact @boundg14) (by decide) (by decide)

def g597p8 : Rule (edge g597) :=
  labelled_rule g597 g14 g605 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg14) (by exact @boundg605) (by decide) (by decide)

theorem short224216634v1i (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra224216634v1i j≤ext) :
    Universal (PendantPivot.Forward (edge g618) roots224216634v1i j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216634v1in0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216634v1in1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216634v1in2 R ht (by omega)

def g629p8 : Rule (edge g629) :=
  labelled_rule g629 g630 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg630) (by exact @boundg14) (by decide) (by decide)

def g641p3 : Rule (edge g641) :=
  labelled_rule g641 g644 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg644) (by exact @boundg14) (by decide) (by decide)

theorem boundg688 : Universal (edge g688) 17 :=
  by_window ([g688p1, g688p7] : List (Rule (edge g688))).get 17 8 1 (by decide) (by decide)

def g726p6 : Rule (edge g726) :=
  labelled_rule g726 g728 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg728) (by exact @boundg19) (by decide) (by decide)

def g740p2 : Rule (edge g740) :=
  labelled_rule g740 g745 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg745) (by exact @boundg14) (by decide) (by decide)

def g762p2 : Rule (edge g762) :=
  labelled_rule g762 g765 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg765) (by exact @boundg14) (by decide) (by decide)

def g771p8 : Rule (edge g771) :=
  labelled_rule g771 g772 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg772) (by exact @boundg45) (by decide) (by decide)

def g788p0 : Rule (edge g788) :=
  labelled_rule g788 g14 g789 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg789) (by decide) (by decide)

def g803p8 : Rule (edge g803) :=
  labelled_rule g803 g804 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 4 (by exact @boundg804) (by exact @boundg45) (by decide) (by decide)

def g808p7 : Rule (edge g808) :=
  labelled_rule g808 g809 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 4 (by exact @boundg809) (by exact @boundg45) (by decide) (by decide)

def g814p0 : Rule (edge g814) :=
  labelled_rule g814 g14 g815 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg14) (by exact @boundg815) (by decide) (by decide)

theorem boundg819 : Universal (edge g819) 16 :=
  combine_pieces g819 g820 g19 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @boundg820) (by exact @boundg19) (by decide) (by decide)

def g822p8 : Rule (edge g822) :=
  labelled_rule g822 g823 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 4 (by exact @boundg823) (by exact @boundg45) (by decide) (by decide)

theorem boundg833 : Universal (edge g833) 15 :=
  combine_pieces g833 g660 g834 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5, .inr 6, .inr 7]).get
    11 8 (by exact @boundg660) (by exact @boundg834) (by decide) (by decide)

def g836p0 : Rule (edge g836) :=
  labelled_rule g836 g14 g834 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg834) (by decide) (by decide)

def g851p1 : Rule (edge g851) :=
  labelled_rule g851 g854 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg854) (by exact @boundg19) (by decide) (by decide)

theorem boundg864 : Universal (edge g864) 7 :=
  LeafCertificates.relabel g864 g815 ([1, 0, 4, 2, 3, 5, 6]).get true (by decide) (by decide) (by exact @boundg815) (by decide)

def g881p2 : Rule (edge g881) :=
  labelled_rule g881 g885 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg885) (by exact @boundg14) (by decide) (by decide)

theorem boundg892 : Universal (edge g892) 16 :=
  combine_pieces g892 g820 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @boundg820) (by exact @boundg55) (by decide) (by decide)

def g893p7 : Rule (edge g893) :=
  labelled_rule g893 g895 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg895) (by exact @boundg45) (by decide) (by decide)

theorem boundg904 : Universal (edge g904) 14 :=
  LeafCertificates.relabel g904 g895 ([0, 7, 8, 1, 2, 3, 4, 5, 6, 9, 10]).get false (by decide) (by decide) (by exact @boundg895) (by decide)

theorem boundg916 : Universal (edge g916) 21 :=
  ScoreSeed.by_scores ([g916p0, g916p4, g916p1] : List (Rule (edge g916))).get 21 9 12 (by decide) middle69

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
