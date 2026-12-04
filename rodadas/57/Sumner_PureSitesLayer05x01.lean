import Sumner_LeafCertificates
import Sumner_PureSites04
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg402 : Universal (edge g402) 24 :=
  ScoreSeed.by_scores ([g402p2, g402p7, g402p1] : List (Rule (edge g402))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g402) (E:=edge g403) (by decide) middle46 (by decide))

theorem boundg412 : Universal (edge g412) 14 :=
  by_window ([g412p0, g412p4, g412p5] : List (Rule (edge g412))).get 14 0 7 (by decide) (by decide)

theorem boundg434 : Universal (edge g434) 25 :=
  ScoreSeed.by_scores ([g434p2, g434p8] : List (Rule (edge g434))).get 25 9 13 (by decide) middle51

theorem boundg446 : Universal (edge g446) 14 :=
  combine_pieces g446 g447 g253 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg447) (by exact @boundg253) (by decide) (by decide)

theorem boundg452 : Universal (edge g452) 12 :=
  combine_pieces g452 g447 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg447) (by exact @boundg52) (by decide) (by decide)

def g450p3 : Rule (edge g450) :=
  labelled_rule g450 g453 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg453) (by exact @boundg3) (by decide) (by decide)

theorem boundg461 : Universal (edge g461) 22 :=
  ScoreSeed.by_scores ([g461p2, g461p1, g461p6] : List (Rule (edge g461))).get 22 8 12 (by decide) middle56

theorem boundg489 : Universal (edge g489) 10 :=
  ScoreSeed.by_scores ([g489p0, g489p2, g489p1, g489p5] : List (Rule (edge g489))).get 10 4 5 (by decide) middle62

def g512p6 : Rule (edge g512) :=
  labelled_rule g512 g24 g517 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8)]).get
    2 9 (by exact @boundg24) (by exact @boundg517) (by decide) (by decide)

def g542p1 : Rule (edge g542) :=
  labelled_rule g542 g544 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg544) (by exact @boundg13) (by decide) (by decide)

theorem boundg554 : Universal (edge g554) 8 :=
  combine_pieces g554 g555 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    8 2 (by exact @boundg555) (by exact @boundg24) (by decide) (by decide)

theorem boundg568 : Universal (edge g568) 22 :=
  ScoreSeed.by_scores ([g568p2, g568p1, g568p6] : List (Rule (edge g568))).get 22 8 12 (by decide) (PortOrder.turn_middle (D:=edge g568) (E:=edge g569) (by decide) middle77 (by decide))

def g581p1 : Rule (edge g581) :=
  labelled_rule g581 g583 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 1 (by exact @boundg583) (by exact @boundg13) (by decide) (by decide)

def g584p0 : Rule (edge g584) :=
  labelled_rule g584 g13 g585 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg585) (by decide) (by decide)

def g584p1 : Rule (edge g584) :=
  labelled_rule g584 g583 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg583) (by exact @boundg3) (by decide) (by decide)

def g586p0 : Rule (edge g586) :=
  labelled_rule g586 g13 g587 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg587) (by decide) (by decide)

theorem boundg588 : Universal (edge g588) 11 :=
  by_window ([g588p3, g588p0] : List (Rule (edge g588))).get 11 1 5 (by decide) (by decide)

def g613p4 : Rule (edge g613) :=
  labelled_rule g613 g3 g615 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg615) (by decide) (by decide)

def g617p0 : Rule (edge g617) :=
  labelled_rule g617 g13 g618 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg618) (by decide) (by decide)

def g620p1 : Rule (edge g620) :=
  labelled_rule g620 g622 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg622) (by exact @boundg13) (by decide) (by decide)

theorem boundg632 : Universal (edge g632) 11 :=
  by_window ([g632p1, g632p2] : List (Rule (edge g632))).get 11 3 0 (by decide) (by decide)

def g638p0 : Rule (edge g638) :=
  labelled_rule g638 g13 g639 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg639) (by decide) (by decide)

def g642p3 : Rule (edge g642) :=
  labelled_rule g642 g3 g645 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg645) (by decide) (by decide)

def g648p0 : Rule (edge g648) :=
  labelled_rule g648 g13 g649 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg649) (by decide) (by decide)

def g648p3 : Rule (edge g648) :=
  labelled_rule g648 g645 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg645) (by exact @boundg3) (by decide) (by decide)

def g648p6 : Rule (edge g648) :=
  labelled_rule g648 g26 g652 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 9 (by exact @boundg26) (by exact @boundg652) (by decide) (by decide)

theorem boundg662 : Universal (edge g662) 15 :=
  combine_pieces g662 g447 g211 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 7 (by exact @boundg447) (by exact @boundg211) (by decide) (by decide)

theorem boundg665 : Universal (edge g665) 13 :=
  combine_pieces g665 g447 g222 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 5 (by exact @boundg447) (by exact @boundg222) (by decide) (by decide)

theorem boundg670 : Universal (edge g670) 11 :=
  combine_pieces g670 g447 g477 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg447) (by exact @boundg477) (by decide) (by decide)

def g668p3 : Rule (edge g668) :=
  labelled_rule g668 g672 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg672) (by exact @boundg3) (by decide) (by decide)

theorem boundg694 : Universal (edge g694) 12 :=
  by_window ([g694p0, g694p2] : List (Rule (edge g694))).get 12 0 6 (by decide) (by decide)

theorem boundg698 : Universal (edge g698) 10 :=
  by_window ([g698p0, g698p2] : List (Rule (edge g698))).get 10 0 5 (by decide) (by decide)

theorem boundg704 : Universal (edge g704) 9 :=
  combine_pieces g704 g705 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    8 2 (by exact @boundg705) (by exact @boundg24) (by decide) (by decide)

def g719p0 : Rule (edge g719) :=
  labelled_rule g719 g13 g720 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 12 (by exact @boundg13) (by exact @boundg720) (by decide) (by decide)

theorem boundg725 : Universal (edge g725) 11 :=
  combine_pieces g725 g726 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5]).get
    9 5 (by exact @boundg726) (by exact @boundg352) (by decide) (by decide)

def g749p0 : Rule (edge g749) :=
  labelled_rule g749 g13 g750 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 13 (by exact @boundg13) (by exact @boundg750) (by decide) (by decide)

theorem boundg761 : Universal (edge g761) 14 :=
  by_window ([g761p0, g761p5, g761p3] : List (Rule (edge g761))).get 14 0 7 (by decide) (by decide)

theorem boundg769 : Universal (edge g769) 15 :=
  combine_pieces g769 g447 g340 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 7 (by exact @boundg447) (by exact @boundg340) (by decide) (by decide)

theorem boundg772 : Universal (edge g772) 12 :=
  combine_pieces g772 g773 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg773) (by exact @boundg24) (by decide) (by decide)

theorem boundg777 : Universal (edge g777) 14 :=
  combine_pieces g777 g778 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 7 (by exact @boundg778) (by exact @boundg407) (by decide) (by decide)

def g782p0 : Rule (edge g782) :=
  labelled_rule g782 g13 g783 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 15 (by exact @boundg13) (by exact @boundg783) (by decide) (by decide)

def g791p2 : Rule (edge g791) :=
  labelled_rule g791 g24 g793 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg24) (by exact @boundg793) (by decide) (by decide)

def g797p2 : Rule (edge g797) :=
  labelled_rule g797 g3 g793 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg793) (by decide) (by decide)

def g801p0 : Rule (edge g801) :=
  labelled_rule g801 g13 g803 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 12 (by exact @boundg13) (by exact @boundg803) (by decide) (by decide)

theorem boundg817 : Universal (edge g817) 15 :=
  combine_pieces g817 g447 g407 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 7 (by exact @boundg447) (by exact @boundg407) (by decide) (by decide)

theorem boundg822 : Universal (edge g822) 8 :=
  LeafCertificates.relabel g822 g587 ([2, 3, 4, 5, 6, 7, 1, 0]).get false (by decide) (by decide) (by exact @boundg587) (by decide)

theorem boundg827 : Universal (edge g827) 14 :=
  combine_pieces g827 g828 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9]).get
    14 3 (by exact @boundg828) (by exact @boundg26) (by decide) (by decide)

def g836p0 : Rule (edge g836) :=
  labelled_rule g836 g24 g838 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 14 (by exact @boundg24) (by exact @boundg838) (by decide) (by decide)

def g840p0 : Rule (edge g840) :=
  labelled_rule g840 g24 g843 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg24) (by exact @boundg843) (by decide) (by decide)

def g855p3 : Rule (edge g855) :=
  labelled_rule g855 g857 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg857) (by exact @boundg3) (by decide) (by decide)

theorem boundg861 : Universal (edge g861) 12 :=
  by_window ([g861p0, g861p4] : List (Rule (edge g861))).get 12 0 6 (by decide) (by decide)

theorem boundg863 : Universal (edge g863) 15 :=
  ScoreSeed.by_scores ([g863p0, g863p1, g863p3] : List (Rule (edge g863))).get 15 4 7 (by decide) middle135

theorem boundg868 : Universal (edge g868) 26 :=
  ScoreSeed.by_scores ([g868p9, g868p8] : List (Rule (edge g868))).get 26 10 14 (by decide) middle137

theorem boundg875 : Universal (edge g875) 12 :=
  by_window ([g875p2, g875p1] : List (Rule (edge g875))).get 12 4 1 (by decide) (by decide)

def g885p3 : Rule (edge g885) :=
  labelled_rule g885 g3 g888 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg888) (by decide) (by decide)

def g891p3 : Rule (edge g891) :=
  labelled_rule g891 g3 g894 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg894) (by decide) (by decide)

theorem boundg906 : Universal (edge g906) 14 :=
  combine_pieces g906 g828 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9]).get
    14 2 (by exact @boundg828) (by exact @boundg24) (by decide) (by decide)

def g925p0 : Rule (edge g925) :=
  labelled_rule g925 g24 g926 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg24) (by exact @boundg926) (by decide) (by decide)

def g927p0 : Rule (edge g927) :=
  labelled_rule g927 g24 g928 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg24) (by exact @boundg928) (by decide) (by decide)

def g929p0 : Rule (edge g929) :=
  labelled_rule g929 g24 g930 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg24) (by exact @boundg930) (by decide) (by decide)

theorem boundg937 : Universal (edge g937) 7 :=
  LeafCertificates.relabel g937 g926 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg926) (by decide)

def g941p3 : Rule (edge g941) :=
  labelled_rule g941 g13 g943 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @boundg13) (by exact @boundg943) (by decide) (by decide)

def g944p3 : Rule (edge g944) :=
  labelled_rule g944 g3 g943 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg3) (by exact @boundg943) (by decide) (by decide)

theorem boundg958 : Universal (edge g958) 17 :=
  ScoreSeed.by_scores ([g958p6, g958p1, g958p3] : List (Rule (edge g958))).get 17 5 8 (by decide) middle156

def g964p0 : Rule (edge g964) :=
  labelled_rule g964 g24 g967 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 15 (by exact @boundg24) (by exact @boundg967) (by decide) (by decide)

def g970p3 : Rule (edge g970) :=
  labelled_rule g970 g26 g943 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @boundg26) (by exact @boundg943) (by decide) (by decide)

theorem boundg974 : Universal (edge g974) 14 :=
  combine_pieces g974 g839 g975 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 7 (by exact @boundg839) (by exact @boundg975) (by decide) (by decide)

theorem boundg978 : Universal (edge g978) 13 :=
  combine_pieces g978 g414 g975 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg414) (by exact @boundg975) (by decide) (by decide)

theorem boundg982 : Universal (edge g982) 11 :=
  combine_pieces g982 g975 g599 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg975) (by exact @boundg599) (by decide) (by decide)

def g986p0 : Rule (edge g986) :=
  labelled_rule g986 g24 g987 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg24) (by exact @boundg987) (by decide) (by decide)

def g988p0 : Rule (edge g988) :=
  labelled_rule g988 g24 g989 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg24) (by exact @boundg989) (by decide) (by decide)

theorem boundg991 : Universal (edge g991) 6 :=
  LeafCertificates.relabel g991 g928 ([1, 0, 5, 3, 2, 4]).get true (by decide) (by decide) (by exact @boundg928) (by decide)

def g992p5 : Rule (edge g992) :=
  labelled_rule g992 g3 g994 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg994) (by decide) (by decide)

theorem boundg998 : Universal (edge g998) 10 :=
  combine_pieces g998 g975 g708 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 5 (by exact @boundg975) (by exact @boundg708) (by decide) (by decide)

theorem boundg1000 : Universal (edge g1000) 8 :=
  LeafCertificates.relabel g1000 g987 ([2, 0, 1, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg987) (by decide)

theorem boundg1002 : Universal (edge g1002) 7 :=
  LeafCertificates.relabel g1002 g989 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg989) (by decide)

theorem boundg1006 : Universal (edge g1006) 12 :=
  combine_pieces g1006 g975 g975 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @boundg975) (by exact @boundg975) (by decide) (by decide)

theorem boundg1025 : Universal (edge g1025) 13 :=
  combine_pieces g1025 g1026 g1027 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5]).get
    9 7 (by exact @boundg1026) (by exact @boundg1027) (by decide) (by decide)

theorem boundg1033 : Universal (edge g1033) 11 :=
  combine_pieces g1033 g1026 g1034 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4]).get
    9 5 (by exact @boundg1026) (by exact @boundg1034) (by decide) (by decide)

theorem boundg1039 : Universal (edge g1039) 10 :=
  combine_pieces g1039 g1026 g1040 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3]).get
    9 4 (by exact @boundg1026) (by exact @boundg1040) (by decide) (by decide)

theorem boundg1057 : Universal (edge g1057) 7 :=
  LeafCertificates.relabel g1057 g975 ([1, 2, 3, 0, 4]).get false (by decide) (by decide) (by exact @boundg975) (by decide)

theorem boundg1060 : Universal (edge g1060) 9 :=
  combine_pieces g1060 g1026 g24 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1]).get
    9 2 (by exact @boundg1026) (by exact @boundg24) (by decide) (by decide)

def g1065p0 : Rule (edge g1065) :=
  labelled_rule g1065 g1067 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    14 1 (by exact @boundg1067) (by exact @boundg13) (by decide) (by decide)

theorem boundg1076 : Universal (edge g1076) 9 :=
  combine_pieces g1076 g352 g1077 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    5 5 (by exact @boundg352) (by exact @boundg1077) (by decide) (by decide)

def g1072p5 : Rule (edge g1072) :=
  labelled_rule g1072 g1078 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg1078) (by exact @boundg3) (by decide) (by decide)

def g1083p0 : Rule (edge g1083) :=
  labelled_rule g1083 g1084 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg1084) (by exact @boundg13) (by decide) (by decide)

theorem boundg1088 : Universal (edge g1088) 7 :=
  combine_pieces g1088 g1089 g1075 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    5 3 (by exact @boundg1089) (by exact @boundg1075) (by decide) (by decide)

theorem boundg1090 : Universal (edge g1090) 8 :=
  combine_pieces g1090 g1077 g477 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg1077) (by exact @boundg477) (by decide) (by decide)

def g1091p4 : Rule (edge g1091) :=
  labelled_rule g1091 g1093 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg1093) (by exact @boundg3) (by decide) (by decide)

def g1100p2 : Rule (edge g1100) :=
  labelled_rule g1100 g1102 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg1102) (by exact @boundg3) (by decide) (by decide)

theorem boundg1107 : Universal (edge g1107) 5 :=
  LeafCertificates.relabel g1107 g930 ([0, 3, 2, 4, 1]).get true (by decide) (by decide) (by exact @boundg930) (by decide)

theorem boundg1108 : Universal (edge g1108) 8 :=
  by_window ([g1108p1, g1108p3] : List (Rule (edge g1108))).get 8 0 4 (by decide) (by decide)

def g1113p0 : Rule (edge g1113) :=
  labelled_rule g1113 g1115 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg1115) (by exact @boundg13) (by decide) (by decide)

def g1113p1 : Rule (edge g1113) :=
  labelled_rule g1113 g13 g1118 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @boundg13) (by exact @boundg1118) (by decide) (by decide)

def g1122p0 : Rule (edge g1122) :=
  labelled_rule g1122 g1124 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    13 1 (by exact @boundg1124) (by exact @boundg13) (by decide) (by decide)

def g1122p1 : Rule (edge g1122) :=
  labelled_rule g1122 g13 g1126 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 13 (by exact @boundg13) (by exact @boundg1126) (by decide) (by decide)

def g1128p0 : Rule (edge g1128) :=
  labelled_rule g1128 g1130 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10]).get
    11 1 (by exact @boundg1130) (by exact @boundg13) (by decide) (by decide)

def g1128p1 : Rule (edge g1128) :=
  labelled_rule g1128 g13 g1131 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg13) (by exact @boundg1131) (by decide) (by decide)

theorem boundg1135 : Universal (edge g1135) 10 :=
  combine_pieces g1135 g1125 g1040 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3]).get
    9 4 (by exact @boundg1125) (by exact @boundg1040) (by decide) (by decide)

theorem boundg1149 : Universal (edge g1149) 26 :=
  ScoreSeed.by_scores ([g1149p0, g1149p8, g1149p2] : List (Rule (edge g1149))).get 26 11 15 (by decide) (PortOrder.turn_middle (D:=edge g1149) (E:=edge g1150) (by decide) middle187 (by decide))

theorem boundg1163 : Universal (edge g1163) 10 :=
  combine_pieces g1163 g87 g1077 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    8 5 (by exact @boundg87) (by exact @boundg1077) (by decide) (by decide)

theorem boundg1176 : Universal (edge g1176) 5 :=
  LeafCertificates.relabel g1176 g1089 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg1089) (by decide)

theorem boundg1184 : Universal (edge g1184) 11 :=
  combine_pieces g1184 g1185 g1034 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4]).get
    10 5 (by exact @boundg1185) (by exact @boundg1034) (by decide) (by decide)

def g1198p2 : Rule (edge g1198) :=
  labelled_rule g1198 g1200 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg1200) (by exact @boundg3) (by decide) (by decide)

def g1205p2 : Rule (edge g1205) :=
  labelled_rule g1205 g1207 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1207) (by exact @boundg3) (by decide) (by decide)

def g1210p2 : Rule (edge g1210) :=
  labelled_rule g1210 g1212 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg1212) (by exact @boundg3) (by decide) (by decide)

theorem boundg1218 : Universal (edge g1218) 16 :=
  combine_pieces g1218 g1219 g87 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @boundg1219) (by exact @boundg87) (by decide) (by decide)

theorem boundg1224 : Universal (edge g1224) 14 :=
  combine_pieces g1224 g1219 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @boundg1219) (by exact @boundg593) (by decide) (by decide)

def g1227p9 : Rule (edge g1227) :=
  labelled_rule g1227 g1229 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1229) (by exact @boundg3) (by decide) (by decide)

def g1238p7 : Rule (edge g1238) :=
  labelled_rule g1238 g1240 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg1240) (by exact @boundg3) (by decide) (by decide)

theorem boundg1244 : Universal (edge g1244) 10 :=
  combine_pieces g1244 g1185 g246 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg1185) (by exact @boundg246) (by decide) (by decide)

theorem boundg1246 : Universal (edge g1246) 16 :=
  ScoreSeed.by_scores ([g1246p3, g1246p4] : List (Rule (edge g1246))).get 16 7 8 (by decide) middle205

theorem boundg1252 : Universal (edge g1252) 18 :=
  ScoreSeed.by_scores ([g1252p0, g1252p2] : List (Rule (edge g1252))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g1252) (E:=edge g1253) (by decide) middle206 (by decide))

theorem boundg1257 : Universal (edge g1257) 22 :=
  combine_pieces g1257 g1258 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg1258) (by exact @boundg26) (by decide) (by decide)

theorem boundg1260 : Universal (edge g1260) 28 :=
  ScoreSeed.by_scores ([g1260p0, g1260p1] : List (Rule (edge g1260))).get 28 12 16 (by decide) (PortOrder.turn_middle (D:=edge g1260) (E:=edge g1261) (by decide) middle207 (by decide))

theorem boundg1266 : Universal (edge g1266) 28 :=
  ScoreSeed.by_scores ([g1266p0, g1266p1] : List (Rule (edge g1266))).get 28 12 16 (by decide) middle208

theorem boundg1273 : Universal (edge g1273) 24 :=
  ScoreSeed.by_scores ([g1273p0, g1273p1] : List (Rule (edge g1273))).get 24 11 15 (by decide) (PortOrder.turn_middle (D:=edge g1273) (E:=edge g1274) (by decide) middle209 (by decide))

noncomputable def site117865175v10 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,10,false,12,LeafCertificates.tail PortBatch.entry117865175.tree 10 false g1277 28 12
    (by exact @PortBatch.case117865175) (by exact @boundg1277) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site117865175v11 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,11,false,12,LeafCertificates.tail PortBatch.entry117865175.tree 11 false g1277 28 12
    (by exact @PortBatch.case117865175) (by exact @boundg1277) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1281 : Universal (edge g1281) 28 :=
  LeafCertificates.relabel g1281 g1277 ([0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg1277) (by decide)

theorem boundg1287 : Universal (edge g1287) 9 :=
  LeafCertificates.relabel g1287 g726 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg726) (by decide)

theorem boundg1292 : Universal (edge g1292) 11 :=
  PortOrder.by_crossing ([g1292p4] : List (Rule (edge g1292))).get ([a21] : List (PortOrder.Rule (edge g1292))).get 11 5 (by decide) (by decide) (by decide)

theorem boundg1296 : Universal (edge g1296) 12 :=
  combine_pieces g1296 g1297 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg1297) (by exact @boundg1288) (by decide) (by decide)

noncomputable def site124415525v4 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,4,true,12,LeafCertificates.tail PortBatch.entry124415525.tree 4 true g1299 28 12
    (by exact @PortBatch.case124415525) (by exact @boundg1299) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415525v5 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,5,true,12,LeafCertificates.tail PortBatch.entry124415525.tree 5 true g1299 28 12
    (by exact @PortBatch.case124415525) (by exact @boundg1299) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1302 : Universal (edge g1302) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1302))).get ([a22] : List (PortOrder.Rule (edge g1302))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg1305 : Universal (edge g1305) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1305))).get ([a23] : List (PortOrder.Rule (edge g1305))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg1307 : Universal (edge g1307) 28 :=
  by_window ([g1307p0] : List (Rule (edge g1307))).get 28 14 0 (by decide) (by decide)

def g1314p0 : Rule (edge g1314) :=
  labelled_rule g1314 g1315 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg1315) (by exact @boundg3) (by decide) (by decide)

theorem boundg1318 : Universal (edge g1318) 12 :=
  LeafCertificates.relabel g1318 g1297 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @boundg1297) (by decide)

def g1319p0 : Rule (edge g1319) :=
  labelled_rule g1319 g1320 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1320) (by exact @boundg3) (by decide) (by decide)

theorem boundg1325 : Universal (edge g1325) 16 :=
  by_window ([g1325p2, g1325p1] : List (Rule (edge g1325))).get 16 0 8 (by decide) (by decide)

theorem boundg1331 : Universal (edge g1331) 10 :=
  combine_pieces g1331 g1332 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg1332) (by exact @boundg1288) (by decide) (by decide)

theorem boundg1337 : Universal (edge g1337) 10 :=
  by_window ([g1337p4, g1337p3] : List (Rule (edge g1337))).get 10 0 4 (by decide) (by decide)

theorem boundg1340 : Universal (edge g1340) 12 :=
  combine_pieces g1340 g1341 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @boundg1341) (by exact @boundg1288) (by decide) (by decide)

theorem boundg1345 : Universal (edge g1345) 9 :=
  combine_pieces g1345 g1346 g193 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg1346) (by exact @boundg193) (by decide) (by decide)

theorem boundg1349 : Universal (edge g1349) 9 :=
  combine_pieces g1349 g1344 g1350 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg1344) (by exact @boundg1350) (by decide) (by decide)

theorem boundg1353 : Universal (edge g1353) 11 :=
  combine_pieces g1353 g1341 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg1341) (by exact @boundg24) (by decide) (by decide)

theorem boundg1355 : Universal (edge g1355) 24 :=
  by_window ([g1355p0] : List (Rule (edge g1355))).get 24 12 0 (by decide) (by decide)

theorem boundg1363 : Universal (edge g1363) 11 :=
  combine_pieces g1363 g1346 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 6 (by exact @boundg1346) (by exact @boundg101) (by decide) (by decide)

theorem boundg1366 : Universal (edge g1366) 10 :=
  combine_pieces g1366 g1332 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    8 4 (by exact @boundg1332) (by exact @boundg92) (by decide) (by decide)

def g1370p6 : Rule (edge g1370) :=
  labelled_rule g1370 g3 g1372 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1372) (by decide) (by decide)

theorem boundg1375 : Universal (edge g1375) 9 :=
  by_window ([g1375p3, g1375p6, g1375p2] : List (Rule (edge g1375))).get 9 0 4 (by decide) (by decide)

theorem boundg1382 : Universal (edge g1382) 11 :=
  combine_pieces g1382 g1344 g1383 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg1344) (by exact @boundg1383) (by decide) (by decide)

theorem boundg1386 : Universal (edge g1386) 4 :=
  LeafCertificates.relabel g1386 g1350 ([2, 3, 1, 0]).get true (by decide) (by decide) (by exact @boundg1350) (by decide)

theorem boundg1390 : Universal (edge g1390) 12 :=
  combine_pieces g1390 g1344 g1391 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg1344) (by exact @boundg1391) (by decide) (by decide)

theorem boundg1397 : Universal (edge g1397) 9 :=
  combine_pieces g1397 g1398 g193 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg1398) (by exact @boundg193) (by decide) (by decide)

theorem boundg1406 : Universal (edge g1406) 9 :=
  combine_pieces g1406 g1344 g1407 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg1344) (by exact @boundg1407) (by decide) (by decide)

def g1409p5 : Rule (edge g1409) :=
  labelled_rule g1409 g3 g1410 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1410) (by decide) (by decide)

theorem boundg1421 : Universal (edge g1421) 7 :=
  LeafCertificates.relabel g1421 g1391 ([2, 3, 4, 5, 6, 0, 1]).get false (by decide) (by decide) (by exact @boundg1391) (by decide)

theorem boundg1430 : Universal (edge g1430) 8 :=
  LeafCertificates.relabel g1430 g1344 ([2, 1, 0, 4, 3]).get true (by decide) (by decide) (by exact @boundg1344) (by decide)

theorem boundg1434 : Universal (edge g1434) 10 :=
  combine_pieces g1434 g101 g1398 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg101) (by exact @boundg1398) (by decide) (by decide)

theorem boundg1436 : Universal (edge g1436) 16 :=
  by_window ([g1436p6, g1436p1] : List (Rule (edge g1436))).get 16 0 8 (by decide) (by decide)

noncomputable def a24 : PortOrder.Rule (edge g1441) :=
  PortOrder.labelled g1441 (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g3 g14 g1442 g3) (PortOrder.four_bounds g3 g14 g1442 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1442) (by exact @boundg3))
    a24roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1441.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1442 g3) p)) (a24roles e.1) (a24roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1443 : Universal (edge g1443) 28 :=
  by_window ([g1443p0] : List (Rule (edge g1443))).get 28 14 0 (by decide) (by decide)

def g1457p3 : Rule (edge g1457) :=
  labelled_rule g1457 g3 g1458 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg1458) (by decide) (by decide)

noncomputable def site125393888v9 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,9,true,12,LeafCertificates.tail PortBatch.entry125393888.tree 9 true g1459 28 12
    (by exact @PortBatch.case125393888) (by exact @boundg1459) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1460p0 : Rule (edge g1460) :=
  labelled_rule g1460 g1461 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1461) (by exact @boundg3) (by decide) (by decide)

theorem boundg1465 : Universal (edge g1465) 28 :=
  LeafCertificates.relabel g1465 g1459 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1459) (by decide)

noncomputable def site125393889v0 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,0,true,0,LeafCertificates.tail PortBatch.entry125393889.tree 0 true g1467 17 0
    (by exact @PortBatch.case125393889) (by exact @boundg1467) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
