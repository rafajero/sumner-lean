import Sumner_LeafCertificates
import Sumner_PureSites01
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g410p2 : Rule (edge g410) :=
  labelled_rule g410 g3 g411 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg411) (by decide) (by decide)

def g419p2 : Rule (edge g419) :=
  labelled_rule g419 g3 g420 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg3) (by exact @boundg420) (by decide) (by decide)

def g422p2 : Rule (edge g422) :=
  labelled_rule g422 g3 g425 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg425) (by decide) (by decide)

def g426p2 : Rule (edge g426) :=
  labelled_rule g426 g3 g429 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg429) (by decide) (by decide)

theorem boundg430 : Universal (edge g430) 16 :=
  by_window ([g430p0, g430p2, g430p5] : List (Rule (edge g430))).get 16 0 8 (by decide) (by decide)

theorem boundg450 : Universal (edge g450) 20 :=
  ScoreSeed.by_scores ([g450p2, g450p1, g450p3, g450p7] : List (Rule (edge g450))).get 20 8 10 (by decide) middle54

theorem boundg458 : Universal (edge g458) 23 :=
  ScoreSeed.by_scores ([g458p2, g458p1, g458p6, g458p7] : List (Rule (edge g458))).get 23 8 12 (by decide) middle55

theorem boundg486 : Universal (edge g486) 12 :=
  by_window ([g486p0, g486p3, g486p5] : List (Rule (edge g486))).get 12 0 6 (by decide) (by decide)

def g506p4 : Rule (edge g506) :=
  labelled_rule g506 g3 g512 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg512) (by decide) (by decide)

theorem boundg519 : Universal (edge g519) 10 :=
  combine_pieces g519 g520 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    10 2 (by exact @boundg520) (by exact @boundg24) (by decide) (by decide)

def g521p3 : Rule (edge g521) :=
  labelled_rule g521 g512 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg512) (by exact @boundg3) (by decide) (by decide)

theorem boundg541 : Universal (edge g541) 10 :=
  combine_pieces g541 g542 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    10 2 (by exact @boundg542) (by exact @boundg24) (by decide) (by decide)

theorem boundg551 : Universal (edge g551) 15 :=
  ScoreSeed.by_scores ([g551p0, g551p4, g551p5, g551p1] : List (Rule (edge g551))).get 15 6 7 (by decide) middle74

def g560p3 : Rule (edge g560) :=
  labelled_rule g560 g542 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg542) (by exact @boundg3) (by decide) (by decide)

theorem boundg565 : Universal (edge g565) 23 :=
  ScoreSeed.by_scores ([g565p2, g565p1, g565p6, g565p7] : List (Rule (edge g565))).get 23 8 12 (by decide) middle76

def g573p2 : Rule (edge g573) :=
  labelled_rule g573 g13 g420 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg13) (by exact @boundg420) (by decide) (by decide)

theorem boundg586 : Universal (edge g586) 14 :=
  by_window ([g586p0, g586p2, g586p4] : List (Rule (edge g586))).get 14 0 7 (by decide) (by decide)

def g611p2 : Rule (edge g611) :=
  labelled_rule g611 g3 g613 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg613) (by decide) (by decide)

def g629p1 : Rule (edge g629) :=
  labelled_rule g629 g631 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg631) (by exact @boundg13) (by decide) (by decide)

def g635p1 : Rule (edge g635) :=
  labelled_rule g635 g636 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg636) (by exact @boundg13) (by decide) (by decide)

def g638p1 : Rule (edge g638) :=
  labelled_rule g638 g641 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg641) (by exact @boundg13) (by decide) (by decide)

def g638p3 : Rule (edge g638) :=
  labelled_rule g638 g642 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg642) (by exact @boundg3) (by decide) (by decide)

def g648p1 : Rule (edge g648) :=
  labelled_rule g648 g650 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg650) (by exact @boundg13) (by decide) (by decide)

theorem boundg653 : Universal (edge g653) 10 :=
  combine_pieces g653 g520 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    10 1 (by exact @boundg520) (by exact @boundg13) (by decide) (by decide)

def g654p1 : Rule (edge g654) :=
  labelled_rule g654 g655 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg655) (by exact @boundg13) (by decide) (by decide)

def g658p1 : Rule (edge g658) :=
  labelled_rule g658 g660 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg660) (by exact @boundg13) (by decide) (by decide)

theorem boundg671 : Universal (edge g671) 10 :=
  combine_pieces g671 g542 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    10 1 (by exact @boundg542) (by exact @boundg13) (by decide) (by decide)

def g689p8 : Rule (edge g689) :=
  labelled_rule g689 g24 g693 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inr (.inl 10)]).get
    2 12 (by exact @boundg24) (by exact @boundg693) (by decide) (by decide)

def g696p7 : Rule (edge g696) :=
  labelled_rule g696 g24 g697 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9)]).get
    2 10 (by exact @boundg24) (by exact @boundg697) (by decide) (by decide)

theorem boundg702 : Universal (edge g702) 17 :=
  ScoreSeed.by_scores ([g702p5, g702p6, g702p0, g702p1] : List (Rule (edge g702))).get 17 7 8 (by decide) middle105

def g732p2 : Rule (edge g732) :=
  labelled_rule g732 g24 g425 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 14 (by exact @boundg24) (by exact @boundg425) (by decide) (by decide)

def g747p1 : Rule (edge g747) :=
  labelled_rule g747 g748 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg748) (by exact @boundg13) (by decide) (by decide)

def g749p1 : Rule (edge g749) :=
  labelled_rule g749 g751 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg751) (by exact @boundg13) (by decide) (by decide)

def g752p1 : Rule (edge g752) :=
  labelled_rule g752 g754 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg754) (by exact @boundg13) (by decide) (by decide)

theorem boundg756 : Universal (edge g756) 10 :=
  LeafCertificates.relabel g756 g613 ([0, 2, 3, 4, 5, 6, 1, 7]).get false (by decide) (by decide) (by exact @boundg613) (by decide)

def g752p3 : Rule (edge g752) :=
  labelled_rule g752 g3 g642 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg3) (by exact @boundg642) (by decide) (by decide)

def g757p1 : Rule (edge g757) :=
  labelled_rule g757 g754 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg754) (by exact @boundg3) (by decide) (by decide)

theorem boundg771 : Universal (edge g771) 21 :=
  ScoreSeed.by_scores ([g771p2, g771p1, g771p0, g771p7] : List (Rule (edge g771))).get 21 7 11 (by decide) middle120

def g794p4 : Rule (edge g794) :=
  labelled_rule g794 g3 g797 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg797) (by decide) (by decide)

theorem boundg808 : Universal (edge g808) 9 :=
  combine_pieces g808 g797 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6]).get
    9 1 (by exact @boundg797) (by exact @boundg13) (by decide) (by decide)

def g782p7 : Rule (edge g782) :=
  labelled_rule g782 g811 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg811) (by exact @boundg13) (by decide) (by decide)

theorem boundg821 : Universal (edge g821) 11 :=
  by_window ([g821p0, g821p2] : List (Rule (edge g821))).get 11 0 5 (by decide) (by decide)

theorem boundg825 : Universal (edge g825) 24 :=
  ScoreSeed.by_scores ([g825p8, g825p7, g825p3] : List (Rule (edge g825))).get 24 8 13 (by decide) (PortOrder.turn_middle (D:=edge g825) (E:=edge g826) (by decide) middle128 (by decide))

theorem boundg855 : Universal (edge g855) 13 :=
  ScoreSeed.by_scores ([g855p0, g855p3, g855p4, g855p7] : List (Rule (edge g855))).get 13 3 6 (by decide) middle134

theorem boundg866 : Universal (edge g866) 18 :=
  ScoreSeed.by_scores ([g866p0, g866p1, g866p3] : List (Rule (edge g866))).get 18 6 9 (by decide) middle136

def g871p8 : Rule (edge g871) :=
  labelled_rule g871 g874 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg874) (by exact @boundg3) (by decide) (by decide)

theorem boundg879 : Universal (edge g879) 12 :=
  combine_pieces g879 g880 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8]).get
    11 3 (by exact @boundg880) (by exact @boundg26) (by decide) (by decide)

def g885p4 : Rule (edge g885) :=
  labelled_rule g885 g891 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg891) (by exact @boundg3) (by decide) (by decide)

def g898p3 : Rule (edge g898) :=
  labelled_rule g898 g3 g891 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg891) (by decide) (by decide)

theorem boundg904 : Universal (edge g904) 24 :=
  ScoreSeed.by_scores ([g904p7, g904p8, g904p3] : List (Rule (edge g904))).get 24 8 13 (by decide) middle147

def g927p6 : Rule (edge g927) :=
  labelled_rule g927 g3 g929 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg929) (by decide) (by decide)

def g941p5 : Rule (edge g941) :=
  labelled_rule g941 g3 g944 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg944) (by decide) (by decide)

def g946p8 : Rule (edge g946) :=
  labelled_rule g946 g949 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg949) (by exact @boundg3) (by decide) (by decide)

theorem boundg952 : Universal (edge g952) 11 :=
  combine_pieces g952 g880 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    11 2 (by exact @boundg880) (by exact @boundg24) (by decide) (by decide)

theorem boundg961 : Universal (edge g961) 19 :=
  ScoreSeed.by_scores ([g961p7, g961p1, g961p3] : List (Rule (edge g961))).get 19 5 9 (by decide) middle157

def g990p5 : Rule (edge g990) :=
  labelled_rule g990 g3 g992 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg992) (by decide) (by decide)

theorem boundg1001 : Universal (edge g1001) 14 :=
  by_window ([g1001p0, g1001p2] : List (Rule (edge g1001))).get 14 0 7 (by decide) (by decide)

def g1007p8 : Rule (edge g1007) :=
  labelled_rule g1007 g1008 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1008) (by exact @boundg3) (by decide) (by decide)

theorem boundg1011 : Universal (edge g1011) 11 :=
  combine_pieces g1011 g880 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8]).get
    11 1 (by exact @boundg880) (by exact @boundg13) (by decide) (by decide)

def g1010p1 : Rule (edge g1010) :=
  labelled_rule g1010 g1012 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg1012) (by exact @boundg13) (by decide) (by decide)

def g1014p1 : Rule (edge g1014) :=
  labelled_rule g1014 g1012 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg1012) (by exact @boundg3) (by decide) (by decide)

theorem boundg1037 : Universal (edge g1037) 17 :=
  ScoreSeed.by_scores ([g1037p0, g1037p4, g1037p2, g1037p5] : List (Rule (edge g1037))).get 17 8 11 (by decide) (PortOrder.turn_middle (D:=edge g1037) (E:=edge g1038) (by decide) middle170 (by decide))

def g1046p1 : Rule (edge g1046) :=
  labelled_rule g1046 g13 g1049 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg13) (by exact @boundg1049) (by decide) (by decide)

def g1055p3 : Rule (edge g1055) :=
  labelled_rule g1055 g1056 g24 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 2 (by exact @boundg1056) (by exact @boundg24) (by decide) (by decide)

theorem boundg1058 : Universal (edge g1058) 12 :=
  by_window ([g1058p3, g1058p0] : List (Rule (edge g1058))).get 12 6 0 (by decide) (by decide)

theorem boundg1073 : Universal (edge g1073) 8 :=
  combine_pieces g1073 g1074 g1075 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    7 3 (by exact @boundg1074) (by exact @boundg1075) (by decide) (by decide)

def g1087p5 : Rule (edge g1087) :=
  labelled_rule g1087 g1091 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg1091) (by exact @boundg3) (by decide) (by decide)

theorem boundg1106 : Universal (edge g1106) 10 :=
  by_window ([g1106p1, g1106p3] : List (Rule (edge g1106))).get 10 0 5 (by decide) (by decide)

theorem boundg1133 : Universal (edge g1133) 18 :=
  ScoreSeed.by_scores ([g1133p0, g1133p4, g1133p2] : List (Rule (edge g1133))).get 18 8 11 (by decide) (PortOrder.turn_middle (D:=edge g1133) (E:=edge g1134) (by decide) middle183 (by decide))

def g1140p3 : Rule (edge g1140) :=
  labelled_rule g1140 g1142 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg1142) (by exact @boundg13) (by decide) (by decide)

def g1140p2 : Rule (edge g1140) :=
  labelled_rule g1140 g3 g1143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg1143) (by decide) (by decide)

def g1144p3 : Rule (edge g1144) :=
  labelled_rule g1144 g1142 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg1142) (by exact @boundg3) (by decide) (by decide)

theorem boundg1162 : Universal (edge g1162) 18 :=
  ScoreSeed.by_scores ([g1162p3, g1162p4] : List (Rule (edge g1162))).get 18 8 9 (by decide) middle189

def g1172p1 : Rule (edge g1172) :=
  labelled_rule g1172 g13 g1175 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg13) (by exact @boundg1175) (by decide) (by decide)

def g1191p3 : Rule (edge g1191) :=
  labelled_rule g1191 g1193 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1193) (by exact @boundg3) (by decide) (by decide)

def g1191p2 : Rule (edge g1191) :=
  labelled_rule g1191 g3 g1194 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg1194) (by decide) (by decide)

theorem boundg1201 : Universal (edge g1201) 10 :=
  LeafCertificates.relabel g1201 g1194 ([0, 2, 3, 4, 5, 6, 1, 7, 8]).get false (by decide) (by decide) (by exact @boundg1194) (by decide)

def g1243p2 : Rule (edge g1243) :=
  labelled_rule g1243 g1245 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg1245) (by exact @boundg3) (by decide) (by decide)

noncomputable def site117865175v2 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,2,true,0,LeafCertificates.tail PortBatch.entry117865175.tree 2 true g1251 18 0
    (by exact @PortBatch.case117865175) (by exact @boundg1251) (by decide) {2,1,3,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site117865175v9 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,9,true,6,LeafCertificates.tail PortBatch.entry117865175.tree 9 true g1272 24 6
    (by exact @PortBatch.case117865175) (by exact @boundg1272) (by decide) {9,8,10,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1280 : Universal (edge g1280) 24 :=
  LeafCertificates.relabel g1280 g1272 ([0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg1272) (by decide)

def g1285p6 : Rule (edge g1285) :=
  labelled_rule g1285 g3 g1286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1286) (by decide) (by decide)

def g1290p7 : Rule (edge g1290) :=
  labelled_rule g1290 g3 g1291 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1291) (by decide) (by decide)

theorem boundg1295 : Universal (edge g1295) 24 :=
  by_window ([g1295p8] : List (Rule (edge g1295))).get 24 0 12 (by decide) (by decide)

noncomputable def site124415525v7 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,7,false,5,LeafCertificates.tail PortBatch.entry124415525.tree 7 false g1301 22 5
    (by exact @PortBatch.case124415525) (by exact @boundg1301) (by decide) {7,6,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415525v8 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,8,true,6,LeafCertificates.tail PortBatch.entry124415525.tree 8 true g1304 24 6
    (by exact @PortBatch.case124415525) (by exact @boundg1304) (by decide) {8,7,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1311p1 : Rule (edge g1311) :=
  labelled_rule g1311 g3 g1312 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg1312) (by decide) (by decide)

def g1314p1 : Rule (edge g1314) :=
  labelled_rule g1314 g3 g1317 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg1317) (by decide) (by decide)

noncomputable def site124415525v13 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,13,false,12,LeafCertificates.tail PortBatch.entry124415525.tree 13 false g1319 28 12
    (by exact @PortBatch.case124415525) (by exact @boundg1319) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415525v14 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,14,false,12,LeafCertificates.tail PortBatch.entry124415525.tree 14 false g1319 28 12
    (by exact @PortBatch.case124415525) (by exact @boundg1319) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1321p1 : Rule (edge g1321) :=
  labelled_rule g1321 g3 g1324 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1324) (by decide) (by decide)

theorem boundg1330 : Universal (edge g1330) 20 :=
  by_window ([g1330p6] : List (Rule (edge g1330))).get 20 0 10 (by decide) (by decide)

def g1335p7 : Rule (edge g1335) :=
  labelled_rule g1335 g3 g1336 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1336) (by decide) (by decide)

theorem boundg1339 : Universal (edge g1339) 24 :=
  by_window ([g1339p8] : List (Rule (edge g1339))).get 24 0 12 (by decide) (by decide)

def g1342p0 : Rule (edge g1342) :=
  labelled_rule g1342 g1343 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1343) (by exact @boundg3) (by decide) (by decide)

noncomputable def site124415537v8 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,8,false,6,LeafCertificates.tail PortBatch.entry124415537.tree 8 false g1304 24 6
    (by exact @PortBatch.case124415537) (by exact @boundg1304) (by decide) {8,7,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1347p0 : Rule (edge g1347) :=
  labelled_rule g1347 g1348 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1348) (by exact @boundg3) (by decide) (by decide)

theorem boundg1352 : Universal (edge g1352) 20 :=
  by_window ([g1352p3, g1352p6] : List (Rule (edge g1352))).get 20 0 10 (by decide) (by decide)

noncomputable def site124415537v12 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,12,true,6,LeafCertificates.tail PortBatch.entry124415537.tree 12 true g1354 24 6
    (by exact @PortBatch.case124415537) (by exact @boundg1354) (by decide) {12,11,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1359 : Universal (edge g1359) 14 :=
  combine_pieces g1359 g5 g1360 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg5) (by exact @boundg1360) (by decide) (by decide)

def g1361p0 : Rule (edge g1361) :=
  labelled_rule g1361 g1362 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1362) (by exact @boundg3) (by decide) (by decide)

theorem boundg1365 : Universal (edge g1365) 16 :=
  by_window ([g1365p6, g1365p1] : List (Rule (edge g1365))).get 16 0 8 (by decide) (by decide)

def g1370p7 : Rule (edge g1370) :=
  labelled_rule g1370 g1374 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg1374) (by exact @boundg3) (by decide) (by decide)

theorem boundg1385 : Universal (edge g1385) 9 :=
  by_window ([g1385p4, g1385p1] : List (Rule (edge g1385))).get 9 0 4 (by decide) (by decide)

theorem boundg1392 : Universal (edge g1392) 12 :=
  combine_pieces g1392 g1393 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg1393) (by exact @boundg1288) (by decide) (by decide)

def g1394p0 : Rule (edge g1394) :=
  labelled_rule g1394 g1396 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1396) (by exact @boundg3) (by decide) (by decide)

theorem boundg1401 : Universal (edge g1401) 9 :=
  combine_pieces g1401 g1393 g13 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 1 (by exact @boundg1393) (by exact @boundg13) (by decide) (by decide)

def g1403p0 : Rule (edge g1403) :=
  labelled_rule g1403 g1405 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1405) (by exact @boundg3) (by decide) (by decide)

theorem boundg1409 : Universal (edge g1409) 17 :=
  ScoreSeed.by_scores ([g1409p0, g1409p5] : List (Rule (edge g1409))).get 17 8 8 (by decide) middle218

theorem boundg1415 : Universal (edge g1415) 10 :=
  LeafCertificates.relabel g1415 g1374 ([0, 6, 9, 7, 8, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg1374) (by decide)

def g1418p0 : Rule (edge g1418) :=
  labelled_rule g1418 g1420 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg1420) (by exact @boundg3) (by decide) (by decide)

def g1418p1 : Rule (edge g1418) :=
  labelled_rule g1418 g3 g1422 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg3) (by exact @boundg1422) (by decide) (by decide)

theorem boundg1425 : Universal (edge g1425) 14 :=
  combine_pieces g1425 g5 g1426 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg5) (by exact @boundg1426) (by decide) (by decide)

theorem boundg1428 : Universal (edge g1428) 16 :=
  by_window ([g1428p6, g1428p1] : List (Rule (edge g1428))).get 16 0 8 (by decide) (by decide)

def g1431p0 : Rule (edge g1431) :=
  labelled_rule g1431 g1433 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1433) (by exact @boundg3) (by decide) (by decide)

def g1431p1 : Rule (edge g1431) :=
  labelled_rule g1431 g3 g1435 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1435) (by decide) (by decide)

theorem boundg1440 : Universal (edge g1440) 24 :=
  combine_pieces g1440 g1441 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1441) (by exact @boundg24) (by decide) (by decide)

def g1446p6 : Rule (edge g1446) :=
  labelled_rule g1446 g3 g1447 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1447) (by decide) (by decide)

theorem boundg1450 : Universal (edge g1450) 11 :=
  combine_pieces g1450 g1451 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @boundg1451) (by exact @boundg14) (by decide) (by decide)

theorem boundg1456 : Universal (edge g1456) 8 :=
  combine_pieces g1456 g1457 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg1457) (by exact @boundg24) (by decide) (by decide)

noncomputable def site125393888v10 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,10,false,12,LeafCertificates.tail PortBatch.entry125393888.tree 10 false g1460 28 12
    (by exact @PortBatch.case125393888) (by exact @boundg1460) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1466 : Universal (edge g1466) 28 :=
  LeafCertificates.relabel g1466 g1460 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1460) (by decide)

def g1470p2 : Rule (edge g1470) :=
  labelled_rule g1470 g3 g1471 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1471) (by decide) (by decide)

theorem boundg1480 : Universal (edge g1480) 12 :=
  combine_pieces g1480 g1481 g14 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg1481) (by exact @boundg14) (by decide) (by decide)

def g1489p6 : Rule (edge g1489) :=
  labelled_rule g1489 g3 g1490 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1490) (by decide) (by decide)

theorem boundg1494 : Universal (edge g1494) 11 :=
  combine_pieces g1494 g1451 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @boundg1451) (by exact @boundg1103) (by decide) (by decide)

def g1493p0 : Rule (edge g1493) :=
  labelled_rule g1493 g1495 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg1495) (by exact @boundg3) (by decide) (by decide)

theorem boundg1499 : Universal (edge g1499) 14 :=
  combine_pieces g1499 g1326 g1500 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg1326) (by exact @boundg1500) (by decide) (by decide)

theorem boundg1509 : Universal (edge g1509) 9 :=
  combine_pieces g1509 g2 g1510 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg2) (by exact @boundg1510) (by decide) (by decide)

def g1518p2 : Rule (edge g1518) :=
  labelled_rule g1518 g3 g1520 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1520) (by decide) (by decide)

def g1518p0 : Rule (edge g1518) :=
  labelled_rule g1518 g1521 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg1521) (by exact @boundg3) (by decide) (by decide)

def g1523p0 : Rule (edge g1523) :=
  labelled_rule g1523 g1525 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg1525) (by exact @boundg3) (by decide) (by decide)

theorem boundg1526 : Universal (edge g1526) 12 :=
  combine_pieces g1526 g1481 g1103 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg1481) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1529 : Universal (edge g1529) 9 :=
  LeafCertificates.relabel g1529 g1360 ([7, 6, 5, 8, 3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg1360) (by decide)

theorem boundg1535 : Universal (edge g1535) 9 :=
  combine_pieces g1535 g1501 g1510 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg1501) (by exact @boundg1510) (by decide) (by decide)

noncomputable def site125393898v14 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,14,false,12,LeafCertificates.tail PortBatch.entry125393898.tree 14 false g1539 28 12
    (by exact @PortBatch.case125393898) (by exact @boundg1539) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1544 : Universal (edge g1544) 14 :=
  combine_pieces g1544 g2 g1545 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg2) (by exact @boundg1545) (by decide) (by decide)

theorem boundg1547 : Universal (edge g1547) 20 :=
  by_window ([g1547p6] : List (Rule (edge g1547))).get 20 0 10 (by decide) (by decide)

theorem boundg1551 : Universal (edge g1551) 11 :=
  combine_pieces g1551 g1552 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg1552) (by exact @boundg14) (by decide) (by decide)

theorem boundg1556 : Universal (edge g1556) 13 :=
  by_window ([g1556p0, g1556p1] : List (Rule (edge g1556))).get 13 6 0 (by decide) (by decide)

theorem boundg1558 : Universal (edge g1558) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1558))).get ([a28] : List (PortOrder.Rule (edge g1558))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg1560 : Universal (edge g1560) 14 :=
  LeafCertificates.relabel g1560 g1343 ([4, 5, 6, 7, 8, 0, 1, 2, 3, 11, 10, 9, 13, 12]).get false (by decide) (by decide) (by exact @boundg1343) (by decide)

theorem boundg1570 : Universal (edge g1570) 14 :=
  combine_pieces g1570 g2 g1571 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg2) (by exact @boundg1571) (by decide) (by decide)

theorem boundg1572 : Universal (edge g1572) 16 :=
  combine_pieces g1572 g1573 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg1573) (by exact @boundg14) (by decide) (by decide)

theorem boundg1576 : Universal (edge g1576) 16 :=
  by_window ([g1576p6, g1576p1] : List (Rule (edge g1576))).get 16 0 8 (by decide) (by decide)

theorem boundg1580 : Universal (edge g1580) 11 :=
  combine_pieces g1580 g1552 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg1552) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1585 : Universal (edge g1585) 14 :=
  combine_pieces g1585 g1346 g1500 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg1346) (by exact @boundg1500) (by decide) (by decide)

theorem boundg1586 : Universal (edge g1586) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1586))).get ([a29] : List (PortOrder.Rule (edge g1586))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg1596 : Universal (edge g1596) 9 :=
  LeafCertificates.relabel g1596 g1571 ([7, 6, 5, 4, 8, 3, 2, 1, 0]).get true (by decide) (by decide) (by exact @boundg1571) (by decide)

theorem boundg1602 : Universal (edge g1602) 14 :=
  combine_pieces g1602 g1501 g1571 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    7 9 (by exact @boundg1501) (by exact @boundg1571) (by decide) (by decide)

theorem boundg1603 : Universal (edge g1603) 16 :=
  combine_pieces g1603 g1573 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg1573) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1617 : Universal (edge g1617) 14 :=
  combine_pieces g1617 g2 g1618 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg2) (by exact @boundg1618) (by decide) (by decide)

def g1626p0 : Rule (edge g1626) :=
  labelled_rule g1626 g1628 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg1628) (by exact @boundg3) (by decide) (by decide)

def g1631p9 : Rule (edge g1631) :=
  labelled_rule g1631 g3 g1633 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg1633) (by decide) (by decide)

def g1631p0 : Rule (edge g1631) :=
  labelled_rule g1631 g1636 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg1636) (by exact @boundg3) (by decide) (by decide)

def g1638p0 : Rule (edge g1638) :=
  labelled_rule g1638 g1640 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1640) (by exact @boundg3) (by decide) (by decide)

def g1638p10 : Rule (edge g1638) :=
  labelled_rule g1638 g3 g1641 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1641) (by decide) (by decide)

theorem boundg1644 : Universal (edge g1644) 14 :=
  LeafCertificates.relabel g1644 g1396 ([4, 5, 6, 7, 8, 0, 1, 2, 3, 11, 10, 9, 13, 12]).get false (by decide) (by decide) (by exact @boundg1396) (by decide)

noncomputable def a30 : PortOrder.Rule (edge g1653) :=
  PortOrder.labelled g1653 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 13 9 0)
    (PortOrder.forests g3 g14 g1654 g3) (PortOrder.four_bounds g3 g14 g1654 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1654) (by exact @boundg3))
    a30roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1653.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1654 g3) p)) (a30roles e.1) (a30roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1657p0 : Rule (edge g1657) :=
  labelled_rule g1657 g1659 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg1659) (by exact @boundg3) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
