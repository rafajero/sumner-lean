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
import Sumner_PureSitesLayer01x09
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

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385212v7 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,7,true,8,LeafCertificates.tail PortBatch.entry028385212.tree 7 true g402 24 8
    (by exact @PortBatch.case028385212) (by exact @boundg402) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg411 : Universal (edge g411) 14 :=
  combine_pieces g411 g412 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg412) (by exact @boundg6) (by decide) (by decide)

theorem boundg420 : Universal (edge g420) 14 :=
  combine_pieces g420 g412 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg412) (by exact @boundg26) (by decide) (by decide)

theorem boundg425 : Universal (edge g425) 14 :=
  combine_pieces g425 g412 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg412) (by exact @boundg24) (by decide) (by decide)

theorem boundg429 : Universal (edge g429) 14 :=
  combine_pieces g429 g412 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg412) (by exact @boundg13) (by decide) (by decide)

def g430p2 : Rule (edge g430) :=
  labelled_rule g430 g3 g412 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg412) (by decide) (by decide)

noncomputable def site028385212v14 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,14,true,9,LeafCertificates.tail PortBatch.entry028385212.tree 14 true g434 25 9
    (by exact @PortBatch.case028385212) (by exact @boundg434) (by decide) {14,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g443p1 : Rule (edge g443) :=
  labelled_rule g443 g446 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg446) (by exact @boundg13) (by decide) (by decide)

def g450p1 : Rule (edge g450) :=
  labelled_rule g450 g452 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg452) (by exact @boundg13) (by decide) (by decide)

def g458p6 : Rule (edge g458) :=
  labelled_rule g458 g3 g461 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg461) (by decide) (by decide)

def g486p5 : Rule (edge g486) :=
  labelled_rule g486 g3 g489 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg489) (by decide) (by decide)

theorem boundg512 : Universal (edge g512) 17 :=
  ScoreSeed.by_scores ([g512p0, g512p1, g512p2, g512p3, g512p6] : List (Rule (edge g512))).get 17 6 8 (by decide) middle66

theorem boundg520 : Universal (edge g520) 10 :=
  LeafCertificates.relabel g520 g489 ([0, 2, 3, 4, 5, 6, 1, 7]).get false (by decide) (by decide) (by exact @boundg489) (by decide)

theorem boundg542 : Universal (edge g542) 10 :=
  ScoreSeed.by_scores ([g542p0, g542p1, g542p2, g542p3] : List (Rule (edge g542))).get 10 4 5 (by decide) middle72

def g551p5 : Rule (edge g551) :=
  labelled_rule g551 g24 g554 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 8 (by exact @boundg24) (by exact @boundg554) (by decide) (by decide)

def g565p6 : Rule (edge g565) :=
  labelled_rule g565 g3 g568 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg568) (by decide) (by decide)

def g586p2 : Rule (edge g586) :=
  labelled_rule g586 g3 g588 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg3) (by exact @boundg588) (by decide) (by decide)

theorem boundg613 : Universal (edge g613) 10 :=
  by_window ([g613p0, g613p3, g613p4] : List (Rule (edge g613))).get 10 0 5 (by decide) (by decide)

theorem boundg631 : Universal (edge g631) 15 :=
  combine_pieces g631 g632 g211 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 7 (by exact @boundg632) (by exact @boundg211) (by decide) (by decide)

theorem boundg636 : Universal (edge g636) 13 :=
  combine_pieces g636 g632 g222 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 5 (by exact @boundg632) (by exact @boundg222) (by decide) (by decide)

theorem boundg641 : Universal (edge g641) 11 :=
  combine_pieces g641 g632 g477 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg632) (by exact @boundg477) (by decide) (by decide)

theorem boundg642 : Universal (edge g642) 16 :=
  by_window ([g642p0, g642p6, g642p3] : List (Rule (edge g642))).get 16 0 8 (by decide) (by decide)

theorem boundg650 : Universal (edge g650) 11 :=
  combine_pieces g650 g632 g38 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg632) (by exact @boundg38) (by decide) (by decide)

theorem boundg655 : Universal (edge g655) 12 :=
  combine_pieces g655 g632 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg632) (by exact @boundg52) (by decide) (by decide)

theorem boundg660 : Universal (edge g660) 14 :=
  combine_pieces g660 g632 g253 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg632) (by exact @boundg253) (by decide) (by decide)

def g661p1 : Rule (edge g661) :=
  labelled_rule g661 g662 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg662) (by exact @boundg13) (by decide) (by decide)

def g664p1 : Rule (edge g664) :=
  labelled_rule g664 g665 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg665) (by exact @boundg13) (by decide) (by decide)

def g668p1 : Rule (edge g668) :=
  labelled_rule g668 g670 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg670) (by exact @boundg13) (by decide) (by decide)

theorem boundg693 : Universal (edge g693) 12 :=
  combine_pieces g693 g694 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    12 2 (by exact @boundg694) (by exact @boundg24) (by decide) (by decide)

theorem boundg697 : Universal (edge g697) 10 :=
  combine_pieces g697 g698 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    10 2 (by exact @boundg698) (by exact @boundg24) (by decide) (by decide)

def g702p6 : Rule (edge g702) :=
  labelled_rule g702 g24 g704 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8)]).get
    2 9 (by exact @boundg24) (by exact @boundg704) (by decide) (by decide)

def g722p5 : Rule (edge g722) :=
  labelled_rule g722 g725 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    11 1 (by exact @boundg725) (by exact @boundg13) (by decide) (by decide)

theorem boundg748 : Universal (edge g748) 15 :=
  combine_pieces g748 g632 g340 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 7 (by exact @boundg632) (by exact @boundg340) (by decide) (by decide)

theorem boundg751 : Universal (edge g751) 13 :=
  combine_pieces g751 g632 g352 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 5 (by exact @boundg632) (by exact @boundg352) (by decide) (by decide)

theorem boundg754 : Universal (edge g754) 12 :=
  combine_pieces g754 g632 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg632) (by exact @boundg92) (by decide) (by decide)

def g757p3 : Rule (edge g757) :=
  labelled_rule g757 g3 g761 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg761) (by decide) (by decide)

def g768p1 : Rule (edge g768) :=
  labelled_rule g768 g769 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg769) (by exact @boundg13) (by decide) (by decide)

def g771p2 : Rule (edge g771) :=
  labelled_rule g771 g24 g772 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 12 (by exact @boundg24) (by exact @boundg772) (by decide) (by decide)

def g771p1 : Rule (edge g771) :=
  labelled_rule g771 g769 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg769) (by exact @boundg3) (by decide) (by decide)

def g771p7 : Rule (edge g771) :=
  labelled_rule g771 g777 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0)]).get
    14 1 (by exact @boundg777) (by exact @boundg13) (by decide) (by decide)

theorem boundg797 : Universal (edge g797) 9 :=
  ScoreSeed.by_scores ([g797p0, g797p1, g797p2, g797p4] : List (Rule (edge g797))).get 9 4 4 (by decide) middle124

theorem boundg811 : Universal (edge g811) 15 :=
  combine_pieces g811 g632 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    11 7 (by exact @boundg632) (by exact @boundg407) (by decide) (by decide)

def g815p1 : Rule (edge g815) :=
  labelled_rule g815 g817 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg817) (by exact @boundg13) (by decide) (by decide)

def g821p0 : Rule (edge g821) :=
  labelled_rule g821 g3 g822 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg822) (by decide) (by decide)

def g825p8 : Rule (edge g825) :=
  labelled_rule g825 g13 g827 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg13) (by exact @boundg827) (by decide) (by decide)

def g855p7 : Rule (edge g855) :=
  labelled_rule g855 g3 g861 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg861) (by decide) (by decide)

def g848p4 : Rule (edge g848) :=
  labelled_rule g848 g863 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg863) (by exact @boundg3) (by decide) (by decide)

def g866p3 : Rule (edge g866) :=
  labelled_rule g866 g3 g863 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg3) (by exact @boundg863) (by decide) (by decide)

noncomputable def site028387620v13 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,13,false,10,LeafCertificates.tail PortBatch.entry028387620.tree 13 false g868 26 10
    (by exact @PortBatch.case028387620) (by exact @boundg868) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg874 : Universal (edge g874) 16 :=
  combine_pieces g874 g875 g211 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    12 7 (by exact @boundg875) (by exact @boundg211) (by decide) (by decide)

theorem boundg880 : Universal (edge g880) 11 :=
  LeafCertificates.relabel g880 g588 ([0, 2, 3, 4, 5, 6, 7, 1, 8]).get false (by decide) (by decide) (by exact @boundg588) (by decide)

theorem boundg891 : Universal (edge g891) 16 :=
  ScoreSeed.by_scores ([g891p0, g891p4, g891p3] : List (Rule (edge g891))).get 16 6 8 (by decide) middle143

def g904p8 : Rule (edge g904) :=
  labelled_rule g904 g24 g906 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inr (.inl 10), .inr (.inl 11)]).get
    2 14 (by exact @boundg24) (by exact @boundg906) (by decide) (by decide)

theorem boundg929 : Universal (edge g929) 10 :=
  by_window ([g929p0, g929p4] : List (Rule (edge g929))).get 10 0 5 (by decide) (by decide)

def g936p0 : Rule (edge g936) :=
  labelled_rule g936 g24 g937 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg24) (by exact @boundg937) (by decide) (by decide)

theorem boundg944 : Universal (edge g944) 9 :=
  by_window ([g944p0, g944p3] : List (Rule (edge g944))).get 9 0 4 (by decide) (by decide)

theorem boundg949 : Universal (edge g949) 16 :=
  combine_pieces g949 g875 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    12 7 (by exact @boundg875) (by exact @boundg340) (by decide) (by decide)

def g954p5 : Rule (edge g954) :=
  labelled_rule g954 g958 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg958) (by exact @boundg3) (by decide) (by decide)

def g961p3 : Rule (edge g961) :=
  labelled_rule g961 g3 g958 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg958) (by decide) (by decide)

def g973p0 : Rule (edge g973) :=
  labelled_rule g973 g24 g974 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 14 (by exact @boundg24) (by exact @boundg974) (by decide) (by decide)

def g977p0 : Rule (edge g977) :=
  labelled_rule g977 g24 g978 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg24) (by exact @boundg978) (by decide) (by decide)

def g981p0 : Rule (edge g981) :=
  labelled_rule g981 g24 g982 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 11 (by exact @boundg24) (by exact @boundg982) (by decide) (by decide)

def g990p0 : Rule (edge g990) :=
  labelled_rule g990 g24 g991 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg24) (by exact @boundg991) (by decide) (by decide)

theorem boundg992 : Universal (edge g992) 10 :=
  by_window ([g992p0, g992p4, g992p5] : List (Rule (edge g992))).get 10 0 5 (by decide) (by decide)

def g996p0 : Rule (edge g996) :=
  labelled_rule g996 g24 g998 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 10 (by exact @boundg24) (by exact @boundg998) (by decide) (by decide)

def g999p0 : Rule (edge g999) :=
  labelled_rule g999 g24 g1000 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg24) (by exact @boundg1000) (by decide) (by decide)

def g1001p0 : Rule (edge g1001) :=
  labelled_rule g1001 g24 g1002 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg24) (by exact @boundg1002) (by decide) (by decide)

def g1004p0 : Rule (edge g1004) :=
  labelled_rule g1004 g24 g1006 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 12 (by exact @boundg24) (by exact @boundg1006) (by decide) (by decide)

theorem boundg1008 : Universal (edge g1008) 16 :=
  combine_pieces g1008 g875 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    12 7 (by exact @boundg875) (by exact @boundg407) (by decide) (by decide)

theorem boundg1012 : Universal (edge g1012) 14 :=
  combine_pieces g1012 g632 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg632) (by exact @boundg593) (by decide) (by decide)

def g1024p0 : Rule (edge g1024) :=
  labelled_rule g1024 g1025 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    13 1 (by exact @boundg1025) (by exact @boundg13) (by decide) (by decide)

def g1031p0 : Rule (edge g1031) :=
  labelled_rule g1031 g1033 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10]).get
    11 1 (by exact @boundg1033) (by exact @boundg13) (by decide) (by decide)

def g1037p0 : Rule (edge g1037) :=
  labelled_rule g1037 g1039 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg1039) (by exact @boundg13) (by decide) (by decide)

theorem boundg1049 : Universal (edge g1049) 6 :=
  LeafCertificates.relabel g1049 g991 ([3, 1, 0, 4, 2, 5]).get false (by decide) (by decide) (by exact @boundg991) (by decide)

theorem boundg1056 : Universal (edge g1056) 7 :=
  combine_pieces g1056 g1057 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4]).get
    7 2 (by exact @boundg1057) (by exact @boundg24) (by decide) (by decide)

def g1058p0 : Rule (edge g1058) :=
  labelled_rule g1058 g1060 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg1060) (by exact @boundg3) (by decide) (by decide)

theorem boundg1074 : Universal (edge g1074) 7 :=
  LeafCertificates.relabel g1074 g1057 ([1, 0, 3, 2, 4]).get false (by decide) (by decide) (by exact @boundg1057) (by decide)

def g1072p3 : Rule (edge g1072) :=
  labelled_rule g1072 g3 g1076 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1076) (by decide) (by decide)

def g1087p0 : Rule (edge g1087) :=
  labelled_rule g1087 g1088 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg1088) (by exact @boundg13) (by decide) (by decide)

def g1087p3 : Rule (edge g1087) :=
  labelled_rule g1087 g3 g1090 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg1090) (by decide) (by decide)

theorem boundg1091 : Universal (edge g1091) 12 :=
  by_window ([g1091p0, g1091p4] : List (Rule (edge g1091))).get 12 6 0 (by decide) (by decide)

def g1106p1 : Rule (edge g1106) :=
  labelled_rule g1106 g13 g1107 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg13) (by exact @boundg1107) (by decide) (by decide)

def g1106p3 : Rule (edge g1106) :=
  labelled_rule g1106 g3 g1108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg3) (by exact @boundg1108) (by decide) (by decide)

def g1133p0 : Rule (edge g1133) :=
  labelled_rule g1133 g1135 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg1135) (by exact @boundg13) (by decide) (by decide)

theorem boundg1142 : Universal (edge g1142) 8 :=
  combine_pieces g1142 g1057 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    7 3 (by exact @boundg1057) (by exact @boundg26) (by decide) (by decide)

theorem boundg1143 : Universal (edge g1143) 10 :=
  LeafCertificates.relabel g1143 g998 ([1, 2, 5, 4, 6, 7, 8, 0, 3]).get false (by decide) (by decide) (by exact @boundg998) (by decide)

noncomputable def site028388367v10 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,10,true,10,LeafCertificates.tail PortBatch.entry028388367.tree 10 true g1149 26 10
    (by exact @PortBatch.case028388367) (by exact @boundg1149) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1162p3 : Rule (edge g1162) :=
  labelled_rule g1162 g3 g1163 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1163) (by decide) (by decide)

theorem boundg1175 : Universal (edge g1175) 8 :=
  combine_pieces g1175 g1176 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg1176) (by exact @boundg92) (by decide) (by decide)

def g1183p0 : Rule (edge g1183) :=
  labelled_rule g1183 g1184 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10]).get
    11 1 (by exact @boundg1184) (by exact @boundg13) (by decide) (by decide)

theorem boundg1193 : Universal (edge g1193) 9 :=
  combine_pieces g1193 g1057 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4]).get
    7 4 (by exact @boundg1057) (by exact @boundg6) (by decide) (by decide)

theorem boundg1194 : Universal (edge g1194) 10 :=
  combine_pieces g1194 g87 g1176 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    8 5 (by exact @boundg87) (by exact @boundg1176) (by decide) (by decide)

noncomputable def site028388368v10 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,10,false,10,LeafCertificates.tail PortBatch.entry028388368.tree 10 false g1149 26 10
    (by exact @PortBatch.case028388368) (by exact @boundg1149) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388368v11 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,11,false,10,LeafCertificates.tail PortBatch.entry028388368.tree 11 false g1149 26 10
    (by exact @PortBatch.case028388368) (by exact @boundg1149) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388368v12 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,12,false,10,LeafCertificates.tail PortBatch.entry028388368.tree 12 false g1149 26 10
    (by exact @PortBatch.case028388368) (by exact @boundg1149) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388368v13 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,13,false,10,LeafCertificates.tail PortBatch.entry028388368.tree 13 false g1149 26 10
    (by exact @PortBatch.case028388368) (by exact @boundg1149) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1202p1 : Rule (edge g1202) :=
  labelled_rule g1202 g13 g1218 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @boundg13) (by exact @boundg1218) (by decide) (by decide)

def g1221p1 : Rule (edge g1221) :=
  labelled_rule g1221 g13 g1224 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @boundg13) (by exact @boundg1224) (by decide) (by decide)

def g1243p0 : Rule (edge g1243) :=
  labelled_rule g1243 g1244 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg1244) (by exact @boundg13) (by decide) (by decide)

theorem boundg1245 : Universal (edge g1245) 16 :=
  combine_pieces g1245 g1246 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @boundg1246) (by exact @boundg13) (by decide) (by decide)

theorem boundg1251 : Universal (edge g1251) 18 :=
  combine_pieces g1251 g1252 g105 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 6 (by exact @boundg1252) (by exact @boundg105) (by decide) (by decide)

noncomputable def site117865175v3 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,3,false,3,LeafCertificates.tail PortBatch.entry117865175.tree 3 false g1257 22 3
    (by exact @PortBatch.case117865175) (by exact @boundg1257) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site117865175v4 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,4,true,12,LeafCertificates.tail PortBatch.entry117865175.tree 4 true g1260 28 12
    (by exact @PortBatch.case117865175) (by exact @boundg1260) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site117865175v5 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,5,true,12,LeafCertificates.tail PortBatch.entry117865175.tree 5 true g1260 28 12
    (by exact @PortBatch.case117865175) (by exact @boundg1260) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site117865175v6 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,6,true,12,LeafCertificates.tail PortBatch.entry117865175.tree 6 true g1260 28 12
    (by exact @PortBatch.case117865175) (by exact @boundg1260) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site117865175v7 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,7,false,12,LeafCertificates.tail PortBatch.entry117865175.tree 7 false g1266 28 12
    (by exact @PortBatch.case117865175) (by exact @boundg1266) (by decide) {7,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1272 : Universal (edge g1272) 24 :=
  combine_pieces g1272 g1273 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1273) (by exact @boundg24) (by decide) (by decide)

noncomputable def site117865175v14 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,14,false,12,LeafCertificates.tail PortBatch.entry117865175.tree 14 false g1281 28 12
    (by exact @PortBatch.case117865175) (by exact @boundg1281) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site117865175v15 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,15,false,12,LeafCertificates.tail PortBatch.entry117865175.tree 15 false g1281 28 12
    (by exact @PortBatch.case117865175) (by exact @boundg1281) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1286 : Universal (edge g1286) 10 :=
  combine_pieces g1286 g1287 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg1287) (by exact @boundg1288) (by decide) (by decide)

theorem boundg1291 : Universal (edge g1291) 11 :=
  combine_pieces g1291 g1292 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @boundg1292) (by exact @boundg1288) (by decide) (by decide)

def g1295p8 : Rule (edge g1295) :=
  labelled_rule g1295 g3 g1296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1296) (by decide) (by decide)

theorem boundg1301 : Universal (edge g1301) 22 :=
  combine_pieces g1301 g1302 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg1302) (by exact @boundg92) (by decide) (by decide)

theorem boundg1304 : Universal (edge g1304) 24 :=
  combine_pieces g1304 g1305 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1305) (by exact @boundg24) (by decide) (by decide)

noncomputable def site124415525v9 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,9,false,12,LeafCertificates.tail PortBatch.entry124415525.tree 9 false g1307 28 12
    (by exact @PortBatch.case124415525) (by exact @boundg1307) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415525v10 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,10,false,12,LeafCertificates.tail PortBatch.entry124415525.tree 10 false g1307 28 12
    (by exact @PortBatch.case124415525) (by exact @boundg1307) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1312 : Universal (edge g1312) 12 :=
  combine_pieces g1312 g1287 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @boundg1287) (by exact @boundg11) (by decide) (by decide)

theorem boundg1317 : Universal (edge g1317) 14 :=
  combine_pieces g1317 g1318 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @boundg1318) (by exact @boundg11) (by decide) (by decide)

theorem boundg1319 : Universal (edge g1319) 28 :=
  by_window ([g1319p0] : List (Rule (edge g1319))).get 28 14 0 (by decide) (by decide)

theorem boundg1324 : Universal (edge g1324) 16 :=
  combine_pieces g1324 g1325 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg1325) (by exact @boundg11) (by decide) (by decide)

def g1330p6 : Rule (edge g1330) :=
  labelled_rule g1330 g3 g1331 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1331) (by decide) (by decide)

theorem boundg1336 : Universal (edge g1336) 11 :=
  combine_pieces g1336 g1337 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg1337) (by exact @boundg1288) (by decide) (by decide)

def g1339p8 : Rule (edge g1339) :=
  labelled_rule g1339 g3 g1340 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1340) (by decide) (by decide)

theorem boundg1343 : Universal (edge g1343) 14 :=
  combine_pieces g1343 g1344 g1345 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @boundg1344) (by exact @boundg1345) (by decide) (by decide)

theorem boundg1348 : Universal (edge g1348) 14 :=
  combine_pieces g1348 g5 g1349 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg5) (by exact @boundg1349) (by decide) (by decide)

def g1352p3 : Rule (edge g1352) :=
  labelled_rule g1352 g3 g1353 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg1353) (by decide) (by decide)

theorem boundg1354 : Universal (edge g1354) 24 :=
  combine_pieces g1354 g1355 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inl 12]).get
    24 2 (by exact @boundg1355) (by exact @boundg24) (by decide) (by decide)

theorem boundg1360 : Universal (edge g1360) 9 :=
  LeafCertificates.relabel g1360 g1345 ([4, 5, 6, 7, 8, 2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg1345) (by decide)

theorem boundg1362 : Universal (edge g1362) 16 :=
  combine_pieces g1362 g5 g1363 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 11 (by exact @boundg5) (by exact @boundg1363) (by decide) (by decide)

def g1365p6 : Rule (edge g1365) :=
  labelled_rule g1365 g3 g1366 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg1366) (by decide) (by decide)

theorem boundg1374 : Universal (edge g1374) 10 :=
  combine_pieces g1374 g1375 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    9 2 (by exact @boundg1375) (by exact @boundg24) (by decide) (by decide)

def g1380p0 : Rule (edge g1380) :=
  labelled_rule g1380 g1382 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg1382) (by exact @boundg3) (by decide) (by decide)

def g1385p4 : Rule (edge g1385) :=
  labelled_rule g1385 g24 g1386 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg24) (by exact @boundg1386) (by decide) (by decide)

def g1388p0 : Rule (edge g1388) :=
  labelled_rule g1388 g1390 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg1390) (by exact @boundg3) (by decide) (by decide)

theorem boundg1393 : Universal (edge g1393) 9 :=
  LeafCertificates.relabel g1393 g1375 ([0, 6, 7, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg1375) (by decide)

theorem boundg1396 : Universal (edge g1396) 14 :=
  combine_pieces g1396 g1344 g1397 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @boundg1344) (by exact @boundg1397) (by decide) (by decide)

theorem boundg1405 : Universal (edge g1405) 14 :=
  combine_pieces g1405 g5 g1406 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg5) (by exact @boundg1406) (by decide) (by decide)

def g1409p0 : Rule (edge g1409) :=
  labelled_rule g1409 g1406 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1406) (by exact @boundg3) (by decide) (by decide)

theorem boundg1420 : Universal (edge g1420) 12 :=
  combine_pieces g1420 g5 g1421 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 7 (by exact @boundg5) (by exact @boundg1421) (by decide) (by decide)

theorem boundg1422 : Universal (edge g1422) 13 :=
  combine_pieces g1422 g11 g1375 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg11) (by exact @boundg1375) (by decide) (by decide)

theorem boundg1426 : Universal (edge g1426) 9 :=
  LeafCertificates.relabel g1426 g1397 ([4, 5, 6, 7, 8, 2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg1397) (by decide)

def g1428p1 : Rule (edge g1428) :=
  labelled_rule g1428 g708 g1430 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 8 (by exact @boundg708) (by exact @boundg1430) (by decide) (by decide)

theorem boundg1433 : Universal (edge g1433) 15 :=
  combine_pieces g1433 g5 g1434 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 10 (by exact @boundg5) (by exact @boundg1434) (by decide) (by decide)

theorem boundg1435 : Universal (edge g1435) 16 :=
  combine_pieces g1435 g1436 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg1436) (by exact @boundg11) (by decide) (by decide)

theorem boundg1441 : Universal (edge g1441) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1441))).get ([a24] : List (PortOrder.Rule (edge g1441))).get 24 12 (by decide) (by decide) (by decide)

noncomputable def site125393888v4 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,4,false,12,LeafCertificates.tail PortBatch.entry125393888.tree 4 false g1443 28 12
    (by exact @PortBatch.case125393888) (by exact @boundg1443) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393888v5 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,5,false,12,LeafCertificates.tail PortBatch.entry125393888.tree 5 false g1443 28 12
    (by exact @PortBatch.case125393888) (by exact @boundg1443) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1447 : Universal (edge g1447) 10 :=
  combine_pieces g1447 g1287 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg1287) (by exact @boundg14) (by decide) (by decide)

theorem boundg1451 : Universal (edge g1451) 11 :=
  LeafCertificates.relabel g1451 g1292 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @boundg1292) (by decide)

theorem boundg1457 : Universal (edge g1457) 8 :=
  by_window ([g1457p1, g1457p3] : List (Rule (edge g1457))).get 8 0 4 (by decide) (by decide)

theorem boundg1460 : Universal (edge g1460) 28 :=
  by_window ([g1460p0] : List (Rule (edge g1460))).get 28 14 0 (by decide) (by decide)

noncomputable def site125393888v14 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,14,true,12,LeafCertificates.tail PortBatch.entry125393888.tree 14 true g1465 28 12
    (by exact @PortBatch.case125393888) (by exact @boundg1465) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1471 : Universal (edge g1471) 11 :=
  combine_pieces g1471 g1472 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg1472) (by exact @boundg14) (by decide) (by decide)

def g1470p0 : Rule (edge g1470) :=
  labelled_rule g1470 g1474 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg1474) (by exact @boundg3) (by decide) (by decide)

theorem boundg1481 : Universal (edge g1481) 12 :=
  ScoreSeed.by_scores ([g1481p0, g1481p3] : List (Rule (edge g1481))).get 12 5 6 (by decide) (PortOrder.turn_middle (D:=edge g1481) (E:=edge g1482) (by decide) middle225 (by decide))

theorem boundg1490 : Universal (edge g1490) 10 :=
  combine_pieces g1490 g1287 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg1287) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1495 : Universal (edge g1495) 12 :=
  LeafCertificates.relabel g1495 g1474 ([4, 3, 2, 1, 5, 0, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg1474) (by decide)

theorem boundg1500 : Universal (edge g1500) 9 :=
  combine_pieces g1500 g1501 g78 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg1501) (by exact @boundg78) (by decide) (by decide)

noncomputable def site125393889v9 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,9,true,12,LeafCertificates.tail PortBatch.entry125393889.tree 9 true g1502 28 12
    (by exact @PortBatch.case125393889) (by exact @boundg1502) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393889v14 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,14,false,12,LeafCertificates.tail PortBatch.entry125393889.tree 14 false g1465 28 12
    (by exact @PortBatch.case125393889) (by exact @boundg1465) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
