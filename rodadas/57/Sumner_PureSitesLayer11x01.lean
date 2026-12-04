import Sumner_LeafCertificates
import Sumner_PureSites03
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
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer05x03
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x03
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer08x02
import Sumner_PureSitesLayer09x01
import Sumner_PureSitesLayer10x01
import Sumner_PureSitesLayer10x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg422 : Universal (edge g422) 21 :=
  ScoreSeed.by_scores ([g422p1, g422p0, g422p2, g422p3, g422p7] : List (Rule (edge g422))).get 21 9 11 (by decide) middle49

theorem boundg438 : Universal (edge g438) 24 :=
  ScoreSeed.by_scores ([g438p2, g438p8, g438p3] : List (Rule (edge g438))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g438) (E:=edge g439) (by decide) middle52 (by decide))

theorem boundg482 : Universal (edge g482) 16 :=
  ScoreSeed.by_scores ([g482p0, g482p1, g482p3, g482p4] : List (Rule (edge g482))).get 16 7 8 (by decide) middle61

theorem boundg502 : Universal (edge g502) 21 :=
  ScoreSeed.by_scores ([g502p1, g502p2, g502p3, g502p5, g502p8] : List (Rule (edge g502))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge g502) (E:=edge g503) (by decide) middle64 (by decide))

def g498p6 : Rule (edge g498) :=
  labelled_rule g498 g3 g527 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg527) (by decide) (by decide)

theorem boundg537 : Universal (edge g537) 18 :=
  ScoreSeed.by_scores ([g537p0, g537p1, g537p7, g537p3] : List (Rule (edge g537))).get 18 7 9 (by decide) (PortOrder.turn_middle (D:=edge g537) (E:=edge g538) (by decide) middle71 (by decide))

theorem boundg581 : Universal (edge g581) 18 :=
  ScoreSeed.by_scores ([g581p0, g581p1, g581p3, g581p4] : List (Rule (edge g581))).get 18 8 9 (by decide) middle81

def g605p3 : Rule (edge g605) :=
  labelled_rule g605 g3 g608 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg608) (by decide) (by decide)

def g605p4 : Rule (edge g605) :=
  labelled_rule g605 g617 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg617) (by exact @boundg3) (by decide) (by decide)

def g620p3 : Rule (edge g620) :=
  labelled_rule g620 g608 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg608) (by exact @boundg3) (by decide) (by decide)

def g635p3 : Rule (edge g635) :=
  labelled_rule g635 g638 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg638) (by exact @boundg3) (by decide) (by decide)

def g635p5 : Rule (edge g635) :=
  labelled_rule g635 g3 g654 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg654) (by decide) (by decide)

def g658p3 : Rule (edge g658) :=
  labelled_rule g658 g654 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg654) (by exact @boundg3) (by decide) (by decide)

theorem boundg664 : Universal (edge g664) 22 :=
  ScoreSeed.by_scores ([g664p2, g664p1, g664p0, g664p3] : List (Rule (edge g664))).get 22 9 11 (by decide) middle99

theorem boundg689 : Universal (edge g689) 21 :=
  ScoreSeed.by_scores ([g689p0, g689p1, g689p8, g689p3] : List (Rule (edge g689))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge g689) (E:=edge g690) (by decide) middle103 (by decide))

def g719p5 : Rule (edge g719) :=
  labelled_rule g719 g3 g722 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg722) (by decide) (by decide)

theorem boundg742 : Universal (edge g742) 18 :=
  ScoreSeed.by_scores ([g742p0, g742p1, g742p3, g742p5, g742p6] : List (Rule (edge g742))).get 18 7 9 (by decide) middle114

def g749p3 : Rule (edge g749) :=
  labelled_rule g749 g752 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg752) (by exact @boundg3) (by decide) (by decide)

def g749p4 : Rule (edge g749) :=
  labelled_rule g749 g3 g638 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg3) (by exact @boundg638) (by decide) (by decide)

theorem boundg790 : Universal (edge g790) 12 :=
  combine_pieces g790 g791 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8]).get
    12 1 (by exact @boundg791) (by exact @boundg13) (by decide) (by decide)

theorem boundg801 : Universal (edge g801) 20 :=
  ScoreSeed.by_scores ([g801p1, g801p0, g801p4, g801p6] : List (Rule (edge g801))).get 20 8 10 (by decide) middle125

def g815p3 : Rule (edge g815) :=
  labelled_rule g815 g819 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg819) (by exact @boundg3) (by decide) (by decide)

theorem boundg848 : Universal (edge g848) 17 :=
  ScoreSeed.by_scores ([g848p0, g848p1, g848p3, g848p4] : List (Rule (edge g848))).get 17 6 8 (by decide) middle132

def g878p3 : Rule (edge g878) :=
  labelled_rule g878 g3 g882 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg3) (by exact @boundg882) (by decide) (by decide)

def g878p6 : Rule (edge g878) :=
  labelled_rule g878 g900 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg900) (by exact @boundg3) (by decide) (by decide)

def g923p2 : Rule (edge g923) :=
  labelled_rule g923 g3 g925 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg925) (by decide) (by decide)

def g936p2 : Rule (edge g936) :=
  labelled_rule g936 g3 g938 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg938) (by decide) (by decide)

def g950p3 : Rule (edge g950) :=
  labelled_rule g950 g3 g954 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg3) (by exact @boundg954) (by decide) (by decide)

def g970p5 : Rule (edge g970) :=
  labelled_rule g970 g3 g938 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg938) (by decide) (by decide)

def g986p2 : Rule (edge g986) :=
  labelled_rule g986 g3 g988 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg988) (by decide) (by decide)

theorem boundg996 : Universal (edge g996) 18 :=
  ScoreSeed.by_scores ([g996p0, g996p1, g996p3] : List (Rule (edge g996))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge g996) (E:=edge g997) (by decide) middle162 (by decide))

def g1010p3 : Rule (edge g1010) :=
  labelled_rule g1010 g3 g752 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg3) (by exact @boundg752) (by decide) (by decide)

def g1010p6 : Rule (edge g1010) :=
  labelled_rule g1010 g1014 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg1014) (by exact @boundg3) (by decide) (by decide)

theorem boundg1031 : Universal (edge g1031) 19 :=
  ScoreSeed.by_scores ([g1031p0, g1031p1, g1031p2, g1031p3, g1031p6] : List (Rule (edge g1031))).get 19 9 11 (by decide) (PortOrder.turn_middle (D:=edge g1031) (E:=edge g1032) (by decide) middle169 (by decide))

def g1052p2 : Rule (edge g1052) :=
  labelled_rule g1052 g1054 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1054) (by exact @boundg3) (by decide) (by decide)

def g1065p2 : Rule (edge g1065) :=
  labelled_rule g1065 g1071 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1071) (by exact @boundg3) (by decide) (by decide)

theorem boundg1082 : Universal (edge g1082) 14 :=
  combine_pieces g1082 g1083 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg1083) (by exact @boundg6) (by decide) (by decide)

theorem boundg1100 : Universal (edge g1100) 14 :=
  ScoreSeed.by_scores ([g1100p2, g1100p1, g1100p3] : List (Rule (edge g1100))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g1100) (E:=edge g1101) (by decide) middle179 (by decide))

theorem boundg1122 : Universal (edge g1122) 22 :=
  ScoreSeed.by_scores ([g1122p0, g1122p1, g1122p2, g1122p3] : List (Rule (edge g1122))).get 22 9 12 (by decide) (PortOrder.turn_middle (D:=edge g1122) (E:=edge g1123) (by decide) middle181 (by decide))

theorem boundg1139 : Universal (edge g1139) 15 :=
  combine_pieces g1139 g1140 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg1140) (by exact @boundg6) (by decide) (by decide)

def g1168p3 : Rule (edge g1168) :=
  labelled_rule g1168 g3 g1172 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg3) (by exact @boundg1172) (by decide) (by decide)

theorem boundg1181 : Universal (edge g1181) 13 :=
  combine_pieces g1181 g1172 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8]).get
    13 4 (by exact @boundg1172) (by exact @boundg6) (by decide) (by decide)

def g1179p3 : Rule (edge g1179) :=
  labelled_rule g1179 g3 g1183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 22 (by exact @boundg3) (by exact @boundg1183) (by decide) (by decide)

theorem boundg1188 : Universal (edge g1188) 27 :=
  ScoreSeed.by_scores ([g1188p2, g1188p1] : List (Rule (edge g1188))).get 27 11 16 (by decide) (PortOrder.turn_middle (D:=edge g1188) (E:=edge g1189) (by decide) middle194 (by decide))

def g1210p3 : Rule (edge g1210) :=
  labelled_rule g1210 g3 g1214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg3) (by exact @boundg1214) (by decide) (by decide)

theorem boundg1226 : Universal (edge g1226) 12 :=
  combine_pieces g1226 g1214 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7]).get
    12 4 (by exact @boundg1214) (by exact @boundg6) (by decide) (by decide)

def g1233p3 : Rule (edge g1233) :=
  labelled_rule g1233 g3 g1238 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 22 (by exact @boundg3) (by exact @boundg1238) (by decide) (by decide)

noncomputable def site124415537v15 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,15,true,12,LeafCertificates.tail PortBatch.entry124415537.tree 15 true g1361 28 12
    (by exact @PortBatch.case124415537) (by exact @boundg1361) (by decide) {15,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1379 : Universal (edge g1379) 20 :=
  combine_pieces g1379 g1380 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @boundg1380) (by exact @boundg52) (by decide) (by decide)

noncomputable def site124415561v3 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,3,false,4,LeafCertificates.tail PortBatch.entry124415561.tree 3 false g1387 22 4
    (by exact @PortBatch.case124415561) (by exact @boundg1387) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1394p10 : Rule (edge g1394) :=
  labelled_rule g1394 g3 g1399 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1399) (by decide) (by decide)

noncomputable def site124415561v9 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,9,false,11,LeafCertificates.tail PortBatch.entry124415561.tree 9 false g1403 27 11
    (by exact @PortBatch.case124415561) (by exact @boundg1403) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415561v10 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,10,false,11,LeafCertificates.tail PortBatch.entry124415561.tree 10 false g1403 27 11
    (by exact @PortBatch.case124415561) (by exact @boundg1403) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415561v11 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,11,false,1,LeafCertificates.tail PortBatch.entry124415561.tree 11 false g1413 19 1
    (by exact @PortBatch.case124415561) (by exact @boundg1413) (by decide) {11,0,12,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415561v13 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,13,false,10,LeafCertificates.tail PortBatch.entry124415561.tree 13 false g1423 26 10
    (by exact @PortBatch.case124415561) (by exact @boundg1423) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415561v14 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,14,false,10,LeafCertificates.tail PortBatch.entry124415561.tree 14 false g1423 26 10
    (by exact @PortBatch.case124415561) (by exact @boundg1423) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393888v7 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,7,true,4,LeafCertificates.tail PortBatch.entry125393888.tree 7 true g1448 22 4
    (by exact @PortBatch.case125393888) (by exact @boundg1448) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1453p9 : Rule (edge g1453) :=
  labelled_rule g1453 g3 g1454 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg1454) (by decide) (by decide)

noncomputable def site125393888v11 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,11,false,3,LeafCertificates.tail PortBatch.entry125393888.tree 11 false g1462 20 3
    (by exact @PortBatch.case125393888) (by exact @boundg1462) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1463 : Universal (edge g1463) 22 :=
  LeafCertificates.relabel g1463 g1448 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1448) (by decide)

noncomputable def site125393889v3 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,3,true,4,LeafCertificates.tail PortBatch.entry125393889.tree 3 true g1476 22 4
    (by exact @PortBatch.case125393889) (by exact @boundg1476) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393889v4 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,4,false,12,LeafCertificates.tail PortBatch.entry125393889.tree 4 false g1486 28 12
    (by exact @PortBatch.case125393889) (by exact @boundg1486) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393889v5 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,5,false,12,LeafCertificates.tail PortBatch.entry125393889.tree 5 false g1486 28 12
    (by exact @PortBatch.case125393889) (by exact @boundg1486) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393889v7 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,7,true,3,LeafCertificates.tail PortBatch.entry125393889.tree 7 true g1492 21 3
    (by exact @PortBatch.case125393889) (by exact @boundg1492) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1497p9 : Rule (edge g1497) :=
  labelled_rule g1497 g3 g1498 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg1498) (by decide) (by decide)

theorem boundg1503 : Universal (edge g1503) 28 :=
  by_window ([g1503p0] : List (Rule (edge g1503))).get 28 14 0 (by decide) (by decide)

theorem boundg1511 : Universal (edge g1511) 14 :=
  combine_pieces g1511 g1512 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg1512) (by exact @boundg14) (by decide) (by decide)

noncomputable def site125393898v3 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,3,true,4,LeafCertificates.tail PortBatch.entry125393898.tree 3 true g1522 22 4
    (by exact @PortBatch.case125393898) (by exact @boundg1522) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393898v4 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,4,false,12,LeafCertificates.tail PortBatch.entry125393898.tree 4 false g1527 28 12
    (by exact @PortBatch.case125393898) (by exact @boundg1527) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393898v5 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,5,false,12,LeafCertificates.tail PortBatch.entry125393898.tree 5 false g1527 28 12
    (by exact @PortBatch.case125393898) (by exact @boundg1527) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1531 : Universal (edge g1531) 21 :=
  LeafCertificates.relabel g1531 g1492 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg1492) (by decide)

theorem boundg1536 : Universal (edge g1536) 14 :=
  combine_pieces g1536 g1512 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 4 (by exact @boundg1512) (by exact @boundg1103) (by decide) (by decide)

noncomputable def site125393898v11 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,11,false,0,LeafCertificates.tail PortBatch.entry125393898.tree 11 false g1537 16 0
    (by exact @PortBatch.case125393898) (by exact @boundg1537) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394024v7 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,7,true,4,LeafCertificates.tail PortBatch.entry125394024.tree 7 true g1549 22 4
    (by exact @PortBatch.case125394024) (by exact @boundg1549) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1553 : Universal (edge g1553) 26 :=
  combine_pieces g1553 g1554 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg1554) (by exact @boundg13) (by decide) (by decide)

theorem boundg1562 : Universal (edge g1562) 22 :=
  LeafCertificates.relabel g1562 g1549 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1549) (by decide)

noncomputable def site125394024v15 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,15,false,12,LeafCertificates.tail PortBatch.entry125394024.tree 15 false g1565 28 12
    (by exact @PortBatch.case125394024) (by exact @boundg1565) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394025v3 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,3,false,4,LeafCertificates.tail PortBatch.entry125394025.tree 3 false g1476 22 4
    (by exact @PortBatch.case125394025) (by exact @boundg1476) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394025v7 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,7,true,3,LeafCertificates.tail PortBatch.entry125394025.tree 7 true g1578 21 3
    (by exact @PortBatch.case125394025) (by exact @boundg1578) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1582 : Universal (edge g1582) 25 :=
  combine_pieces g1582 g1583 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    25 1 (by exact @boundg1583) (by exact @boundg13) (by decide) (by decide)

theorem boundg1587 : Universal (edge g1587) 27 :=
  ScoreSeed.by_scores ([g1587p0, g1587p6] : List (Rule (edge g1587))).get 27 13 15 (by decide) (PortOrder.turn_middle (D:=edge g1587) (E:=edge g1588) (by decide) middle235 (by decide))

def g1594p6 : Rule (edge g1594) :=
  labelled_rule g1594 g3 g1597 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1597) (by decide) (by decide)

noncomputable def site125394034v3 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,3,false,4,LeafCertificates.tail PortBatch.entry125394034.tree 3 false g1522 22 4
    (by exact @PortBatch.case125394034) (by exact @boundg1522) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1605 : Universal (edge g1605) 21 :=
  LeafCertificates.relabel g1605 g1578 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg1578) (by decide)

def g1606p10 : Rule (edge g1606) :=
  labelled_rule g1606 g3 g1609 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1609) (by decide) (by decide)

theorem boundg1620 : Universal (edge g1620) 18 :=
  ScoreSeed.by_scores ([g1620p6, g1620p7] : List (Rule (edge g1620))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g1620) (E:=edge g1621) (by decide) middle239 (by decide))

theorem boundg1626 : Universal (edge g1626) 20 :=
  ScoreSeed.by_scores ([g1626p0, g1626p7] : List (Rule (edge g1626))).get 20 9 10 (by decide) (PortOrder.turn_middle (D:=edge g1626) (E:=edge g1627) (by decide) middle240 (by decide))

theorem boundg1645 : Universal (edge g1645) 16 :=
  combine_pieces g1645 g1646 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 4 (by exact @boundg1646) (by exact @boundg14) (by decide) (by decide)

noncomputable def site125394296v13 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,13,false,7,LeafCertificates.tail PortBatch.entry125394296.tree 13 false g1649 24 7
    (by exact @PortBatch.case125394296) (by exact @boundg1649) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1657 : Universal (edge g1657) 20 :=
  ScoreSeed.by_scores ([g1657p0, g1657p7] : List (Rule (edge g1657))).get 20 9 10 (by decide) (PortOrder.turn_middle (D:=edge g1657) (E:=edge g1658) (by decide) middle244 (by decide))

noncomputable def site125394297v10 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,10,false,10,LeafCertificates.tail PortBatch.entry125394297.tree 10 false g1673 26 10
    (by exact @PortBatch.case125394297) (by exact @boundg1673) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1680p6 : Rule (edge g1680) :=
  labelled_rule g1680 g3 g1684 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1684) (by decide) (by decide)

def g1692p10 : Rule (edge g1692) :=
  labelled_rule g1692 g3 g1695 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1695) (by decide) (by decide)

theorem boundg1759 : Universal (edge g1759) 24 :=
  combine_pieces g1759 g1760 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inl 12]).get
    24 2 (by exact @boundg1760) (by exact @boundg24) (by decide) (by decide)

theorem boundg1772 : Universal (edge g1772) 19 :=
  PortOrder.by_crossing ([g1772p2] : List (Rule (edge g1772))).get ([a50] : List (PortOrder.Rule (edge g1772))).get 19 9 (by decide) (by decide) (by decide)

noncomputable def site206679362v8 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,8,true,6,LeafCertificates.tail PortBatch.entry206679362.tree 8 true g1790 24 6
    (by exact @PortBatch.case206679362) (by exact @boundg1790) (by decide) {8,7,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1813 : Universal (edge g1813) 24 :=
  combine_pieces g1813 g1814 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1814) (by exact @boundg24) (by decide) (by decide)

theorem boundg1822 : Universal (edge g1822) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1822))).get ([a60] : List (PortOrder.Rule (edge g1822))).get 24 12 (by decide) (by decide) (by decide)

noncomputable def a62 : PortOrder.Rule (edge g1831) :=
  PortOrder.labelled g1831 (PortOrder.four 0 7 4 0) (PortOrder.four 0 8 4 0) (PortOrder.four 0 8 11 0)
    (PortOrder.forests g3 g1832 g69 g3) (PortOrder.four_bounds g3 g1832 g69 g3 (by exact @boundg3) (by exact @boundg1832) (by exact @boundg69) (by exact @boundg3))
    a62roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1831.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1832 g69 g3) p)) (a62roles e.1) (a62roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1836 : Universal (edge g1836) 18 :=
  ScoreSeed.by_scores ([g1836p6, g1836p7] : List (Rule (edge g1836))).get 18 8 10 (by decide) middle252

theorem boundg1850 : Universal (edge g1850) 16 :=
  combine_pieces g1850 g1851 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 6 (by exact @boundg1851) (by exact @boundg101) (by decide) (by decide)

def g1858p8 : Rule (edge g1858) :=
  labelled_rule g1858 g1861 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9]).get
    11 0 (by exact @boundg1861) (by exact @boundg3) (by decide) (by decide)

theorem boundg1863 : Universal (edge g1863) 22 :=
  ScoreSeed.by_scores ([g1863p1, g1863p0] : List (Rule (edge g1863))).get 22 8 11 (by decide) middle256

theorem boundg1866 : Universal (edge g1866) 26 :=
  ScoreSeed.by_scores ([g1866p1, g1866p0] : List (Rule (edge g1866))).get 26 10 13 (by decide) middle257

theorem boundg1872 : Universal (edge g1872) 27 :=
  ScoreSeed.by_scores ([g1872p0, g1872p1] : List (Rule (edge g1872))).get 27 11 15 (by decide) middle258

def g1884p7 : Rule (edge g1884) :=
  labelled_rule g1884 g1887 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg1887) (by exact @boundg3) (by decide) (by decide)

def g1889p1 : Rule (edge g1889) :=
  labelled_rule g1889 g3 g1890 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1890) (by decide) (by decide)

noncomputable def site215010824v10 : LeafCertificates.Entry :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,10,true,3,LeafCertificates.tail PortBatch.entry215010824.tree 10 true g1923 20 3
    (by exact @PortBatch.case215010824) (by exact @boundg1923) (by decide) {10,0,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1962 : Universal (edge g1962) 19 :=
  combine_pieces g1962 g1963 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inl 10]).get
    19 6 (by exact @boundg1963) (by exact @boundg253) (by decide) (by decide)

noncomputable def site215011848v11 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,11,false,2,LeafCertificates.tail PortBatch.entry215011848.tree 11 false g1968 21 2
    (by exact @PortBatch.case215011848) (by exact @boundg1968) (by decide) {11,10,12,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215011848v12 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,12,true,12,LeafCertificates.tail PortBatch.entry215011848.tree 12 true g1975 28 12
    (by exact @PortBatch.case215011848) (by exact @boundg1975) (by decide) {12,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215011848v13 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,13,true,12,LeafCertificates.tail PortBatch.entry215011848.tree 13 true g1975 28 12
    (by exact @PortBatch.case215011848) (by exact @boundg1975) (by decide) {13,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215011848v14 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,14,true,12,LeafCertificates.tail PortBatch.entry215011848.tree 14 true g1975 28 12
    (by exact @PortBatch.case215011848) (by exact @boundg1975) (by decide) {14,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2001p2 : Rule (edge g2001) :=
  labelled_rule g2001 g2004 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @boundg2004) (by exact @boundg3) (by decide) (by decide)

noncomputable def site224619413v3 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,3,false,12,LeafCertificates.tail PortBatch.entry224619413.tree 3 false g2043 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2043) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619413v4 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,4,false,12,LeafCertificates.tail PortBatch.entry224619413.tree 4 false g2043 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2043) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619413v5 : LeafCertificates.Entry :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,5,false,12,LeafCertificates.tail PortBatch.entry224619413.tree 5 false g2043 28 12
    (by exact @PortBatch.case224619413) (by exact @boundg2043) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v11 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,11,true,12,LeafCertificates.tail PortBatch.entry224619416.tree 11 true g2078 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2078) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224619416v12 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,12,true,12,LeafCertificates.tail PortBatch.entry224619416.tree 12 true g2078 28 12
    (by exact @PortBatch.case224619416) (by exact @boundg2078) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v3 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,3,false,12,LeafCertificates.tail PortBatch.entry224681309.tree 3 false g2091 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2091) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v4 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,4,false,12,LeafCertificates.tail PortBatch.entry224681309.tree 4 false g2091 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2091) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681309v5 : LeafCertificates.Entry :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,5,false,12,LeafCertificates.tail PortBatch.entry224681309.tree 5 false g2091 28 12
    (by exact @PortBatch.case224681309) (by exact @boundg2091) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v3 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,3,false,12,LeafCertificates.tail PortBatch.entry224681313.tree 3 false g2115 28 12
    (by exact @PortBatch.case224681313) (by exact @boundg2115) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v4 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,4,false,12,LeafCertificates.tail PortBatch.entry224681313.tree 4 false g2115 28 12
    (by exact @PortBatch.case224681313) (by exact @boundg2115) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v5 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,5,false,12,LeafCertificates.tail PortBatch.entry224681313.tree 5 false g2115 28 12
    (by exact @PortBatch.case224681313) (by exact @boundg2115) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v13 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,13,true,12,LeafCertificates.tail PortBatch.entry224681313.tree 13 true g2078 28 12
    (by exact @PortBatch.case224681313) (by exact @boundg2078) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v14 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,14,true,12,LeafCertificates.tail PortBatch.entry224681313.tree 14 true g2078 28 12
    (by exact @PortBatch.case224681313) (by exact @boundg2078) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site224681313v15 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,15,true,12,LeafCertificates.tail PortBatch.entry224681313.tree 15 true g2078 28 12
    (by exact @PortBatch.case224681313) (by exact @boundg2078) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733016v10 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,10,true,6,LeafCertificates.tail PortBatch.entry303733016.tree 10 true g2148 24 6
    (by exact @PortBatch.case303733016) (by exact @boundg2148) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733016v13 : LeafCertificates.Entry :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,13,false,6,LeafCertificates.tail PortBatch.entry303733016.tree 13 false g2160 24 6
    (by exact @PortBatch.case303733016) (by exact @boundg2160) (by decide) {13,8,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v10 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,10,false,6,LeafCertificates.tail PortBatch.entry303733019.tree 10 false g2148 24 6
    (by exact @PortBatch.case303733019) (by exact @boundg2148) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site303733019v13 : LeafCertificates.Entry :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,13,false,6,LeafCertificates.tail PortBatch.entry303733019.tree 13 false g2184 24 6
    (by exact @PortBatch.case303733019) (by exact @boundg2184) (by decide) {13,8,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site313765118v11 : LeafCertificates.Entry :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,11,false,3,LeafCertificates.tail PortBatch.entry313765118.tree 11 false g2202 20 3
    (by exact @PortBatch.case313765118) (by exact @boundg2202) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2231 : Universal (edge g2231) 20 :=
  combine_pieces g2231 g2232 g2226 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg2232) (by exact @boundg2226) (by decide) (by decide)

theorem boundg2249 : Universal (edge g2249) 17 :=
  combine_pieces g2249 g2250 g1270 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 8 (by exact @boundg2250) (by exact @boundg1270) (by decide) (by decide)

theorem boundg2278 : Universal (edge g2278) 16 :=
  LeafCertificates.relabel g2278 g2250 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg2250) (by decide)

noncomputable def site314131412v12 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,12,true,12,LeafCertificates.tail PortBatch.entry314131412.tree 12 true g2311 28 12
    (by exact @PortBatch.case314131412) (by exact @boundg2311) (by decide) {12,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314131412v13 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,13,true,12,LeafCertificates.tail PortBatch.entry314131412.tree 13 true g2311 28 12
    (by exact @PortBatch.case314131412) (by exact @boundg2311) (by decide) {13,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314131412v14 : LeafCertificates.Entry :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,14,true,12,LeafCertificates.tail PortBatch.entry314131412.tree 14 true g2311 28 12
    (by exact @PortBatch.case314131412) (by exact @boundg2311) (by decide) {14,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2322p0 : Rule (edge g2322) :=
  labelled_rule g2322 g13 g2325 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 16 (by exact @boundg13) (by exact @boundg2325) (by decide) (by decide)

noncomputable def site314892748v12 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,12,true,10,LeafCertificates.tail PortBatch.entry314892748.tree 12 true g2342 26 10
    (by exact @PortBatch.case314892748) (by exact @boundg2342) (by decide) {12,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314892748v13 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,13,true,10,LeafCertificates.tail PortBatch.entry314892748.tree 13 true g2342 26 10
    (by exact @PortBatch.case314892748) (by exact @boundg2342) (by decide) {13,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314892748v14 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,14,true,10,LeafCertificates.tail PortBatch.entry314892748.tree 14 true g2342 26 10
    (by exact @PortBatch.case314892748) (by exact @boundg2342) (by decide) {14,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2351 : Universal (edge g2351) 27 :=
  ScoreSeed.by_scores ([g2351p1, g2351p2] : List (Rule (edge g2351))).get 27 12 15 (by decide) (PortOrder.turn_middle (D:=edge g2351) (E:=edge g2352) (by decide) middle296 (by decide))

noncomputable def site318015378v9 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,9,true,12,LeafCertificates.tail PortBatch.entry318015378.tree 9 true g2375 28 12
    (by exact @PortBatch.case318015378) (by exact @boundg2375) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site318015378v10 : LeafCertificates.Entry :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,10,true,12,LeafCertificates.tail PortBatch.entry318015378.tree 10 true g2375 28 12
    (by exact @PortBatch.case318015378) (by exact @boundg2375) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2381 : Universal (edge g2381) 8 :=
  LeafCertificates.relabel g2381 g1832 ([6, 2, 3, 4, 5, 1, 0]).get true (by decide) (by decide) (by exact @boundg1832) (by decide)

noncomputable def site320019001v11 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,11,true,12,LeafCertificates.tail PortBatch.entry320019001.tree 11 true g2398 28 12
    (by exact @PortBatch.case320019001) (by exact @boundg2398) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019001v12 : LeafCertificates.Entry :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,12,true,12,LeafCertificates.tail PortBatch.entry320019001.tree 12 true g2398 28 12
    (by exact @PortBatch.case320019001) (by exact @boundg2398) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019029v4 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,4,true,12,LeafCertificates.tail PortBatch.entry320019029.tree 4 true g2419 28 12
    (by exact @PortBatch.case320019029) (by exact @boundg2419) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320019029v5 : LeafCertificates.Entry :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,5,true,12,LeafCertificates.tail PortBatch.entry320019029.tree 5 true g2419 28 12
    (by exact @PortBatch.case320019029) (by exact @boundg2419) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2440 : Universal (edge g2440) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2440))).get ([a127] : List (PortOrder.Rule (edge g2440))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2461 : Universal (edge g2461) 28 :=
  PortOrder.by_crossing ([g2461p1] : List (Rule (edge g2461))).get ([a131] : List (PortOrder.Rule (edge g2461))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site320113268v12 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,12,false,3,LeafCertificates.tail PortBatch.entry320113268.tree 12 false g2474 22 3
    (by exact @PortBatch.case320113268) (by exact @boundg2474) (by decide) {12,0,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113304v7 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,7,false,12,LeafCertificates.tail PortBatch.entry320113304.tree 7 false g2486 28 12
    (by exact @PortBatch.case320113304) (by exact @boundg2486) (by decide) {7,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113304v8 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,8,false,12,LeafCertificates.tail PortBatch.entry320113304.tree 8 false g2486 28 12
    (by exact @PortBatch.case320113304) (by exact @boundg2486) (by decide) {8,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2495 : Universal (edge g2495) 28 :=
  LeafCertificates.relabel g2495 g2398 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2398) (by decide)

noncomputable def site320113308v11 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,11,true,11,LeafCertificates.tail PortBatch.entry320113308.tree 11 true g2505 27 11
    (by exact @PortBatch.case320113308) (by exact @boundg2505) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2512 : Universal (edge g2512) 28 :=
  LeafCertificates.relabel g2512 g2419 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg2419) (by decide)

noncomputable def site324186650v4 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,4,false,10,LeafCertificates.tail PortBatch.entry324186650.tree 4 false g2514 26 10
    (by exact @PortBatch.case324186650) (by exact @boundg2514) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
