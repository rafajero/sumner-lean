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
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x16
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer02x05
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer03x05
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer05x03
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x03
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer07x03
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer08x02
import Sumner_PureSitesLayer09x01
import Sumner_PureSitesLayer10x01
import Sumner_PureSitesLayer11x01
import Sumner_PureSitesLayer11x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g419p3 : Rule (edge g419) :=
  labelled_rule g419 g422 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg422) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028385212v15 : LeafCertificates.Entry :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,15,false,8,LeafCertificates.tail PortBatch.entry028385212.tree 15 false g438 24 8
    (by exact @PortBatch.case028385212) (by exact @boundg438) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g478p4 : Rule (edge g478) :=
  labelled_rule g478 g482 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg482) (by exact @boundg3) (by decide) (by decide)

def g498p3 : Rule (edge g498) :=
  labelled_rule g498 g502 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg502) (by exact @boundg3) (by decide) (by decide)

def g533p3 : Rule (edge g533) :=
  labelled_rule g533 g537 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg537) (by exact @boundg3) (by decide) (by decide)

def g578p3 : Rule (edge g578) :=
  labelled_rule g578 g581 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg581) (by exact @boundg3) (by decide) (by decide)

def g575p5 : Rule (edge g575) :=
  labelled_rule g575 g3 g422 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 21 (by exact @boundg3) (by exact @boundg422) (by decide) (by decide)

theorem boundg605 : Universal (edge g605) 16 :=
  ScoreSeed.by_scores ([g605p0, g605p1, g605p3, g605p4] : List (Rule (edge g605))).get 16 7 8 (by decide) middle86

theorem boundg620 : Universal (edge g620) 16 :=
  ScoreSeed.by_scores ([g620p0, g620p1, g620p2, g620p3] : List (Rule (edge g620))).get 16 7 8 (by decide) middle90

theorem boundg635 : Universal (edge g635) 21 :=
  ScoreSeed.by_scores ([g635p1, g635p2, g635p3, g635p5, g635p8] : List (Rule (edge g635))).get 21 8 11 (by decide) middle93

theorem boundg658 : Universal (edge g658) 22 :=
  ScoreSeed.by_scores ([g658p2, g658p1, g658p3] : List (Rule (edge g658))).get 22 8 12 (by decide) (PortOrder.turn_middle (D:=edge g658) (E:=edge g659) (by decide) middle97 (by decide))

def g661p3 : Rule (edge g661) :=
  labelled_rule g661 g664 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg664) (by exact @boundg3) (by decide) (by decide)

theorem boundg680 : Universal (edge g680) 21 :=
  LeafCertificates.relabel g680 g502 ([0, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 13]).get false (by decide) (by decide) (by exact @boundg502) (by decide)

def g685p3 : Rule (edge g685) :=
  labelled_rule g685 g689 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg689) (by exact @boundg3) (by decide) (by decide)

theorem boundg719 : Universal (edge g719) 20 :=
  ScoreSeed.by_scores ([g719p0, g719p1, g719p5, g719p6] : List (Rule (edge g719))).get 20 8 11 (by decide) middle108

def g739p3 : Rule (edge g739) :=
  labelled_rule g739 g3 g581 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg581) (by decide) (by decide)

def g739p5 : Rule (edge g739) :=
  labelled_rule g739 g742 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg742) (by exact @boundg3) (by decide) (by decide)

theorem boundg749 : Universal (edge g749) 22 :=
  ScoreSeed.by_scores ([g749p0, g749p1, g749p3, g749p4, g749p8] : List (Rule (edge g749))).get 22 9 11 (by decide) middle116

def g786p7 : Rule (edge g786) :=
  labelled_rule g786 g26 g790 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @boundg26) (by exact @boundg790) (by decide) (by decide)

def g786p4 : Rule (edge g786) :=
  labelled_rule g786 g3 g801 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg801) (by decide) (by decide)

theorem boundg815 : Universal (edge g815) 23 :=
  ScoreSeed.by_scores ([g815p2, g815p1, g815p0, g815p3] : List (Rule (edge g815))).get 23 8 11 (by decide) middle127

def g844p3 : Rule (edge g844) :=
  labelled_rule g844 g3 g848 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg848) (by decide) (by decide)

theorem boundg878 : Universal (edge g878) 21 :=
  ScoreSeed.by_scores ([g878p8, g878p1, g878p3, g878p6] : List (Rule (edge g878))).get 21 7 11 (by decide) middle139

theorem boundg923 : Universal (edge g923) 16 :=
  by_window ([g923p0, g923p2] : List (Rule (edge g923))).get 16 0 8 (by decide) (by decide)

theorem boundg936 : Universal (edge g936) 14 :=
  by_window ([g936p0, g936p2] : List (Rule (edge g936))).get 14 0 7 (by decide) (by decide)

theorem boundg950 : Universal (edge g950) 20 :=
  ScoreSeed.by_scores ([g950p8, g950p1, g950p3, g950p6] : List (Rule (edge g950))).get 20 6 10 (by decide) (PortOrder.turn_middle (D:=edge g950) (E:=edge g951) (by decide) middle154 (by decide))

theorem boundg970 : Universal (edge g970) 14 :=
  by_window ([g970p3, g970p5, g970p0] : List (Rule (edge g970))).get 14 0 7 (by decide) (by decide)

theorem boundg986 : Universal (edge g986) 16 :=
  by_window ([g986p0, g986p2] : List (Rule (edge g986))).get 16 0 8 (by decide) (by decide)

def g981p5 : Rule (edge g981) :=
  labelled_rule g981 g996 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg996) (by exact @boundg3) (by decide) (by decide)

def g1004p3 : Rule (edge g1004) :=
  labelled_rule g1004 g3 g996 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg996) (by decide) (by decide)

theorem boundg1010 : Universal (edge g1010) 21 :=
  ScoreSeed.by_scores ([g1010p8, g1010p1, g1010p0, g1010p3, g1010p6] : List (Rule (edge g1010))).get 21 7 10 (by decide) middle165

def g1024p3 : Rule (edge g1024) :=
  labelled_rule g1024 g3 g1031 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg3) (by exact @boundg1031) (by decide) (by decide)

theorem boundg1052 : Universal (edge g1052) 25 :=
  ScoreSeed.by_scores ([g1052p2, g1052p7] : List (Rule (edge g1052))).get 25 11 15 (by decide) (PortOrder.turn_middle (D:=edge g1052) (E:=edge g1053) (by decide) middle172 (by decide))

theorem boundg1065 : Universal (edge g1065) 25 :=
  ScoreSeed.by_scores ([g1065p0, g1065p8, g1065p2] : List (Rule (edge g1065))).get 25 11 14 (by decide) (PortOrder.turn_middle (D:=edge g1065) (E:=edge g1066) (by decide) middle173 (by decide))

def g1081p2 : Rule (edge g1081) :=
  labelled_rule g1081 g1082 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1082) (by exact @boundg3) (by decide) (by decide)

theorem boundg1099 : Universal (edge g1099) 16 :=
  combine_pieces g1099 g1100 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    14 7 (by exact @boundg1100) (by exact @boundg340) (by decide) (by decide)

def g1113p3 : Rule (edge g1113) :=
  labelled_rule g1113 g3 g1122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg1122) (by decide) (by decide)

def g1137p2 : Rule (edge g1137) :=
  labelled_rule g1137 g1139 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1139) (by exact @boundg3) (by decide) (by decide)

theorem boundg1159 : Universal (edge g1159) 16 :=
  combine_pieces g1159 g1100 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    14 7 (by exact @boundg1100) (by exact @boundg407) (by decide) (by decide)

theorem boundg1168 : Universal (edge g1168) 15 :=
  ScoreSeed.by_scores ([g1168p2, g1168p1, g1168p3] : List (Rule (edge g1168))).get 15 6 8 (by decide) (PortOrder.turn_middle (D:=edge g1168) (E:=edge g1169) (by decide) middle191 (by decide))

def g1179p7 : Rule (edge g1179) :=
  labelled_rule g1179 g1181 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg1181) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028388368v7 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,7,false,11,LeafCertificates.tail PortBatch.entry028388368.tree 7 false g1188 27 11
    (by exact @PortBatch.case028388368) (by exact @boundg1188) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1210 : Universal (edge g1210) 14 :=
  ScoreSeed.by_scores ([g1210p2, g1210p1, g1210p3] : List (Rule (edge g1210))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g1210) (E:=edge g1211) (by decide) middle199 (by decide))

def g1225p7 : Rule (edge g1225) :=
  labelled_rule g1225 g1226 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg1226) (by exact @boundg3) (by decide) (by decide)

theorem boundg1233 : Universal (edge g1233) 24 :=
  ScoreSeed.by_scores ([g1233p8, g1233p1, g1233p3] : List (Rule (edge g1233))).get 24 11 13 (by decide) (PortOrder.turn_middle (D:=edge g1233) (E:=edge g1234) (by decide) middle203 (by decide))

noncomputable def site124415561v2 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,2,true,3,LeafCertificates.tail PortBatch.entry124415561.tree 2 true g1379 20 3
    (by exact @PortBatch.case124415561) (by exact @boundg1379) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1394 : Universal (edge g1394) 26 :=
  ScoreSeed.by_scores ([g1394p0, g1394p10] : List (Rule (edge g1394))).get 26 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1394) (E:=edge g1395) (by decide) middle216 (by decide))

theorem boundg1453 : Universal (edge g1453) 26 :=
  by_window ([g1453p9] : List (Rule (edge g1453))).get 26 0 13 (by decide) (by decide)

noncomputable def site125393888v12 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,12,true,4,LeafCertificates.tail PortBatch.entry125393888.tree 12 true g1463 22 4
    (by exact @PortBatch.case125393888) (by exact @boundg1463) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1497 : Universal (edge g1497) 25 :=
  ScoreSeed.by_scores ([g1497p9, g1497p0] : List (Rule (edge g1497))).get 25 11 12 (by decide) middle227

noncomputable def site125393889v10 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,10,false,12,LeafCertificates.tail PortBatch.entry125393889.tree 10 false g1503 28 12
    (by exact @PortBatch.case125393889) (by exact @boundg1503) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1506 : Universal (edge g1506) 22 :=
  LeafCertificates.relabel g1506 g1463 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14]).get false (by decide) (by decide) (by exact @boundg1463) (by decide)

def g1507p6 : Rule (edge g1507) :=
  labelled_rule g1507 g3 g1511 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1511) (by decide) (by decide)

noncomputable def site125393898v7 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,7,true,3,LeafCertificates.tail PortBatch.entry125393898.tree 7 true g1531 21 3
    (by exact @PortBatch.case125393898) (by exact @boundg1531) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1532p10 : Rule (edge g1532) :=
  labelled_rule g1532 g3 g1536 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1536) (by decide) (by decide)

theorem boundg1538 : Universal (edge g1538) 21 :=
  LeafCertificates.relabel g1538 g1531 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1531) (by decide)

noncomputable def site125394024v8 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,8,false,9,LeafCertificates.tail PortBatch.entry125394024.tree 8 false g1553 26 9
    (by exact @PortBatch.case125394024) (by exact @boundg1553) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394024v12 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,12,true,4,LeafCertificates.tail PortBatch.entry125394024.tree 12 true g1562 22 4
    (by exact @PortBatch.case125394024) (by exact @boundg1562) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1563 : Universal (edge g1563) 26 :=
  LeafCertificates.relabel g1563 g1553 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1553) (by decide)

noncomputable def site125394025v8 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,8,false,8,LeafCertificates.tail PortBatch.entry125394025.tree 8 false g1582 25 8
    (by exact @PortBatch.case125394025) (by exact @boundg1582) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394025v10 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,10,false,11,LeafCertificates.tail PortBatch.entry125394025.tree 10 false g1587 27 11
    (by exact @PortBatch.case125394025) (by exact @boundg1587) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1593 : Universal (edge g1593) 22 :=
  LeafCertificates.relabel g1593 g1562 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14]).get false (by decide) (by decide) (by exact @boundg1562) (by decide)

theorem boundg1594 : Universal (edge g1594) 27 :=
  ScoreSeed.by_scores ([g1594p0, g1594p6] : List (Rule (edge g1594))).get 27 13 13 (by decide) middle236

noncomputable def site125394034v7 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,7,true,3,LeafCertificates.tail PortBatch.entry125394034.tree 7 true g1605 21 3
    (by exact @PortBatch.case125394034) (by exact @boundg1605) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1606 : Universal (edge g1606) 26 :=
  ScoreSeed.by_scores ([g1606p0, g1606p10] : List (Rule (edge g1606))).get 26 12 13 (by decide) (PortOrder.turn_middle (D:=edge g1606) (E:=edge g1607) (by decide) middle238 (by decide))

theorem boundg1611 : Universal (edge g1611) 21 :=
  LeafCertificates.relabel g1611 g1605 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1605) (by decide)

theorem boundg1619 : Universal (edge g1619) 18 :=
  combine_pieces g1619 g1620 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @boundg1620) (by exact @boundg14) (by decide) (by decide)

theorem boundg1625 : Universal (edge g1625) 20 :=
  combine_pieces g1625 g1626 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg1626) (by exact @boundg44) (by decide) (by decide)

def g1642p10 : Rule (edge g1642) :=
  labelled_rule g1642 g3 g1645 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1645) (by decide) (by decide)

theorem boundg1656 : Universal (edge g1656) 20 :=
  combine_pieces g1656 g1657 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg1657) (by exact @boundg44) (by decide) (by decide)

theorem boundg1678 : Universal (edge g1678) 18 :=
  combine_pieces g1678 g1620 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @boundg1620) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1680 : Universal (edge g1680) 26 :=
  ScoreSeed.by_scores ([g1680p0, g1680p6] : List (Rule (edge g1680))).get 26 12 13 (by decide) (PortOrder.turn_middle (D:=edge g1680) (E:=edge g1681) (by decide) middle248 (by decide))

theorem boundg1692 : Universal (edge g1692) 26 :=
  ScoreSeed.by_scores ([g1692p0, g1692p10] : List (Rule (edge g1692))).get 26 12 13 (by decide) (PortOrder.turn_middle (D:=edge g1692) (E:=edge g1693) (by decide) middle249 (by decide))

noncomputable def site125432669v12 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,12,true,6,LeafCertificates.tail PortBatch.entry125432669.tree 12 true g1759 24 6
    (by exact @PortBatch.case125432669) (by exact @boundg1759) (by decide) {12,11,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1771 : Universal (edge g1771) 19 :=
  combine_pieces g1771 g1772 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 6 (by exact @boundg1772) (by exact @boundg11) (by decide) (by decide)

noncomputable def site206683162v4 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,4,true,6,LeafCertificates.tail PortBatch.entry206683162.tree 4 true g1813 24 6
    (by exact @PortBatch.case206683162) (by exact @boundg1813) (by decide) {4,3,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1821 : Universal (edge g1821) 24 :=
  combine_pieces g1821 g1822 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1822) (by exact @boundg24) (by decide) (by decide)

theorem boundg1831 : Universal (edge g1831) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1831))).get ([a62] : List (PortOrder.Rule (edge g1831))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg1835 : Universal (edge g1835) 18 :=
  combine_pieces g1835 g1836 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 6 (by exact @boundg1836) (by exact @boundg101) (by decide) (by decide)

def g1846p0 : Rule (edge g1846) :=
  labelled_rule g1846 g1850 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1850) (by exact @boundg3) (by decide) (by decide)

theorem boundg1858 : Universal (edge g1858) 18 :=
  ScoreSeed.by_scores ([g1858p7, g1858p8, g1858p2] : List (Rule (edge g1858))).get 18 8 10 (by decide) middle255

theorem boundg1862 : Universal (edge g1862) 22 :=
  combine_pieces g1862 g1863 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg1863) (by exact @boundg24) (by decide) (by decide)

noncomputable def site214468140v9 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,9,true,10,LeafCertificates.tail PortBatch.entry214468140.tree 9 true g1866 26 10
    (by exact @PortBatch.case214468140) (by exact @boundg1866) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site214468140v10 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,10,true,10,LeafCertificates.tail PortBatch.entry214468140.tree 10 true g1866 26 10
    (by exact @PortBatch.case214468140) (by exact @boundg1866) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site214468140v11 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,11,false,11,LeafCertificates.tail PortBatch.entry214468140.tree 11 false g1872 27 11
    (by exact @PortBatch.case214468140) (by exact @boundg1872) (by decide) {11,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1884 : Universal (edge g1884) 22 :=
  ScoreSeed.by_scores ([g1884p1, g1884p7] : List (Rule (edge g1884))).get 22 10 11 (by decide) middle260

theorem boundg1889 : Universal (edge g1889) 26 :=
  ScoreSeed.by_scores ([g1889p1, g1889p7] : List (Rule (edge g1889))).get 26 10 13 (by decide) middle261

noncomputable def site215011848v10 : LeafCertificates.Entry :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,10,true,2,LeafCertificates.tail PortBatch.entry215011848.tree 10 true g1962 19 2
    (by exact @PortBatch.case215011848) (by exact @boundg1962) (by decide) {10,0,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2001 : Universal (edge g2001) 28 :=
  ScoreSeed.by_scores ([g2001p8, g2001p2] : List (Rule (edge g2001))).get 28 11 14 (by decide) middle273

noncomputable def site313775104v11 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,11,true,2,LeafCertificates.tail PortBatch.entry313775104.tree 11 true g2231 20 2
    (by exact @PortBatch.case313775104) (by exact @boundg2231) (by decide) {11,0,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2247p9 : Rule (edge g2247) :=
  labelled_rule g2247 g3 g2249 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg2249) (by decide) (by decide)

theorem boundg2277 : Universal (edge g2277) 16 :=
  combine_pieces g2277 g2278 g105 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @boundg2278) (by exact @boundg105) (by decide) (by decide)

theorem boundg2322 : Universal (edge g2322) 26 :=
  ScoreSeed.by_scores ([g2322p1, g2322p0, g2322p2] : List (Rule (edge g2322))).get 26 11 15 (by decide) (PortOrder.turn_middle (D:=edge g2322) (E:=edge g2323) (by decide) middle290 (by decide))

noncomputable def site314892748v15 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,15,false,11,LeafCertificates.tail PortBatch.entry314892748.tree 15 false g2351 27 11
    (by exact @PortBatch.case314892748) (by exact @boundg2351) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a115 : PortOrder.Rule (edge g2380) :=
  PortOrder.labelled g2380 (PortOrder.four 0 7 4 0) (PortOrder.four 0 8 4 0) (PortOrder.four 0 8 11 0)
    (PortOrder.forests g3 g2381 g69 g3) (PortOrder.four_bounds g3 g2381 g69 g3 (by exact @boundg3) (by exact @boundg2381) (by exact @boundg69) (by exact @boundg3))
    a115roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g2380.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g2381 g69 g3) p)) (a115roles e.1) (a115roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site320113264v4 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,4,false,12,LeafCertificates.tail PortBatch.entry320113264.tree 4 false g2440 28 12
    (by exact @PortBatch.case320113264) (by exact @boundg2440) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113264v5 : LeafCertificates.Entry :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,5,false,12,LeafCertificates.tail PortBatch.entry320113264.tree 5 false g2440 28 12
    (by exact @PortBatch.case320113264) (by exact @boundg2440) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113268v4 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,4,false,12,LeafCertificates.tail PortBatch.entry320113268.tree 4 false g2461 28 12
    (by exact @PortBatch.case320113268) (by exact @boundg2461) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113268v5 : LeafCertificates.Entry :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,5,false,12,LeafCertificates.tail PortBatch.entry320113268.tree 5 false g2461 28 12
    (by exact @PortBatch.case320113268) (by exact @boundg2461) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113304v13 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,13,true,12,LeafCertificates.tail PortBatch.entry320113304.tree 13 true g2495 28 12
    (by exact @PortBatch.case320113304) (by exact @boundg2495) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113304v14 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,14,true,12,LeafCertificates.tail PortBatch.entry320113304.tree 14 true g2495 28 12
    (by exact @PortBatch.case320113304) (by exact @boundg2495) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113304v15 : LeafCertificates.Entry :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,15,true,12,LeafCertificates.tail PortBatch.entry320113304.tree 15 true g2495 28 12
    (by exact @PortBatch.case320113304) (by exact @boundg2495) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113308v13 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,13,true,12,LeafCertificates.tail PortBatch.entry320113308.tree 13 true g2512 28 12
    (by exact @PortBatch.case320113308) (by exact @boundg2512) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113308v14 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,14,true,12,LeafCertificates.tail PortBatch.entry320113308.tree 14 true g2512 28 12
    (by exact @PortBatch.case320113308) (by exact @boundg2512) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site320113308v15 : LeafCertificates.Entry :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,15,true,12,LeafCertificates.tail PortBatch.entry320113308.tree 15 true g2512 28 12
    (by exact @PortBatch.case320113308) (by exact @boundg2512) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2528p8 : Rule (edge g2528) :=
  labelled_rule g2528 g3 g2530 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg2530) (by decide) (by decide)

noncomputable def site324186650v9 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,9,false,10,LeafCertificates.tail PortBatch.entry324186650.tree 9 false g2536 26 10
    (by exact @PortBatch.case324186650) (by exact @boundg2536) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2539 : Universal (edge g2539) 20 :=
  combine_pieces g2539 g2540 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    20 2 (by exact @boundg2540) (by exact @boundg38) (by decide) (by decide)

theorem boundg2549 : Universal (edge g2549) 12 :=
  by_window ([g2549p2, g2549p5] : List (Rule (edge g2549))).get 12 0 4 (by decide) (by decide)

theorem boundg2551 : Universal (edge g2551) 10 :=
  by_window ([g2551p2, g2551p3, g2551p0] : List (Rule (edge g2551))).get 10 0 4 (by decide) (by decide)

theorem boundg2553 : Universal (edge g2553) 16 :=
  by_window ([g2553p5, g2553p10, g2553p0] : List (Rule (edge g2553))).get 16 0 8 (by decide) (by decide)

theorem boundg2555 : Universal (edge g2555) 26 :=
  by_window ([g2555p2, g2555p4] : List (Rule (edge g2555))).get 26 0 13 (by decide) (by decide)

theorem boundg2590 : Universal (edge g2590) 21 :=
  combine_pieces g2590 g2591 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 3 (by exact @boundg2591) (by exact @boundg26) (by decide) (by decide)

theorem boundg2597 : Universal (edge g2597) 28 :=
  LeafCertificates.relabel g2597 g2461 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2461) (by decide)

theorem boundg2613 : Universal (edge g2613) 28 :=
  LeafCertificates.relabel g2613 g2440 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @boundg2440) (by decide)

noncomputable def site327143148v3 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,3,true,12,LeafCertificates.tail PortBatch.entry327143148.tree 3 true g2625 28 12
    (by exact @PortBatch.case327143148) (by exact @boundg2625) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site327143148v4 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,4,true,12,LeafCertificates.tail PortBatch.entry327143148.tree 4 true g2625 28 12
    (by exact @PortBatch.case327143148) (by exact @boundg2625) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site327143148v5 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,5,true,12,LeafCertificates.tail PortBatch.entry327143148.tree 5 true g2625 28 12
    (by exact @PortBatch.case327143148) (by exact @boundg2625) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2631 : Universal (edge g2631) 28 :=
  LeafCertificates.relabel g2631 g2625 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2625) (by decide)

theorem boundg2656 : Universal (edge g2656) 26 :=
  ScoreSeed.by_scores ([g2656p1, g2656p2, g2656p0] : List (Rule (edge g2656))).get 26 11 13 (by decide) middle306

theorem boundg2700 : Universal (edge g2700) 16 :=
  by_window ([g2700p0, g2700p2] : List (Rule (edge g2700))).get 16 8 0 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
