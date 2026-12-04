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
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x03
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer07x02
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer09x01
import Sumner_PureSitesLayer09x02
import Sumner_PureSitesLayer10x01
import Sumner_PureSitesLayer11x01
import Sumner_PureSitesLayer12x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg419 : Universal (edge g419) 24 :=
  ScoreSeed.by_scores ([g419p2, g419p1, g419p3] : List (Rule (edge g419))).get 24 10 13 (by decide) middle48

theorem boundg478 : Universal (edge g478) 18 :=
  ScoreSeed.by_scores ([g478p0, g478p1, g478p3, g478p4] : List (Rule (edge g478))).get 18 8 9 (by decide) middle60

theorem boundg498 : Universal (edge g498) 23 :=
  ScoreSeed.by_scores ([g498p2, g498p1, g498p3, g498p6] : List (Rule (edge g498))).get 23 8 12 (by decide) middle63

theorem boundg533 : Universal (edge g533) 21 :=
  ScoreSeed.by_scores ([g533p1, g533p2, g533p0, g533p3, g533p8] : List (Rule (edge g533))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge g533) (E:=edge g534) (by decide) middle70 (by decide))

theorem boundg578 : Universal (edge g578) 20 :=
  ScoreSeed.by_scores ([g578p0, g578p1, g578p3, g578p4] : List (Rule (edge g578))).get 20 9 10 (by decide) middle80

def g602p3 : Rule (edge g602) :=
  labelled_rule g602 g605 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg605) (by exact @boundg3) (by decide) (by decide)

def g602p4 : Rule (edge g602) :=
  labelled_rule g602 g3 g620 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg620) (by decide) (by decide)

def g624p3 : Rule (edge g624) :=
  labelled_rule g624 g620 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg620) (by exact @boundg3) (by decide) (by decide)

def g629p3 : Rule (edge g629) :=
  labelled_rule g629 g635 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg635) (by exact @boundg3) (by decide) (by decide)

def g629p6 : Rule (edge g629) :=
  labelled_rule g629 g3 g658 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg658) (by decide) (by decide)

theorem boundg661 : Universal (edge g661) 23 :=
  ScoreSeed.by_scores ([g661p2, g661p1, g661p0, g661p3] : List (Rule (edge g661))).get 23 8 12 (by decide) middle98

def g676p11 : Rule (edge g676) :=
  labelled_rule g676 g3 g680 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg680) (by decide) (by decide)

theorem boundg685 : Universal (edge g685) 23 :=
  ScoreSeed.by_scores ([g685p2, g685p1, g685p0, g685p3] : List (Rule (edge g685))).get 23 8 12 (by decide) (PortOrder.turn_middle (D:=edge g685) (E:=edge g686) (by decide) middle102 (by decide))

def g713p5 : Rule (edge g713) :=
  labelled_rule g713 g3 g719 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg719) (by decide) (by decide)

theorem boundg739 : Universal (edge g739) 21 :=
  ScoreSeed.by_scores ([g739p0, g739p1, g739p3, g739p5] : List (Rule (edge g739))).get 21 9 11 (by decide) middle113

def g747p5 : Rule (edge g747) :=
  labelled_rule g747 g3 g635 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg635) (by decide) (by decide)

def g747p3 : Rule (edge g747) :=
  labelled_rule g747 g749 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg749) (by exact @boundg3) (by decide) (by decide)

theorem boundg786 : Universal (edge g786) 22 :=
  ScoreSeed.by_scores ([g786p1, g786p0, g786p7, g786p4] : List (Rule (edge g786))).get 22 8 11 (by decide) middle122

noncomputable def site028385236v15 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,15,false,7,LeafCertificates.tail PortBatch.entry028385236.tree 15 false g815 23 7
    (by exact @PortBatch.case028385236) (by exact @boundg815) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg844 : Universal (edge g844) 20 :=
  ScoreSeed.by_scores ([g844p0, g844p1, g844p3, g844p5] : List (Rule (edge g844))).get 20 8 10 (by decide) middle131

def g871p3 : Rule (edge g871) :=
  labelled_rule g871 g3 g878 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg878) (by decide) (by decide)

def g921p3 : Rule (edge g921) :=
  labelled_rule g921 g3 g923 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg923) (by decide) (by decide)

def g934p3 : Rule (edge g934) :=
  labelled_rule g934 g3 g936 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg936) (by decide) (by decide)

def g946p3 : Rule (edge g946) :=
  labelled_rule g946 g3 g950 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg3) (by exact @boundg950) (by decide) (by decide)

def g964p2 : Rule (edge g964) :=
  labelled_rule g964 g6 g970 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @boundg6) (by exact @boundg970) (by decide) (by decide)

def g984p3 : Rule (edge g984) :=
  labelled_rule g984 g3 g986 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg986) (by decide) (by decide)

theorem boundg1004 : Universal (edge g1004) 21 :=
  ScoreSeed.by_scores ([g1004p0, g1004p1, g1004p3] : List (Rule (edge g1004))).get 21 7 11 (by decide) (PortOrder.turn_middle (D:=edge g1004) (E:=edge g1005) (by decide) middle163 (by decide))

def g1007p3 : Rule (edge g1007) :=
  labelled_rule g1007 g3 g1010 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg1010) (by decide) (by decide)

theorem boundg1024 : Universal (edge g1024) 22 :=
  ScoreSeed.by_scores ([g1024p0, g1024p1, g1024p2, g1024p3] : List (Rule (edge g1024))).get 22 9 12 (by decide) middle168

noncomputable def site028388366v7 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,7,false,9,LeafCertificates.tail PortBatch.entry028388366.tree 7 false g1052 25 9
    (by exact @PortBatch.case028388366) (by exact @boundg1052) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388366v10 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,10,true,9,LeafCertificates.tail PortBatch.entry028388366.tree 10 true g1065 25 9
    (by exact @PortBatch.case028388366) (by exact @boundg1065) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388366v11 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,11,true,9,LeafCertificates.tail PortBatch.entry028388366.tree 11 true g1065 25 9
    (by exact @PortBatch.case028388366) (by exact @boundg1065) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1081 : Universal (edge g1081) 25 :=
  ScoreSeed.by_scores ([g1081p2, g1081p8] : List (Rule (edge g1081))).get 25 11 14 (by decide) middle175

def g1095p8 : Rule (edge g1095) :=
  labelled_rule g1095 g3 g1099 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1099) (by decide) (by decide)

theorem boundg1113 : Universal (edge g1113) 25 :=
  ScoreSeed.by_scores ([g1113p0, g1113p1, g1113p2, g1113p3] : List (Rule (edge g1113))).get 25 10 14 (by decide) (PortOrder.turn_middle (D:=edge g1113) (E:=edge g1114) (by decide) middle180 (by decide))

theorem boundg1137 : Universal (edge g1137) 25 :=
  ScoreSeed.by_scores ([g1137p2, g1137p7] : List (Rule (edge g1137))).get 25 10 15 (by decide) (PortOrder.turn_middle (D:=edge g1137) (E:=edge g1138) (by decide) middle184 (by decide))

noncomputable def site028388367v11 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,11,false,9,LeafCertificates.tail PortBatch.entry028388367.tree 11 false g1065 25 9
    (by exact @PortBatch.case028388367) (by exact @boundg1065) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388367v12 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,12,false,9,LeafCertificates.tail PortBatch.entry028388367.tree 12 false g1065 25 9
    (by exact @PortBatch.case028388367) (by exact @boundg1065) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388367v13 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,13,false,9,LeafCertificates.tail PortBatch.entry028388367.tree 13 false g1065 25 9
    (by exact @PortBatch.case028388367) (by exact @boundg1065) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1156p8 : Rule (edge g1156) :=
  labelled_rule g1156 g3 g1159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1159) (by decide) (by decide)

theorem boundg1167 : Universal (edge g1167) 15 :=
  combine_pieces g1167 g1168 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    15 4 (by exact @boundg1168) (by exact @boundg6) (by decide) (by decide)

theorem boundg1179 : Universal (edge g1179) 24 :=
  ScoreSeed.by_scores ([g1179p7, g1179p1, g1179p3] : List (Rule (edge g1179))).get 24 11 13 (by decide) (PortOrder.turn_middle (D:=edge g1179) (E:=edge g1180) (by decide) middle193 (by decide))

def g1198p3 : Rule (edge g1198) :=
  labelled_rule g1198 g3 g1168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg3) (by exact @boundg1168) (by decide) (by decide)

def g1205p3 : Rule (edge g1205) :=
  labelled_rule g1205 g3 g1210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg3) (by exact @boundg1210) (by decide) (by decide)

theorem boundg1223 : Universal (edge g1223) 14 :=
  combine_pieces g1223 g1210 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 4 (by exact @boundg1210) (by exact @boundg6) (by decide) (by decide)

theorem boundg1225 : Universal (edge g1225) 24 :=
  by_window ([g1225p7] : List (Rule (edge g1225))).get 24 12 0 (by decide) (by decide)

def g1227p3 : Rule (edge g1227) :=
  labelled_rule g1227 g3 g1233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 24 (by exact @boundg3) (by exact @boundg1233) (by decide) (by decide)

noncomputable def site124415561v4 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,4,true,10,LeafCertificates.tail PortBatch.entry124415561.tree 4 true g1394 26 10
    (by exact @PortBatch.case124415561) (by exact @boundg1394) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415561v5 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,5,true,10,LeafCertificates.tail PortBatch.entry124415561.tree 5 true g1394 26 10
    (by exact @PortBatch.case124415561) (by exact @boundg1394) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1452 : Universal (edge g1452) 26 :=
  combine_pieces g1452 g1453 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg1453) (by exact @boundg13) (by decide) (by decide)

theorem boundg1496 : Universal (edge g1496) 25 :=
  combine_pieces g1496 g1497 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    25 1 (by exact @boundg1497) (by exact @boundg13) (by decide) (by decide)

noncomputable def site125393889v12 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,12,true,4,LeafCertificates.tail PortBatch.entry125393889.tree 12 true g1506 22 4
    (by exact @PortBatch.case125393889) (by exact @boundg1506) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1507 : Universal (edge g1507) 27 :=
  ScoreSeed.by_scores ([g1507p0, g1507p6] : List (Rule (edge g1507))).get 27 13 13 (by decide) middle228

theorem boundg1532 : Universal (edge g1532) 26 :=
  ScoreSeed.by_scores ([g1532p0, g1532p10] : List (Rule (edge g1532))).get 26 12 13 (by decide) (PortOrder.turn_middle (D:=edge g1532) (E:=edge g1533) (by decide) middle231 (by decide))

noncomputable def site125393898v12 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,12,true,3,LeafCertificates.tail PortBatch.entry125393898.tree 12 true g1538 21 3
    (by exact @PortBatch.case125393898) (by exact @boundg1538) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394024v13 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,13,false,9,LeafCertificates.tail PortBatch.entry125394024.tree 13 false g1563 26 9
    (by exact @PortBatch.case125394024) (by exact @boundg1563) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394025v12 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,12,true,4,LeafCertificates.tail PortBatch.entry125394025.tree 12 true g1593 22 4
    (by exact @PortBatch.case125394025) (by exact @boundg1593) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394025v15 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,15,false,11,LeafCertificates.tail PortBatch.entry125394025.tree 15 false g1594 27 11
    (by exact @PortBatch.case125394025) (by exact @boundg1594) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394034v10 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,10,false,10,LeafCertificates.tail PortBatch.entry125394034.tree 10 false g1606 26 10
    (by exact @PortBatch.case125394034) (by exact @boundg1606) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394034v12 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,12,true,3,LeafCertificates.tail PortBatch.entry125394034.tree 12 true g1611 21 3
    (by exact @PortBatch.case125394034) (by exact @boundg1611) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1613 : Universal (edge g1613) 26 :=
  LeafCertificates.relabel g1613 g1606 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1606) (by decide)

noncomputable def site125394296v6 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,6,false,1,LeafCertificates.tail PortBatch.entry125394296.tree 6 false g1619 18 1
    (by exact @PortBatch.case125394296) (by exact @boundg1619) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394296v7 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,7,true,2,LeafCertificates.tail PortBatch.entry125394296.tree 7 true g1625 20 2
    (by exact @PortBatch.case125394296) (by exact @boundg1625) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1642 : Universal (edge g1642) 26 :=
  ScoreSeed.by_scores ([g1642p0, g1642p10] : List (Rule (edge g1642))).get 26 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1642) (E:=edge g1643) (by decide) middle243 (by decide))

theorem boundg1647 : Universal (edge g1647) 18 :=
  LeafCertificates.relabel g1647 g1619 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1619) (by decide)

theorem boundg1648 : Universal (edge g1648) 20 :=
  LeafCertificates.relabel g1648 g1625 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1625) (by decide)

noncomputable def site125394297v7 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,7,true,2,LeafCertificates.tail PortBatch.entry125394297.tree 7 true g1656 20 2
    (by exact @PortBatch.case125394297) (by exact @boundg1656) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394297v11 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,11,false,1,LeafCertificates.tail PortBatch.entry125394297.tree 11 false g1678 18 1
    (by exact @PortBatch.case125394297) (by exact @boundg1678) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394297v15 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,15,false,10,LeafCertificates.tail PortBatch.entry125394297.tree 15 false g1680 26 10
    (by exact @PortBatch.case125394297) (by exact @boundg1680) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1691 : Universal (edge g1691) 20 :=
  LeafCertificates.relabel g1691 g1656 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg1656) (by decide)

noncomputable def site125394306v10 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,10,false,10,LeafCertificates.tail PortBatch.entry125394306.tree 10 false g1692 26 10
    (by exact @PortBatch.case125394306) (by exact @boundg1692) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1699 : Universal (edge g1699) 26 :=
  LeafCertificates.relabel g1699 g1692 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1692) (by decide)

noncomputable def site206679362v2 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,2,false,2,LeafCertificates.tail PortBatch.entry206679362.tree 2 false g1771 19 2
    (by exact @PortBatch.case206679362) (by exact @boundg1771) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206683162v8 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,8,false,6,LeafCertificates.tail PortBatch.entry206683162.tree 8 false g1821 24 6
    (by exact @PortBatch.case206683162) (by exact @boundg1821) (by decide) {8,7,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1830 : Universal (edge g1830) 24 :=
  combine_pieces g1830 g1831 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg1831) (by exact @boundg38) (by decide) (by decide)

noncomputable def site214468140v0 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,0,true,1,LeafCertificates.tail PortBatch.entry214468140.tree 0 true g1835 18 1
    (by exact @PortBatch.case214468140) (by exact @boundg1835) (by decide) {0,1,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1846 : Universal (edge g1846) 27 :=
  ScoreSeed.by_scores ([g1846p1, g1846p0] : List (Rule (edge g1846))).get 27 11 14 (by decide) middle253

theorem boundg1857 : Universal (edge g1857) 18 :=
  combine_pieces g1857 g1858 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @boundg1858) (by exact @boundg69) (by decide) (by decide)

noncomputable def site214468140v8 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,8,false,4,LeafCertificates.tail PortBatch.entry214468140.tree 8 false g1862 22 4
    (by exact @PortBatch.case214468140) (by exact @boundg1862) (by decide) {8,7,9,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1883 : Universal (edge g1883) 22 :=
  combine_pieces g1883 g1884 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    22 2 (by exact @boundg1884) (by exact @boundg24) (by decide) (by decide)

noncomputable def site214468140v14 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,14,false,10,LeafCertificates.tail PortBatch.entry214468140.tree 14 false g1889 26 10
    (by exact @PortBatch.case214468140) (by exact @boundg1889) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site214468140v15 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,15,false,10,LeafCertificates.tail PortBatch.entry214468140.tree 15 false g1889 26 10
    (by exact @PortBatch.case214468140) (by exact @boundg1889) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330812v11 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,11,false,12,LeafCertificates.tail PortBatch.entry215330812.tree 11 false g2001 28 12
    (by exact @PortBatch.case215330812) (by exact @boundg2001) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330812v12 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,12,false,12,LeafCertificates.tail PortBatch.entry215330812.tree 12 false g2001 28 12
    (by exact @PortBatch.case215330812) (by exact @boundg2001) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2247 : Universal (edge g2247) 28 :=
  ScoreSeed.by_scores ([g2247p2, g2247p9] : List (Rule (edge g2247))).get 28 13 16 (by decide) middle283

def g2275p9 : Rule (edge g2275) :=
  labelled_rule g2275 g2277 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg2277) (by exact @boundg3) (by decide) (by decide)

noncomputable def site314892748v4 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,4,false,10,LeafCertificates.tail PortBatch.entry314892748.tree 4 false g2322 26 10
    (by exact @PortBatch.case314892748) (by exact @boundg2322) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314892748v5 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,5,false,10,LeafCertificates.tail PortBatch.entry314892748.tree 5 false g2322 26 10
    (by exact @PortBatch.case314892748) (by exact @boundg2322) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314892748v6 : LeafCertificates.Entry :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,6,false,10,LeafCertificates.tail PortBatch.entry314892748.tree 6 false g2322 26 10
    (by exact @PortBatch.case314892748) (by exact @boundg2322) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2369 : Universal (edge g2369) 24 :=
  LeafCertificates.relabel g2369 g1831 ([2, 1, 0, 12, 7, 8, 9, 10, 11, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg1831) (by decide)

theorem boundg2380 : Universal (edge g2380) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2380))).get ([a115] : List (PortOrder.Rule (edge g2380))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg2528 : Universal (edge g2528) 12 :=
  by_window ([g2528p0, g2528p8, g2528p2] : List (Rule (edge g2528))).get 12 0 5 (by decide) (by decide)

noncomputable def site324186650v13 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,13,true,3,LeafCertificates.tail PortBatch.entry324186650.tree 13 true g2539 20 3
    (by exact @PortBatch.case324186650) (by exact @boundg2539) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2548p2 : Rule (edge g2548) :=
  labelled_rule g2548 g2522 g2549 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg2522) (by exact @boundg2549) (by decide) (by decide)

def g2550p6 : Rule (edge g2550) :=
  labelled_rule g2550 g2522 g2551 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg2522) (by exact @boundg2551) (by decide) (by decide)

def g2550p3 : Rule (edge g2550) :=
  labelled_rule g2550 g3 g2553 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg3) (by exact @boundg2553) (by decide) (by decide)

noncomputable def site324186650v15 : LeafCertificates.Entry :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,15,true,10,LeafCertificates.tail PortBatch.entry324186650.tree 15 true g2555 26 10
    (by exact @PortBatch.case324186650) (by exact @boundg2555) (by decide) {15,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495956v5 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,5,false,2,LeafCertificates.tail PortBatch.entry326495956.tree 5 false g2590 21 2
    (by exact @PortBatch.case326495956) (by exact @boundg2590) (by decide) {5,1,6,7,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495956v6 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,6,true,12,LeafCertificates.tail PortBatch.entry326495956.tree 6 true g2597 28 12
    (by exact @PortBatch.case326495956) (by exact @boundg2597) (by decide) {6,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495956v7 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,7,true,12,LeafCertificates.tail PortBatch.entry326495956.tree 7 true g2597 28 12
    (by exact @PortBatch.case326495956) (by exact @boundg2597) (by decide) {7,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495956v8 : LeafCertificates.Entry :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,8,true,12,LeafCertificates.tail PortBatch.entry326495956.tree 8 true g2597 28 12
    (by exact @PortBatch.case326495956) (by exact @boundg2597) (by decide) {8,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2600 : Universal (edge g2600) 21 :=
  LeafCertificates.relabel g2600 g2590 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2590) (by decide)

theorem boundg2601 : Universal (edge g2601) 28 :=
  LeafCertificates.relabel g2601 g2597 ([1, 0, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg2597) (by decide)

noncomputable def site326495960v6 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,6,true,12,LeafCertificates.tail PortBatch.entry326495960.tree 6 true g2613 28 12
    (by exact @PortBatch.case326495960) (by exact @boundg2613) (by decide) {6,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495960v7 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,7,true,12,LeafCertificates.tail PortBatch.entry326495960.tree 7 true g2613 28 12
    (by exact @PortBatch.case326495960) (by exact @boundg2613) (by decide) {7,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site326495960v8 : LeafCertificates.Entry :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,8,true,12,LeafCertificates.tail PortBatch.entry326495960.tree 8 true g2613 28 12
    (by exact @PortBatch.case326495960) (by exact @boundg2613) (by decide) {8,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site327143148v10 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,10,false,12,LeafCertificates.tail PortBatch.entry327143148.tree 10 false g2631 28 12
    (by exact @PortBatch.case327143148) (by exact @boundg2631) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site327143148v11 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,11,false,12,LeafCertificates.tail PortBatch.entry327143148.tree 11 false g2631 28 12
    (by exact @PortBatch.case327143148) (by exact @boundg2631) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site327143148v12 : LeafCertificates.Entry :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,12,false,12,LeafCertificates.tail PortBatch.entry327143148.tree 12 false g2631 28 12
    (by exact @PortBatch.case327143148) (by exact @boundg2631) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v10 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,10,false,10,LeafCertificates.tail PortBatch.entry329254634.tree 10 false g2656 26 10
    (by exact @PortBatch.case329254634) (by exact @boundg2656) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v11 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,11,false,10,LeafCertificates.tail PortBatch.entry329254634.tree 11 false g2656 26 10
    (by exact @PortBatch.case329254634) (by exact @boundg2656) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v12 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,12,false,10,LeafCertificates.tail PortBatch.entry329254634.tree 12 false g2656 26 10
    (by exact @PortBatch.case329254634) (by exact @boundg2656) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site329254634v13 : LeafCertificates.Entry :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,13,false,10,LeafCertificates.tail PortBatch.entry329254634.tree 13 false g2656 26 10
    (by exact @PortBatch.case329254634) (by exact @boundg2656) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2699 : Universal (edge g2699) 16 :=
  combine_pieces g2699 g2700 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg2700) (by exact @boundg6) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
