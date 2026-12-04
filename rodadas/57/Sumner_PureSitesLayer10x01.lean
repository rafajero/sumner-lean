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
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x02
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer07x02
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer09x01
import Sumner_PureSitesLayer09x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g422p3 : Rule (edge g422) :=
  labelled_rule g422 g426 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg426) (by exact @boundg3) (by decide) (by decide)

def g438p3 : Rule (edge g438) :=
  labelled_rule g438 g443 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg443) (by exact @boundg3) (by decide) (by decide)

def g482p3 : Rule (edge g482) :=
  labelled_rule g482 g3 g484 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg484) (by decide) (by decide)

def g502p3 : Rule (edge g502) :=
  labelled_rule g502 g506 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg506) (by exact @boundg3) (by decide) (by decide)

theorem boundg527 : Universal (edge g527) 22 :=
  ScoreSeed.by_scores ([g527p2, g527p1, g527p3] : List (Rule (edge g527))).get 22 8 12 (by decide) middle68

def g537p3 : Rule (edge g537) :=
  labelled_rule g537 g547 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg547) (by exact @boundg3) (by decide) (by decide)

def g533p8 : Rule (edge g533) :=
  labelled_rule g533 g24 g559 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inr (.inl 10)]).get
    2 12 (by exact @boundg24) (by exact @boundg559) (by decide) (by decide)

def g581p4 : Rule (edge g581) :=
  labelled_rule g581 g584 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg584) (by exact @boundg3) (by decide) (by decide)

def g578p4 : Rule (edge g578) :=
  labelled_rule g578 g3 g426 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg426) (by decide) (by decide)

theorem boundg608 : Universal (edge g608) 14 :=
  ScoreSeed.by_scores ([g608p0, g608p1, g608p2, g608p3] : List (Rule (edge g608))).get 14 6 7 (by decide) middle87

theorem boundg617 : Universal (edge g617) 14 :=
  ScoreSeed.by_scores ([g617p0, g617p1, g617p3, g617p4] : List (Rule (edge g617))).get 14 6 7 (by decide) middle89

theorem boundg638 : Universal (edge g638) 19 :=
  ScoreSeed.by_scores ([g638p0, g638p1, g638p3, g638p4, g638p7] : List (Rule (edge g638))).get 19 8 9 (by decide) middle94

theorem boundg654 : Universal (edge g654) 20 :=
  ScoreSeed.by_scores ([g654p1, g654p2, g654p7, g654p3] : List (Rule (edge g654))).get 20 8 10 (by decide) middle96

def g664p3 : Rule (edge g664) :=
  labelled_rule g664 g668 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg668) (by exact @boundg3) (by decide) (by decide)

def g689p3 : Rule (edge g689) :=
  labelled_rule g689 g696 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg696) (by exact @boundg3) (by decide) (by decide)

theorem boundg722 : Universal (edge g722) 18 :=
  ScoreSeed.by_scores ([g722p0, g722p1, g722p2, g722p5] : List (Rule (edge g722))).get 18 7 10 (by decide) (PortOrder.turn_middle (D:=edge g722) (E:=edge g723) (by decide) middle109 (by decide))

def g742p3 : Rule (edge g742) :=
  labelled_rule g742 g3 g584 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg584) (by decide) (by decide)

theorem boundg752 : Universal (edge g752) 19 :=
  ScoreSeed.by_scores ([g752p0, g752p1, g752p7, g752p3, g752p5] : List (Rule (edge g752))).get 19 7 9 (by decide) middle117

def g749p8 : Rule (edge g749) :=
  labelled_rule g749 g26 g766 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 12 (by exact @boundg26) (by exact @boundg766) (by decide) (by decide)

noncomputable def site028385229v15 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,15,false,6,LeafCertificates.tail PortBatch.entry028385229.tree 15 false g768 22 6
    (by exact @PortBatch.case028385229) (by exact @boundg768) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg791 : Universal (edge g791) 12 :=
  by_window ([g791p0, g791p2, g791p4] : List (Rule (edge g791))).get 12 0 6 (by decide) (by decide)

def g801p4 : Rule (edge g801) :=
  labelled_rule g801 g3 g805 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg805) (by decide) (by decide)

def g801p6 : Rule (edge g801) :=
  labelled_rule g801 g26 g810 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 11 (by exact @boundg26) (by exact @boundg810) (by decide) (by decide)

theorem boundg819 : Universal (edge g819) 22 :=
  by_window ([g819p8, g819p0] : List (Rule (edge g819))).get 22 0 11 (by decide) (by decide)

def g848p3 : Rule (edge g848) :=
  labelled_rule g848 g3 g851 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg3) (by exact @boundg851) (by decide) (by decide)

theorem boundg882 : Universal (edge g882) 19 :=
  ScoreSeed.by_scores ([g882p7, g882p1, g882p3, g882p5] : List (Rule (edge g882))).get 19 7 10 (by decide) middle140

theorem boundg900 : Universal (edge g900) 20 :=
  ScoreSeed.by_scores ([g900p7, g900p1, g900p3] : List (Rule (edge g900))).get 20 6 10 (by decide) middle146

theorem boundg925 : Universal (edge g925) 14 :=
  by_window ([g925p0, g925p6] : List (Rule (edge g925))).get 14 0 7 (by decide) (by decide)

theorem boundg938 : Universal (edge g938) 12 :=
  ScoreSeed.by_scores ([g938p0, g938p2, g938p5] : List (Rule (edge g938))).get 12 3 6 (by decide) middle152

theorem boundg954 : Universal (edge g954) 18 :=
  ScoreSeed.by_scores ([g954p7, g954p1, g954p3, g954p5] : List (Rule (edge g954))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge g954) (E:=edge g955) (by decide) middle155 (by decide))

theorem boundg988 : Universal (edge g988) 14 :=
  by_window ([g988p0, g988p5] : List (Rule (edge g988))).get 14 0 7 (by decide) (by decide)

def g996p3 : Rule (edge g996) :=
  labelled_rule g996 g3 g999 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg999) (by decide) (by decide)

theorem boundg1014 : Universal (edge g1014) 19 :=
  ScoreSeed.by_scores ([g1014p7, g1014p1, g1014p0, g1014p3] : List (Rule (edge g1014))).get 19 5 9 (by decide) middle166

def g1031p6 : Rule (edge g1031) :=
  labelled_rule g1031 g1045 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 2 (by exact @boundg1045) (by exact @boundg24) (by decide) (by decide)

theorem boundg1054 : Universal (edge g1054) 14 :=
  combine_pieces g1054 g1055 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg1055) (by exact @boundg6) (by decide) (by decide)

theorem boundg1071 : Universal (edge g1071) 15 :=
  combine_pieces g1071 g1072 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg1072) (by exact @boundg6) (by decide) (by decide)

theorem boundg1083 : Universal (edge g1083) 14 :=
  ScoreSeed.by_scores ([g1083p0, g1083p3, g1083p5] : List (Rule (edge g1083))).get 14 6 8 (by decide) middle176

def g1100p3 : Rule (edge g1100) :=
  labelled_rule g1100 g3 g1104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg3) (by exact @boundg1104) (by decide) (by decide)

def g1122p3 : Rule (edge g1122) :=
  labelled_rule g1122 g3 g1128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg1128) (by decide) (by decide)

theorem boundg1140 : Universal (edge g1140) 15 :=
  ScoreSeed.by_scores ([g1140p3, g1140p2, g1140p4] : List (Rule (edge g1140))).get 15 7 9 (by decide) (PortOrder.turn_middle (D:=edge g1140) (E:=edge g1141) (by decide) middle185 (by decide))

theorem boundg1172 : Universal (edge g1172) 13 :=
  ScoreSeed.by_scores ([g1172p0, g1172p1, g1172p2, g1172p3] : List (Rule (edge g1172))).get 13 6 7 (by decide) (PortOrder.turn_middle (D:=edge g1172) (E:=edge g1173) (by decide) middle192 (by decide))

theorem boundg1183 : Universal (edge g1183) 22 :=
  by_window ([g1183p0, g1183p2] : List (Rule (edge g1183))).get 22 11 0 (by decide) (by decide)

def g1188p2 : Rule (edge g1188) :=
  labelled_rule g1188 g1190 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1190) (by exact @boundg3) (by decide) (by decide)

theorem boundg1214 : Universal (edge g1214) 12 :=
  ScoreSeed.by_scores ([g1214p0, g1214p1, g1214p3] : List (Rule (edge g1214))).get 12 5 6 (by decide) (PortOrder.turn_middle (D:=edge g1214) (E:=edge g1215) (by decide) middle200 (by decide))

theorem boundg1238 : Universal (edge g1238) 22 :=
  ScoreSeed.by_scores ([g1238p7, g1238p1, g1238p3] : List (Rule (edge g1238))).get 22 10 12 (by decide) (PortOrder.turn_middle (D:=edge g1238) (E:=edge g1239) (by decide) middle204 (by decide))

noncomputable def site124415525v1 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,1,false,3,LeafCertificates.tail PortBatch.entry124415525.tree 1 false g1284 20 3
    (by exact @PortBatch.case124415525) (by exact @boundg1284) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415525v2 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,2,true,5,LeafCertificates.tail PortBatch.entry124415525.tree 2 true g1289 22 5
    (by exact @PortBatch.case124415525) (by exact @boundg1289) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415525v11 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,11,false,2,LeafCertificates.tail PortBatch.entry124415525.tree 11 false g1310 20 2
    (by exact @PortBatch.case124415525) (by exact @boundg1310) (by decide) {11,0,12,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415525v12 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,12,true,6,LeafCertificates.tail PortBatch.entry124415525.tree 12 true g1313 24 6
    (by exact @PortBatch.case124415525) (by exact @boundg1313) (by decide) {12,11,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v2 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,2,true,5,LeafCertificates.tail PortBatch.entry124415537.tree 2 true g1334 22 5
    (by exact @PortBatch.case124415537) (by exact @boundg1334) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v13 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,13,false,12,LeafCertificates.tail PortBatch.entry124415537.tree 13 false g1358 28 12
    (by exact @PortBatch.case124415537) (by exact @boundg1358) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v14 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,14,false,12,LeafCertificates.tail PortBatch.entry124415537.tree 14 false g1358 28 12
    (by exact @PortBatch.case124415537) (by exact @boundg1358) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1361 : Universal (edge g1361) 28 :=
  ScoreSeed.by_scores ([g1361p0, g1361p1] : List (Rule (edge g1361))).get 28 12 15 (by decide) middle212

noncomputable def site124415561v1 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,1,false,1,LeafCertificates.tail PortBatch.entry124415561.tree 1 false g1369 18 1
    (by exact @PortBatch.case124415561) (by exact @boundg1369) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1380 : Universal (edge g1380) 20 :=
  ScoreSeed.by_scores ([g1380p0, g1380p7] : List (Rule (edge g1380))).get 20 9 10 (by decide) (PortOrder.turn_middle (D:=edge g1380) (E:=edge g1381) (by decide) middle214 (by decide))

theorem boundg1387 : Universal (edge g1387) 22 :=
  combine_pieces g1387 g1388 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg1388) (by exact @boundg24) (by decide) (by decide)

theorem boundg1399 : Universal (edge g1399) 16 :=
  combine_pieces g1399 g1400 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 4 (by exact @boundg1400) (by exact @boundg1288) (by decide) (by decide)

theorem boundg1403 : Universal (edge g1403) 27 :=
  ScoreSeed.by_scores ([g1403p0, g1403p1] : List (Rule (edge g1403))).get 27 13 16 (by decide) (PortOrder.turn_middle (D:=edge g1403) (E:=edge g1404) (by decide) middle217 (by decide))

theorem boundg1413 : Universal (edge g1413) 19 :=
  combine_pieces g1413 g1414 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    19 4 (by exact @boundg1414) (by exact @boundg1288) (by decide) (by decide)

noncomputable def site124415561v12 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,12,true,4,LeafCertificates.tail PortBatch.entry124415561.tree 12 true g1417 22 4
    (by exact @PortBatch.case124415561) (by exact @boundg1417) (by decide) {12,11,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1423 : Universal (edge g1423) 26 :=
  ScoreSeed.by_scores ([g1423p0, g1423p1] : List (Rule (edge g1423))).get 26 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1423) (E:=edge g1424) (by decide) middle221 (by decide))

noncomputable def site125393888v6 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,6,false,3,LeafCertificates.tail PortBatch.entry125393888.tree 6 false g1445 20 3
    (by exact @PortBatch.case125393888) (by exact @boundg1445) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1448 : Universal (edge g1448) 22 :=
  combine_pieces g1448 g1449 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg1449) (by exact @boundg44) (by decide) (by decide)

theorem boundg1454 : Universal (edge g1454) 13 :=
  combine_pieces g1454 g1455 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg1455) (by exact @boundg14) (by decide) (by decide)

theorem boundg1462 : Universal (edge g1462) 20 :=
  LeafCertificates.relabel g1462 g1445 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1445) (by decide)

noncomputable def site125393889v2 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,2,false,4,LeafCertificates.tail PortBatch.entry125393889.tree 2 false g1469 21 4
    (by exact @PortBatch.case125393889) (by exact @boundg1469) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1476 : Universal (edge g1476) 22 :=
  combine_pieces g1476 g1477 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg1477) (by exact @boundg24) (by decide) (by decide)

theorem boundg1486 : Universal (edge g1486) 28 :=
  by_window ([g1486p0] : List (Rule (edge g1486))).get 28 14 0 (by decide) (by decide)

noncomputable def site125393889v6 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,6,false,0,LeafCertificates.tail PortBatch.entry125393889.tree 6 false g1488 16 0
    (by exact @PortBatch.case125393889) (by exact @boundg1488) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1492 : Universal (edge g1492) 21 :=
  combine_pieces g1492 g1493 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 3 (by exact @boundg1493) (by exact @boundg44) (by decide) (by decide)

theorem boundg1498 : Universal (edge g1498) 13 :=
  combine_pieces g1498 g1455 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg1455) (by exact @boundg1103) (by decide) (by decide)

def g1503p0 : Rule (edge g1503) :=
  labelled_rule g1503 g1504 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1504) (by exact @boundg3) (by decide) (by decide)

noncomputable def site125393889v11 : LeafCertificates.Entry :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,11,false,3,LeafCertificates.tail PortBatch.entry125393889.tree 11 false g1505 20 3
    (by exact @PortBatch.case125393889) (by exact @boundg1505) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1512 : Universal (edge g1512) 14 :=
  by_window ([g1512p0, g1512p1] : List (Rule (edge g1512))).get 14 6 0 (by decide) (by decide)

noncomputable def site125393898v2 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,2,false,3,LeafCertificates.tail PortBatch.entry125393898.tree 2 false g1517 20 3
    (by exact @PortBatch.case125393898) (by exact @boundg1517) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1522 : Universal (edge g1522) 22 :=
  combine_pieces g1522 g1523 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg1523) (by exact @boundg24) (by decide) (by decide)

theorem boundg1527 : Universal (edge g1527) 28 :=
  by_window ([g1527p0] : List (Rule (edge g1527))).get 28 14 0 (by decide) (by decide)

noncomputable def site125393898v6 : LeafCertificates.Entry :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,6,false,0,LeafCertificates.tail PortBatch.entry125393898.tree 6 false g1530 16 0
    (by exact @PortBatch.case125393898) (by exact @boundg1530) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1537 : Universal (edge g1537) 16 :=
  LeafCertificates.relabel g1537 g1530 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1530) (by decide)

noncomputable def site125394024v4 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,4,true,12,LeafCertificates.tail PortBatch.entry125394024.tree 4 true g1543 28 12
    (by exact @PortBatch.case125394024) (by exact @boundg1543) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394024v5 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,5,true,12,LeafCertificates.tail PortBatch.entry125394024.tree 5 true g1543 28 12
    (by exact @PortBatch.case125394024) (by exact @boundg1543) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1549 : Universal (edge g1549) 22 :=
  combine_pieces g1549 g1550 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg1550) (by exact @boundg44) (by decide) (by decide)

theorem boundg1554 : Universal (edge g1554) 26 :=
  by_window ([g1554p9] : List (Rule (edge g1554))).get 26 0 13 (by decide) (by decide)

noncomputable def site125394024v10 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,10,false,12,LeafCertificates.tail PortBatch.entry125394024.tree 10 false g1559 28 12
    (by exact @PortBatch.case125394024) (by exact @boundg1559) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394024v11 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,11,false,3,LeafCertificates.tail PortBatch.entry125394024.tree 11 false g1561 20 3
    (by exact @PortBatch.case125394024) (by exact @boundg1561) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1565 : Universal (edge g1565) 28 :=
  LeafCertificates.relabel g1565 g1559 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1559) (by decide)

noncomputable def site125394025v4 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,4,true,11,LeafCertificates.tail PortBatch.entry125394025.tree 4 true g1568 27 11
    (by exact @PortBatch.case125394025) (by exact @boundg1568) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394025v5 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,5,true,11,LeafCertificates.tail PortBatch.entry125394025.tree 5 true g1568 27 11
    (by exact @PortBatch.case125394025) (by exact @boundg1568) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1578 : Universal (edge g1578) 21 :=
  combine_pieces g1578 g1579 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 3 (by exact @boundg1579) (by exact @boundg44) (by decide) (by decide)

theorem boundg1583 : Universal (edge g1583) 25 :=
  ScoreSeed.by_scores ([g1583p9, g1583p0] : List (Rule (edge g1583))).get 25 11 12 (by decide) middle234

def g1587p0 : Rule (edge g1587) :=
  labelled_rule g1587 g1589 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1589) (by exact @boundg3) (by decide) (by decide)

theorem boundg1597 : Universal (edge g1597) 14 :=
  combine_pieces g1597 g1598 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg1598) (by exact @boundg14) (by decide) (by decide)

noncomputable def site125394034v4 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,4,true,11,LeafCertificates.tail PortBatch.entry125394034.tree 4 true g1600 27 11
    (by exact @PortBatch.case125394034) (by exact @boundg1600) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394034v5 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,5,true,11,LeafCertificates.tail PortBatch.entry125394034.tree 5 true g1600 27 11
    (by exact @PortBatch.case125394034) (by exact @boundg1600) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1609 : Universal (edge g1609) 14 :=
  combine_pieces g1609 g1598 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 4 (by exact @boundg1598) (by exact @boundg1103) (by decide) (by decide)

noncomputable def site125394034v11 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,11,false,0,LeafCertificates.tail PortBatch.entry125394034.tree 11 false g1610 16 0
    (by exact @PortBatch.case125394034) (by exact @boundg1610) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394296v4 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,4,false,12,LeafCertificates.tail PortBatch.entry125394296.tree 4 false g1616 28 12
    (by exact @PortBatch.case125394296) (by exact @boundg1616) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394296v5 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,5,false,12,LeafCertificates.tail PortBatch.entry125394296.tree 5 false g1616 28 12
    (by exact @PortBatch.case125394296) (by exact @boundg1616) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1620p7 : Rule (edge g1620) :=
  labelled_rule g1620 g1623 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg1623) (by exact @boundg3) (by decide) (by decide)

def g1626p7 : Rule (edge g1626) :=
  labelled_rule g1626 g3 g1629 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1629) (by decide) (by decide)

noncomputable def site125394296v8 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,8,false,7,LeafCertificates.tail PortBatch.entry125394296.tree 8 false g1630 24 7
    (by exact @PortBatch.case125394296) (by exact @boundg1630) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1646 : Universal (edge g1646) 16 :=
  LeafCertificates.relabel g1646 g1400 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg1400) (by decide)

theorem boundg1649 : Universal (edge g1649) 24 :=
  LeafCertificates.relabel g1649 g1630 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1630) (by decide)

noncomputable def site125394296v14 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,14,true,11,LeafCertificates.tail PortBatch.entry125394296.tree 14 true g1650 27 11
    (by exact @PortBatch.case125394296) (by exact @boundg1650) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1657p7 : Rule (edge g1657) :=
  labelled_rule g1657 g3 g1661 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1661) (by decide) (by decide)

noncomputable def site125394297v8 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,8,false,7,LeafCertificates.tail PortBatch.entry125394297.tree 8 false g1662 24 7
    (by exact @PortBatch.case125394297) (by exact @boundg1662) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1673 : Universal (edge g1673) 26 :=
  ScoreSeed.by_scores ([g1673p0, g1673p6] : List (Rule (edge g1673))).get 26 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1673) (E:=edge g1674) (by decide) middle247 (by decide))

noncomputable def site125394297v14 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,14,false,11,LeafCertificates.tail PortBatch.entry125394297.tree 14 false g1650 27 11
    (by exact @PortBatch.case125394297) (by exact @boundg1650) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1684 : Universal (edge g1684) 14 :=
  combine_pieces g1684 g1685 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg1685) (by exact @boundg14) (by decide) (by decide)

theorem boundg1695 : Universal (edge g1695) 14 :=
  combine_pieces g1695 g1685 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @boundg1685) (by exact @boundg1103) (by decide) (by decide)

noncomputable def site125432633v12 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,12,true,6,LeafCertificates.tail PortBatch.entry125432633.tree 12 true g1724 24 6
    (by exact @PortBatch.case125432633) (by exact @boundg1724) (by decide) {12,11,13,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432669v2 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,2,true,4,LeafCertificates.tail PortBatch.entry125432669.tree 2 true g1736 21 4
    (by exact @PortBatch.case125432669) (by exact @boundg1736) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432669v3 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,3,false,5,LeafCertificates.tail PortBatch.entry125432669.tree 3 false g1742 23 5
    (by exact @PortBatch.case125432669) (by exact @boundg1742) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432669v11 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,11,false,1,LeafCertificates.tail PortBatch.entry125432669.tree 11 false g1756 19 1
    (by exact @PortBatch.case125432669) (by exact @boundg1756) (by decide) {11,0,12,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1760 : Universal (edge g1760) 24 :=
  ScoreSeed.by_scores ([g1760p0, g1760p1] : List (Rule (edge g1760))).get 24 11 13 (by decide) middle250

def g1772p2 : Rule (edge g1772) :=
  labelled_rule g1772 g3 g1773 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1773) (by decide) (by decide)

noncomputable def site206679362v3 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,3,true,4,LeafCertificates.tail PortBatch.entry206679362.tree 3 true g1775 21 4
    (by exact @PortBatch.case206679362) (by exact @boundg1775) (by decide) {3,2,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1790 : Universal (edge g1790) 24 :=
  combine_pieces g1790 g1791 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1791) (by exact @boundg24) (by decide) (by decide)

theorem boundg1814 : Universal (edge g1814) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1814))).get ([a59] : List (PortOrder.Rule (edge g1814))).get 24 12 (by decide) (by decide) (by decide)

noncomputable def site206683162v5 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,5,false,12,LeafCertificates.tail PortBatch.entry206683162.tree 5 false g1816 28 12
    (by exact @PortBatch.case206683162) (by exact @boundg1816) (by decide) {5,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206683162v6 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,6,false,12,LeafCertificates.tail PortBatch.entry206683162.tree 6 false g1816 28 12
    (by exact @PortBatch.case206683162) (by exact @boundg1816) (by decide) {6,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a60 : PortOrder.Rule (edge g1822) :=
  PortOrder.labelled g1822 (PortOrder.four 0 7 4 0) (PortOrder.four 0 8 4 0) (PortOrder.four 0 8 11 0)
    (PortOrder.forests g3 g1823 g193 g3) (PortOrder.four_bounds g3 g1823 g193 g3 (by exact @boundg3) (by exact @boundg1823) (by exact @boundg193) (by exact @boundg3))
    a60roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1822.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1823 g193 g3) p)) (a60roles e.1) (a60roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def site206683162v9 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,9,true,12,LeafCertificates.tail PortBatch.entry206683162.tree 9 true g1824 28 12
    (by exact @PortBatch.case206683162) (by exact @boundg1824) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206683162v10 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,10,true,12,LeafCertificates.tail PortBatch.entry206683162.tree 10 true g1824 28 12
    (by exact @PortBatch.case206683162) (by exact @boundg1824) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1832 : Universal (edge g1832) 8 :=
  LeafCertificates.relabel g1832 g1823 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @boundg1823) (by decide)

def g1836p7 : Rule (edge g1836) :=
  labelled_rule g1836 g3 g1839 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg1839) (by decide) (by decide)

noncomputable def site214468140v1 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,1,false,0,LeafCertificates.tail PortBatch.entry214468140.tree 1 false g1843 17 0
    (by exact @PortBatch.case214468140) (by exact @boundg1843) (by decide) {1,0,2,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1851 : Universal (edge g1851) 16 :=
  ScoreSeed.by_scores ([g1851p5, g1851p6] : List (Rule (edge g1851))).get 16 7 8 (by decide) middle254

theorem boundg1861 : Universal (edge g1861) 11 :=
  LeafCertificates.relabel g1861 g1839 ([6, 0, 1, 2, 3, 4, 5, 9, 7, 8]).get false (by decide) (by decide) (by exact @boundg1839) (by decide)

def g1863p0 : Rule (edge g1863) :=
  labelled_rule g1863 g1865 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg1865) (by exact @boundg3) (by decide) (by decide)

def g1866p1 : Rule (edge g1866) :=
  labelled_rule g1866 g3 g1867 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg1867) (by decide) (by decide)

def g1872p1 : Rule (edge g1872) :=
  labelled_rule g1872 g3 g1876 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1876) (by decide) (by decide)

theorem boundg1887 : Universal (edge g1887) 12 :=
  combine_pieces g1887 g1888 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7]).get
    11 4 (by exact @boundg1888) (by exact @boundg69) (by decide) (by decide)

theorem boundg1890 : Universal (edge g1890) 14 :=
  combine_pieces g1890 g1265 g1891 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg1265) (by exact @boundg1891) (by decide) (by decide)

theorem boundg1923 : Universal (edge g1923) 20 :=
  combine_pieces g1923 g1924 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inl 10]).get
    20 6 (by exact @boundg1924) (by exact @boundg253) (by decide) (by decide)

theorem boundg1963 : Universal (edge g1963) 19 :=
  PortOrder.by_crossing ([g1963p2] : List (Rule (edge g1963))).get ([a69] : List (PortOrder.Rule (edge g1963))).get 19 9 (by decide) (by decide) (by decide)

theorem boundg1968 : Universal (edge g1968) 21 :=
  combine_pieces g1968 g1969 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inl 11]).get
    21 3 (by exact @boundg1969) (by exact @boundg26) (by decide) (by decide)

theorem boundg1975 : Universal (edge g1975) 28 :=
  ScoreSeed.by_scores ([g1975p1, g1975p2] : List (Rule (edge g1975))).get 28 13 15 (by decide) middle271

noncomputable def site215330812v4 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,4,true,12,LeafCertificates.tail PortBatch.entry215330812.tree 4 true g1990 28 12
    (by exact @PortBatch.case215330812) (by exact @boundg1990) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330812v5 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,5,true,12,LeafCertificates.tail PortBatch.entry215330812.tree 5 true g1990 28 12
    (by exact @PortBatch.case215330812) (by exact @boundg1990) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330812v6 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,6,true,12,LeafCertificates.tail PortBatch.entry215330812.tree 6 true g1990 28 12
    (by exact @PortBatch.case215330812) (by exact @boundg1990) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2004 : Universal (edge g2004) 17 :=
  combine_pieces g2004 g2005 g253 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 6 (by exact @boundg2005) (by exact @boundg253) (by decide) (by decide)

noncomputable def site215330812v13 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,13,true,6,LeafCertificates.tail PortBatch.entry215330812.tree 13 true g2008 24 6
    (by exact @PortBatch.case215330812) (by exact @boundg2008) (by decide) {13,8,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330815v4 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,4,true,12,LeafCertificates.tail PortBatch.entry215330815.tree 4 true g2021 28 12
    (by exact @PortBatch.case215330815) (by exact @boundg2021) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330815v5 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,5,true,12,LeafCertificates.tail PortBatch.entry215330815.tree 5 true g2021 28 12
    (by exact @PortBatch.case215330815) (by exact @boundg2021) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330815v6 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,6,true,12,LeafCertificates.tail PortBatch.entry215330815.tree 6 true g2021 28 12
    (by exact @PortBatch.case215330815) (by exact @boundg2021) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site215330815v13 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,13,true,6,LeafCertificates.tail PortBatch.entry215330815.tree 13 true g2032 24 6
    (by exact @PortBatch.case215330815) (by exact @boundg2032) (by decide) {13,8,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2043 : Universal (edge g2043) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2043))).get ([a79] : List (PortOrder.Rule (edge g2043))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2078 : Universal (edge g2078) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2078))).get ([a87] : List (PortOrder.Rule (edge g2078))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site224619416v13 : LeafCertificates.Entry :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,13,false,6,LeafCertificates.tail PortBatch.entry224619416.tree 13 false g2081 24 6
    (by exact @PortBatch.case224619416) (by exact @boundg2081) (by decide) {13,0,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2091 : Universal (edge g2091) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g2091))).get ([a90] : List (PortOrder.Rule (edge g2091))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg2115 : Universal (edge g2115) 28 :=
  PortOrder.by_crossing ([g2115p1] : List (Rule (edge g2115))).get ([a95] : List (PortOrder.Rule (edge g2115))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site224681313v12 : LeafCertificates.Entry :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,12,false,3,LeafCertificates.tail PortBatch.entry224681313.tree 12 false g2128 22 3
    (by exact @PortBatch.case224681313) (by exact @boundg2128) (by decide) {12,0,13,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg2148 : Universal (edge g2148) 24 :=
  combine_pieces g2148 g2149 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg2149) (by exact @boundg24) (by decide) (by decide)

theorem boundg2160 : Universal (edge g2160) 24 :=
  combine_pieces g2160 g2161 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg2161) (by exact @boundg24) (by decide) (by decide)

theorem boundg2184 : Universal (edge g2184) 24 :=
  combine_pieces g2184 g2185 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg2185) (by exact @boundg24) (by decide) (by decide)

theorem boundg2202 : Universal (edge g2202) 20 :=
  combine_pieces g2202 g2203 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg2203) (by exact @boundg14) (by decide) (by decide)

theorem boundg2232 : Universal (edge g2232) 20 :=
  LeafCertificates.relabel g2232 g2203 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg2203) (by decide)

noncomputable def site313775104v14 : LeafCertificates.Entry :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,14,false,9,LeafCertificates.tail PortBatch.entry313775104.tree 14 false g2237 26 9
    (by exact @PortBatch.case313775104) (by exact @boundg2237) (by decide) {14,11,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site314065084v3 : LeafCertificates.Entry :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,3,false,3,LeafCertificates.tail PortBatch.entry314065084.tree 3 false g2245 22 3
    (by exact @PortBatch.case314065084) (by exact @boundg2245) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
