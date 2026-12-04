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
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x02
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer08x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg426 : Universal (edge g426) 18 :=
  ScoreSeed.by_scores ([g426p0, g426p1, g426p2, g426p3] : List (Rule (edge g426))).get 18 8 9 (by decide) middle50

theorem boundg443 : Universal (edge g443) 22 :=
  ScoreSeed.by_scores ([g443p2, g443p1, g443p3] : List (Rule (edge g443))).get 22 8 12 (by decide) (PortOrder.turn_middle (D:=edge g443) (E:=edge g444) (by decide) middle53 (by decide))

theorem boundg484 : Universal (edge g484) 14 :=
  by_window ([g484p0, g484p2, g484p4] : List (Rule (edge g484))).get 14 0 7 (by decide) (by decide)

theorem boundg506 : Universal (edge g506) 18 :=
  ScoreSeed.by_scores ([g506p0, g506p1, g506p3, g506p4, g506p7] : List (Rule (edge g506))).get 18 7 9 (by decide) (PortOrder.turn_middle (D:=edge g506) (E:=edge g507) (by decide) middle65 (by decide))

def g502p5 : Rule (edge g502) :=
  labelled_rule g502 g3 g521 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg521) (by decide) (by decide)

def g527p3 : Rule (edge g527) :=
  labelled_rule g527 g521 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg521) (by exact @boundg3) (by decide) (by decide)

theorem boundg547 : Universal (edge g547) 17 :=
  ScoreSeed.by_scores ([g547p0, g547p5, g547p6, g547p4] : List (Rule (edge g547))).get 17 7 8 (by decide) middle73

theorem boundg559 : Universal (edge g559) 12 :=
  combine_pieces g559 g560 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    12 2 (by exact @boundg560) (by exact @boundg24) (by decide) (by decide)

theorem boundg584 : Universal (edge g584) 16 :=
  ScoreSeed.by_scores ([g584p0, g584p1, g584p3, g584p4] : List (Rule (edge g584))).get 16 7 8 (by decide) middle82

def g608p3 : Rule (edge g608) :=
  labelled_rule g608 g611 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg611) (by exact @boundg3) (by decide) (by decide)

def g617p3 : Rule (edge g617) :=
  labelled_rule g617 g3 g611 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg611) (by decide) (by decide)

def g638p4 : Rule (edge g638) :=
  labelled_rule g638 g3 g648 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg648) (by decide) (by decide)

def g654p3 : Rule (edge g654) :=
  labelled_rule g654 g648 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg648) (by exact @boundg3) (by decide) (by decide)

theorem boundg668 : Universal (edge g668) 19 :=
  ScoreSeed.by_scores ([g668p0, g668p1, g668p7, g668p3] : List (Rule (edge g668))).get 19 8 9 (by decide) middle100

theorem boundg696 : Universal (edge g696) 19 :=
  ScoreSeed.by_scores ([g696p7, g696p1, g696p0, g696p5] : List (Rule (edge g696))).get 19 7 9 (by decide) middle104

def g713p2 : Rule (edge g713) :=
  labelled_rule g713 g24 g718 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 12 (by exact @boundg24) (by exact @boundg718) (by decide) (by decide)

def g722p2 : Rule (edge g722) :=
  labelled_rule g722 g3 g718 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg718) (by decide) (by decide)

def g752p7 : Rule (edge g752) :=
  labelled_rule g752 g26 g755 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 10 (by exact @boundg26) (by exact @boundg755) (by decide) (by decide)

def g752p5 : Rule (edge g752) :=
  labelled_rule g752 g757 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg757) (by exact @boundg3) (by decide) (by decide)

theorem boundg766 : Universal (edge g766) 12 :=
  combine_pieces g766 g767 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8]).get
    12 1 (by exact @boundg767) (by exact @boundg13) (by decide) (by decide)

theorem boundg768 : Universal (edge g768) 22 :=
  ScoreSeed.by_scores ([g768p2, g768p1, g768p0, g768p7] : List (Rule (edge g768))).get 22 7 11 (by decide) middle119

def g791p4 : Rule (edge g791) :=
  labelled_rule g791 g3 g794 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg3) (by exact @boundg794) (by decide) (by decide)

theorem boundg805 : Universal (edge g805) 17 :=
  ScoreSeed.by_scores ([g805p4, g805p0, g805p5, g805p1, g805p2] : List (Rule (edge g805))).get 17 7 8 (by decide) middle126

theorem boundg810 : Universal (edge g810) 11 :=
  combine_pieces g810 g794 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7]).get
    11 1 (by exact @boundg794) (by exact @boundg13) (by decide) (by decide)

def g819p8 : Rule (edge g819) :=
  labelled_rule g819 g26 g820 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 11 (by exact @boundg26) (by exact @boundg820) (by decide) (by decide)

theorem boundg851 : Universal (edge g851) 15 :=
  ScoreSeed.by_scores ([g851p0, g851p4, g851p2] : List (Rule (edge g851))).get 15 4 7 (by decide) middle133

def g882p7 : Rule (edge g882) :=
  labelled_rule g882 g13 g883 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg13) (by exact @boundg883) (by decide) (by decide)

def g882p3 : Rule (edge g882) :=
  labelled_rule g882 g3 g885 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg885) (by decide) (by decide)

def g882p5 : Rule (edge g882) :=
  labelled_rule g882 g898 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg898) (by exact @boundg3) (by decide) (by decide)

def g900p3 : Rule (edge g900) :=
  labelled_rule g900 g3 g898 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg898) (by decide) (by decide)

def g925p6 : Rule (edge g925) :=
  labelled_rule g925 g3 g927 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg927) (by decide) (by decide)

def g938p5 : Rule (edge g938) :=
  labelled_rule g938 g3 g941 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg941) (by decide) (by decide)

def g954p7 : Rule (edge g954) :=
  labelled_rule g954 g24 g956 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9)]).get
    2 10 (by exact @boundg24) (by exact @boundg956) (by decide) (by decide)

def g988p5 : Rule (edge g988) :=
  labelled_rule g988 g3 g990 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg990) (by decide) (by decide)

theorem boundg999 : Universal (edge g999) 16 :=
  by_window ([g999p0, g999p3] : List (Rule (edge g999))).get 16 0 8 (by decide) (by decide)

def g1014p3 : Rule (edge g1014) :=
  labelled_rule g1014 g3 g757 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg757) (by decide) (by decide)

theorem boundg1045 : Universal (edge g1045) 10 :=
  combine_pieces g1045 g1046 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    10 2 (by exact @boundg1046) (by exact @boundg24) (by decide) (by decide)

theorem boundg1055 : Universal (edge g1055) 14 :=
  by_window ([g1055p3, g1055p8] : List (Rule (edge g1055))).get 14 7 0 (by decide) (by decide)

theorem boundg1072 : Universal (edge g1072) 15 :=
  ScoreSeed.by_scores ([g1072p0, g1072p3, g1072p5] : List (Rule (edge g1072))).get 15 7 8 (by decide) middle174

def g1083p5 : Rule (edge g1083) :=
  labelled_rule g1083 g1087 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg1087) (by exact @boundg3) (by decide) (by decide)

theorem boundg1104 : Universal (edge g1104) 12 :=
  by_window ([g1104p1, g1104p3] : List (Rule (edge g1104))).get 12 0 6 (by decide) (by decide)

theorem boundg1128 : Universal (edge g1128) 20 :=
  ScoreSeed.by_scores ([g1128p0, g1128p1, g1128p2, g1128p3] : List (Rule (edge g1128))).get 20 9 12 (by decide) (PortOrder.turn_middle (D:=edge g1128) (E:=edge g1129) (by decide) middle182 (by decide))

def g1140p4 : Rule (edge g1140) :=
  labelled_rule g1140 g1144 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg1144) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028388368v2 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,2,true,0,LeafCertificates.tail PortBatch.entry028388368.tree 2 true g1161 18 0
    (by exact @PortBatch.case028388368) (by exact @boundg1161) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1172p3 : Rule (edge g1172) :=
  labelled_rule g1172 g3 g1046 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg1046) (by decide) (by decide)

def g1183p2 : Rule (edge g1183) :=
  labelled_rule g1183 g1187 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg1187) (by exact @boundg3) (by decide) (by decide)

theorem boundg1190 : Universal (edge g1190) 16 :=
  combine_pieces g1190 g1191 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg1191) (by exact @boundg6) (by decide) (by decide)

def g1214p3 : Rule (edge g1214) :=
  labelled_rule g1214 g3 g1217 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg3) (by exact @boundg1217) (by decide) (by decide)

def g1238p3 : Rule (edge g1238) :=
  labelled_rule g1238 g3 g1243 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 20 (by exact @boundg3) (by exact @boundg1243) (by decide) (by decide)

theorem boundg1284 : Universal (edge g1284) 20 :=
  combine_pieces g1284 g1285 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg1285) (by exact @boundg11) (by decide) (by decide)

theorem boundg1289 : Universal (edge g1289) 22 :=
  combine_pieces g1289 g1290 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg1290) (by exact @boundg52) (by decide) (by decide)

noncomputable def site124415525v3 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,3,false,6,LeafCertificates.tail PortBatch.entry124415525.tree 3 false g1294 24 6
    (by exact @PortBatch.case124415525) (by exact @boundg1294) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1310 : Universal (edge g1310) 20 :=
  combine_pieces g1310 g1311 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg1311) (by exact @boundg1288) (by decide) (by decide)

theorem boundg1313 : Universal (edge g1313) 24 :=
  combine_pieces g1313 g1314 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inl 12]).get
    24 2 (by exact @boundg1314) (by exact @boundg24) (by decide) (by decide)

noncomputable def site124415525v15 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,15,true,12,LeafCertificates.tail PortBatch.entry124415525.tree 15 true g1321 28 12
    (by exact @PortBatch.case124415525) (by exact @boundg1321) (by decide) {15,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v1 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,1,false,3,LeafCertificates.tail PortBatch.entry124415537.tree 1 false g1329 20 3
    (by exact @PortBatch.case124415537) (by exact @boundg1329) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1334 : Universal (edge g1334) 22 :=
  combine_pieces g1334 g1335 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg1335) (by exact @boundg52) (by decide) (by decide)

noncomputable def site124415537v3 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,3,false,6,LeafCertificates.tail PortBatch.entry124415537.tree 3 false g1338 24 6
    (by exact @PortBatch.case124415537) (by exact @boundg1338) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v4 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,4,true,12,LeafCertificates.tail PortBatch.entry124415537.tree 4 true g1342 28 12
    (by exact @PortBatch.case124415537) (by exact @boundg1342) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v5 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,5,true,12,LeafCertificates.tail PortBatch.entry124415537.tree 5 true g1342 28 12
    (by exact @PortBatch.case124415537) (by exact @boundg1342) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v9 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,9,true,12,LeafCertificates.tail PortBatch.entry124415537.tree 9 true g1347 28 12
    (by exact @PortBatch.case124415537) (by exact @boundg1347) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v10 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,10,true,12,LeafCertificates.tail PortBatch.entry124415537.tree 10 true g1347 28 12
    (by exact @PortBatch.case124415537) (by exact @boundg1347) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415537v11 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,11,false,2,LeafCertificates.tail PortBatch.entry124415537.tree 11 false g1351 20 2
    (by exact @PortBatch.case124415537) (by exact @boundg1351) (by decide) {11,0,12,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1358 : Universal (edge g1358) 28 :=
  by_window ([g1358p0] : List (Rule (edge g1358))).get 28 14 0 (by decide) (by decide)

def g1361p1 : Rule (edge g1361) :=
  labelled_rule g1361 g3 g1364 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1364) (by decide) (by decide)

theorem boundg1369 : Universal (edge g1369) 18 :=
  combine_pieces g1369 g1370 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg1370) (by exact @boundg11) (by decide) (by decide)

def g1380p7 : Rule (edge g1380) :=
  labelled_rule g1380 g3 g1384 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1384) (by decide) (by decide)

theorem boundg1388 : Universal (edge g1388) 22 :=
  ScoreSeed.by_scores ([g1388p0, g1388p8] : List (Rule (edge g1388))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge g1388) (E:=edge g1389) (by decide) middle215 (by decide))

theorem boundg1400 : Universal (edge g1400) 16 :=
  by_window ([g1400p3, g1400p5] : List (Rule (edge g1400))).get 16 0 8 (by decide) (by decide)

def g1403p1 : Rule (edge g1403) :=
  labelled_rule g1403 g3 g1408 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg1408) (by decide) (by decide)

theorem boundg1414 : Universal (edge g1414) 19 :=
  ScoreSeed.by_scores ([g1414p3, g1414p0] : List (Rule (edge g1414))).get 19 8 9 (by decide) middle219

theorem boundg1417 : Universal (edge g1417) 22 :=
  combine_pieces g1417 g1418 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inl 12]).get
    22 2 (by exact @boundg1418) (by exact @boundg24) (by decide) (by decide)

def g1423p1 : Rule (edge g1423) :=
  labelled_rule g1423 g3 g1427 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1427) (by decide) (by decide)

noncomputable def site124415561v15 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,15,true,11,LeafCertificates.tail PortBatch.entry124415561.tree 15 true g1431 27 11
    (by exact @PortBatch.case124415561) (by exact @boundg1431) (by decide) {15,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1445 : Universal (edge g1445) 20 :=
  combine_pieces g1445 g1446 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg1446) (by exact @boundg14) (by decide) (by decide)

theorem boundg1449 : Universal (edge g1449) 22 :=
  by_window ([g1449p7] : List (Rule (edge g1449))).get 22 0 11 (by decide) (by decide)

theorem boundg1455 : Universal (edge g1455) 12 :=
  by_window ([g1455p3, g1455p1] : List (Rule (edge g1455))).get 12 6 0 (by decide) (by decide)

theorem boundg1469 : Universal (edge g1469) 21 :=
  combine_pieces g1469 g1470 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 4 (by exact @boundg1470) (by exact @boundg92) (by decide) (by decide)

theorem boundg1477 : Universal (edge g1477) 22 :=
  ScoreSeed.by_scores ([g1477p0, g1477p3] : List (Rule (edge g1477))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge g1477) (E:=edge g1478) (by decide) middle224 (by decide))

def g1486p0 : Rule (edge g1486) :=
  labelled_rule g1486 g1487 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1487) (by exact @boundg3) (by decide) (by decide)

theorem boundg1488 : Universal (edge g1488) 16 :=
  combine_pieces g1488 g1489 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg1489) (by exact @boundg14) (by decide) (by decide)

theorem boundg1493 : Universal (edge g1493) 21 :=
  ScoreSeed.by_scores ([g1493p7, g1493p0] : List (Rule (edge g1493))).get 21 9 10 (by decide) middle226

theorem boundg1504 : Universal (edge g1504) 14 :=
  LeafCertificates.relabel g1504 g1487 ([7, 6, 5, 4, 8, 3, 2, 1, 0, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg1487) (by decide)

theorem boundg1505 : Universal (edge g1505) 20 :=
  combine_pieces g1505 g1446 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg1446) (by exact @boundg1103) (by decide) (by decide)

def g1507p0 : Rule (edge g1507) :=
  labelled_rule g1507 g1508 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1508) (by exact @boundg3) (by decide) (by decide)

def g1512p0 : Rule (edge g1512) :=
  labelled_rule g1512 g1513 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1513) (by exact @boundg3) (by decide) (by decide)

theorem boundg1517 : Universal (edge g1517) 20 :=
  combine_pieces g1517 g1518 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @boundg1518) (by exact @boundg92) (by decide) (by decide)

theorem boundg1523 : Universal (edge g1523) 22 :=
  ScoreSeed.by_scores ([g1523p0, g1523p3] : List (Rule (edge g1523))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge g1523) (E:=edge g1524) (by decide) middle230 (by decide))

def g1527p0 : Rule (edge g1527) :=
  labelled_rule g1527 g1528 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1528) (by exact @boundg3) (by decide) (by decide)

theorem boundg1530 : Universal (edge g1530) 16 :=
  combine_pieces g1530 g1489 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg1489) (by exact @boundg1103) (by decide) (by decide)

def g1532p0 : Rule (edge g1532) :=
  labelled_rule g1532 g1534 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1534) (by exact @boundg3) (by decide) (by decide)

theorem boundg1543 : Universal (edge g1543) 28 :=
  by_window ([g1543p0] : List (Rule (edge g1543))).get 28 14 0 (by decide) (by decide)

noncomputable def site125394024v6 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,6,false,3,LeafCertificates.tail PortBatch.entry125394024.tree 6 false g1546 20 3
    (by exact @PortBatch.case125394024) (by exact @boundg1546) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1550 : Universal (edge g1550) 22 :=
  by_window ([g1550p7] : List (Rule (edge g1550))).get 22 0 11 (by decide) (by decide)

def g1554p9 : Rule (edge g1554) :=
  labelled_rule g1554 g3 g1555 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg1555) (by decide) (by decide)

theorem boundg1559 : Universal (edge g1559) 28 :=
  by_window ([g1559p0] : List (Rule (edge g1559))).get 28 14 0 (by decide) (by decide)

theorem boundg1561 : Universal (edge g1561) 20 :=
  LeafCertificates.relabel g1561 g1546 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1546) (by decide)

noncomputable def site125394024v14 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,14,true,12,LeafCertificates.tail PortBatch.entry125394024.tree 14 true g1564 28 12
    (by exact @PortBatch.case125394024) (by exact @boundg1564) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1568 : Universal (edge g1568) 27 :=
  ScoreSeed.by_scores ([g1568p0, g1568p5] : List (Rule (edge g1568))).get 27 13 15 (by decide) (PortOrder.turn_middle (D:=edge g1568) (E:=edge g1569) (by decide) middle232 (by decide))

noncomputable def site125394025v6 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,6,false,0,LeafCertificates.tail PortBatch.entry125394025.tree 6 false g1575 16 0
    (by exact @PortBatch.case125394025) (by exact @boundg1575) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1579 : Universal (edge g1579) 21 :=
  ScoreSeed.by_scores ([g1579p7, g1579p0] : List (Rule (edge g1579))).get 21 9 10 (by decide) middle233

def g1583p9 : Rule (edge g1583) :=
  labelled_rule g1583 g3 g1584 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg1584) (by decide) (by decide)

theorem boundg1589 : Universal (edge g1589) 14 :=
  combine_pieces g1589 g1346 g1590 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    7 9 (by exact @boundg1346) (by exact @boundg1590) (by decide) (by decide)

def g1587p6 : Rule (edge g1587) :=
  labelled_rule g1587 g3 g1591 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1591) (by decide) (by decide)

noncomputable def site125394025v11 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,11,false,3,LeafCertificates.tail PortBatch.entry125394025.tree 11 false g1592 20 3
    (by exact @PortBatch.case125394025) (by exact @boundg1592) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394025v14 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,14,false,12,LeafCertificates.tail PortBatch.entry125394025.tree 14 false g1564 28 12
    (by exact @PortBatch.case125394025) (by exact @boundg1564) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1594p0 : Rule (edge g1594) :=
  labelled_rule g1594 g1595 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1595) (by exact @boundg3) (by decide) (by decide)

theorem boundg1598 : Universal (edge g1598) 14 :=
  by_window ([g1598p0, g1598p1] : List (Rule (edge g1598))).get 14 6 0 (by decide) (by decide)

theorem boundg1600 : Universal (edge g1600) 27 :=
  ScoreSeed.by_scores ([g1600p0, g1600p5] : List (Rule (edge g1600))).get 27 13 15 (by decide) (PortOrder.turn_middle (D:=edge g1600) (E:=edge g1601) (by decide) middle237 (by decide))

noncomputable def site125394034v6 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,6,false,0,LeafCertificates.tail PortBatch.entry125394034.tree 6 false g1604 16 0
    (by exact @PortBatch.case125394034) (by exact @boundg1604) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1606p0 : Rule (edge g1606) :=
  labelled_rule g1606 g1608 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1608) (by exact @boundg3) (by decide) (by decide)

theorem boundg1610 : Universal (edge g1610) 16 :=
  LeafCertificates.relabel g1610 g1604 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1604) (by decide)

noncomputable def site125394034v14 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,14,false,12,LeafCertificates.tail PortBatch.entry125394034.tree 14 false g1612 28 12
    (by exact @PortBatch.case125394034) (by exact @boundg1612) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1616 : Universal (edge g1616) 28 :=
  by_window ([g1616p0] : List (Rule (edge g1616))).get 28 14 0 (by decide) (by decide)

theorem boundg1623 : Universal (edge g1623) 10 :=
  combine_pieces g1623 g1624 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    9 3 (by exact @boundg1624) (by exact @boundg44) (by decide) (by decide)

theorem boundg1629 : Universal (edge g1629) 11 :=
  combine_pieces g1629 g1624 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg1624) (by exact @boundg14) (by decide) (by decide)

theorem boundg1630 : Universal (edge g1630) 24 :=
  combine_pieces g1630 g1631 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 1 (by exact @boundg1631) (by exact @boundg13) (by decide) (by decide)

noncomputable def site125394296v9 : LeafCertificates.Entry :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,9,true,11,LeafCertificates.tail PortBatch.entry125394296.tree 9 true g1638 27 11
    (by exact @PortBatch.case125394296) (by exact @boundg1638) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1650 : Universal (edge g1650) 27 :=
  LeafCertificates.relabel g1650 g1638 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1638) (by decide)

noncomputable def site125394297v4 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,4,false,11,LeafCertificates.tail PortBatch.entry125394297.tree 4 false g1653 27 11
    (by exact @PortBatch.case125394297) (by exact @boundg1653) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394297v5 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,5,false,11,LeafCertificates.tail PortBatch.entry125394297.tree 5 false g1653 27 11
    (by exact @PortBatch.case125394297) (by exact @boundg1653) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1661 : Universal (edge g1661) 11 :=
  combine_pieces g1661 g1624 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg1624) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1662 : Universal (edge g1662) 24 :=
  combine_pieces g1662 g1663 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 1 (by exact @boundg1663) (by exact @boundg13) (by decide) (by decide)

def g1673p0 : Rule (edge g1673) :=
  labelled_rule g1673 g1675 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1675) (by exact @boundg3) (by decide) (by decide)

def g1680p0 : Rule (edge g1680) :=
  labelled_rule g1680 g1682 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1682) (by exact @boundg3) (by decide) (by decide)

theorem boundg1685 : Universal (edge g1685) 13 :=
  by_window ([g1685p6, g1685p1, g1685p2] : List (Rule (edge g1685))).get 13 0 5 (by decide) (by decide)

noncomputable def site125394306v4 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,4,false,11,LeafCertificates.tail PortBatch.entry125394306.tree 4 false g1689 27 11
    (by exact @PortBatch.case125394306) (by exact @boundg1689) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394306v5 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,5,false,11,LeafCertificates.tail PortBatch.entry125394306.tree 5 false g1689 27 11
    (by exact @PortBatch.case125394306) (by exact @boundg1689) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1692p0 : Rule (edge g1692) :=
  labelled_rule g1692 g1694 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1694) (by exact @boundg3) (by decide) (by decide)

noncomputable def site125432633v3 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,3,false,6,LeafCertificates.tail PortBatch.entry125432633.tree 3 false g1708 24 6
    (by exact @PortBatch.case125432633) (by exact @boundg1708) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1724 : Universal (edge g1724) 24 :=
  combine_pieces g1724 g1725 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inl 12]).get
    24 2 (by exact @boundg1725) (by exact @boundg24) (by decide) (by decide)

noncomputable def site125432633v13 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,13,false,12,LeafCertificates.tail PortBatch.entry125432633.tree 13 false g1727 28 12
    (by exact @PortBatch.case125432633) (by exact @boundg1727) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432633v14 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,14,false,12,LeafCertificates.tail PortBatch.entry125432633.tree 14 false g1727 28 12
    (by exact @PortBatch.case125432633) (by exact @boundg1727) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1736 : Universal (edge g1736) 21 :=
  combine_pieces g1736 g1737 g52 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 4 (by exact @boundg1737) (by exact @boundg52) (by decide) (by decide)

theorem boundg1742 : Universal (edge g1742) 23 :=
  combine_pieces g1742 g1743 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    23 2 (by exact @boundg1743) (by exact @boundg24) (by decide) (by decide)

theorem boundg1756 : Universal (edge g1756) 19 :=
  combine_pieces g1756 g1757 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    19 4 (by exact @boundg1757) (by exact @boundg1288) (by decide) (by decide)

def g1760p0 : Rule (edge g1760) :=
  labelled_rule g1760 g1761 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg1761) (by exact @boundg3) (by decide) (by decide)

noncomputable def site125432669v13 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,13,false,12,LeafCertificates.tail PortBatch.entry125432669.tree 13 false g1765 28 12
    (by exact @PortBatch.case125432669) (by exact @boundg1765) (by decide) {13,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432669v14 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,14,false,12,LeafCertificates.tail PortBatch.entry125432669.tree 14 false g1765 28 12
    (by exact @PortBatch.case125432669) (by exact @boundg1765) (by decide) {14,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1773 : Universal (edge g1773) 10 :=
  combine_pieces g1773 g1774 g1288 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg1774) (by exact @boundg1288) (by decide) (by decide)

theorem boundg1775 : Universal (edge g1775) 21 :=
  combine_pieces g1775 g1776 g52 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 4 (by exact @boundg1776) (by exact @boundg52) (by decide) (by decide)

noncomputable def site206679362v4 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,4,false,5,LeafCertificates.tail PortBatch.entry206679362.tree 4 false g1780 23 5
    (by exact @PortBatch.case206679362) (by exact @boundg1780) (by decide) {4,3,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206679362v7 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,7,false,1,LeafCertificates.tail PortBatch.entry206679362.tree 7 false g1787 19 1
    (by exact @PortBatch.case206679362) (by exact @boundg1787) (by decide) {7,1,8,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1791 : Universal (edge g1791) 24 :=
  ScoreSeed.by_scores ([g1791p1, g1791p2] : List (Rule (edge g1791))).get 24 11 13 (by decide) middle251

noncomputable def site206679362v9 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,9,false,12,LeafCertificates.tail PortBatch.entry206679362.tree 9 false g1794 28 12
    (by exact @PortBatch.case206679362) (by exact @boundg1794) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206679362v10 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,10,false,12,LeafCertificates.tail PortBatch.entry206679362.tree 10 false g1794 28 12
    (by exact @PortBatch.case206679362) (by exact @boundg1794) (by decide) {10,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def a59 : PortOrder.Rule (edge g1814) :=
  PortOrder.labelled g1814 (PortOrder.four 0 7 4 0) (PortOrder.four 0 8 4 0) (PortOrder.four 0 8 11 0)
    (PortOrder.forests g3 g1815 g193 g3) (PortOrder.four_bounds g3 g1815 g193 g3 (by exact @boundg3) (by exact @boundg1815) (by exact @boundg193) (by exact @boundg3))
    a59roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1814.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1815 g193 g3) p)) (a59roles e.1) (a59roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1816 : Universal (edge g1816) 28 :=
  by_window ([g1816p1] : List (Rule (edge g1816))).get 28 0 14 (by decide) (by decide)

theorem boundg1823 : Universal (edge g1823) 8 :=
  LeafCertificates.relabel g1823 g1815 ([6, 2, 3, 4, 5, 1, 0]).get true (by decide) (by decide) (by exact @boundg1815) (by decide)

theorem boundg1824 : Universal (edge g1824) 28 :=
  by_window ([g1824p1] : List (Rule (edge g1824))).get 28 0 14 (by decide) (by decide)

noncomputable def site206683162v15 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,15,true,12,LeafCertificates.tail PortBatch.entry206683162.tree 15 true g1834 28 12
    (by exact @PortBatch.case206683162) (by exact @boundg1834) (by decide) {15,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1839 : Universal (edge g1839) 11 :=
  combine_pieces g1839 g1840 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    11 2 (by exact @boundg1840) (by exact @boundg24) (by decide) (by decide)

theorem boundg1843 : Universal (edge g1843) 17 :=
  combine_pieces g1843 g1326 g1844 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @boundg1326) (by exact @boundg1844) (by decide) (by decide)

def g1846p1 : Rule (edge g1846) :=
  labelled_rule g1846 g3 g1847 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg1847) (by decide) (by decide)

def g1851p6 : Rule (edge g1851) :=
  labelled_rule g1851 g3 g1854 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1854) (by decide) (by decide)

theorem boundg1865 : Universal (edge g1865) 14 :=
  combine_pieces g1865 g1840 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg1840) (by exact @boundg101) (by decide) (by decide)

theorem boundg1867 : Universal (edge g1867) 14 :=
  combine_pieces g1867 g1326 g1868 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @boundg1326) (by exact @boundg1868) (by decide) (by decide)

theorem boundg1876 : Universal (edge g1876) 16 :=
  combine_pieces g1876 g1326 g1877 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @boundg1326) (by exact @boundg1877) (by decide) (by decide)

noncomputable def site214468140v12 : LeafCertificates.Entry :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,12,false,3,LeafCertificates.tail PortBatch.entry214468140.tree 12 false g1878 20 3
    (by exact @PortBatch.case214468140) (by exact @boundg1878) (by decide) {12,0,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1884p1 : Rule (edge g1884) :=
  labelled_rule g1884 g3 g1885 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1885) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
