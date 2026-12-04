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

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g426p3 : Rule (edge g426) :=
  labelled_rule g426 g430 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg430) (by exact @boundg3) (by decide) (by decide)

def g443p3 : Rule (edge g443) :=
  labelled_rule g443 g450 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg450) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028385220v7 : LeafCertificates.Entry :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,7,true,7,LeafCertificates.tail PortBatch.entry028385220.tree 7 true g458 23 7
    (by exact @PortBatch.case028385220) (by exact @boundg458) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g484p2 : Rule (edge g484) :=
  labelled_rule g484 g3 g486 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg486) (by decide) (by decide)

def g506p7 : Rule (edge g506) :=
  labelled_rule g506 g24 g519 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9)]).get
    2 10 (by exact @boundg24) (by exact @boundg519) (by decide) (by decide)

theorem boundg521 : Universal (edge g521) 20 :=
  ScoreSeed.by_scores ([g521p1, g521p2, g521p7, g521p3] : List (Rule (edge g521))).get 20 8 10 (by decide) middle67

def g537p7 : Rule (edge g537) :=
  labelled_rule g537 g24 g541 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9)]).get
    2 10 (by exact @boundg24) (by exact @boundg541) (by decide) (by decide)

def g547p4 : Rule (edge g547) :=
  labelled_rule g547 g551 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg551) (by exact @boundg3) (by decide) (by decide)

theorem boundg560 : Universal (edge g560) 12 :=
  ScoreSeed.by_scores ([g560p0, g560p1, g560p2, g560p3] : List (Rule (edge g560))).get 12 5 6 (by decide) middle75

noncomputable def site028385221v7 : LeafCertificates.Entry :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,7,true,7,LeafCertificates.tail PortBatch.entry028385221.tree 7 true g565 23 7
    (by exact @PortBatch.case028385221) (by exact @boundg565) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g581p3 : Rule (edge g581) :=
  labelled_rule g581 g3 g430 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg430) (by decide) (by decide)

def g584p3 : Rule (edge g584) :=
  labelled_rule g584 g3 g586 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg586) (by decide) (by decide)

theorem boundg611 : Universal (edge g611) 12 :=
  ScoreSeed.by_scores ([g611p0, g611p1, g611p2, g611p3] : List (Rule (edge g611))).get 12 5 6 (by decide) middle88

theorem boundg648 : Universal (edge g648) 17 :=
  ScoreSeed.by_scores ([g648p0, g648p1, g648p2, g648p3, g648p6] : List (Rule (edge g648))).get 17 6 8 (by decide) middle95

def g638p7 : Rule (edge g638) :=
  labelled_rule g638 g26 g653 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 10 (by exact @boundg26) (by exact @boundg653) (by decide) (by decide)

def g668p7 : Rule (edge g668) :=
  labelled_rule g668 g26 g671 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 10 (by exact @boundg26) (by exact @boundg671) (by decide) (by decide)

def g696p5 : Rule (edge g696) :=
  labelled_rule g696 g702 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg702) (by exact @boundg3) (by decide) (by decide)

theorem boundg718 : Universal (edge g718) 12 :=
  combine_pieces g718 g486 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg486) (by exact @boundg24) (by decide) (by decide)

theorem boundg755 : Universal (edge g755) 10 :=
  combine_pieces g755 g756 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    10 1 (by exact @boundg756) (by exact @boundg13) (by decide) (by decide)

theorem boundg757 : Universal (edge g757) 17 :=
  ScoreSeed.by_scores ([g757p0, g757p1, g757p6, g757p3] : List (Rule (edge g757))).get 17 5 8 (by decide) middle118

theorem boundg767 : Universal (edge g767) 12 :=
  LeafCertificates.relabel g767 g486 ([0, 2, 3, 4, 5, 6, 7, 1, 8]).get false (by decide) (by decide) (by exact @boundg486) (by decide)

def g768p7 : Rule (edge g768) :=
  labelled_rule g768 g771 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg771) (by exact @boundg3) (by decide) (by decide)

theorem boundg794 : Universal (edge g794) 11 :=
  ScoreSeed.by_scores ([g794p0, g794p1, g794p4] : List (Rule (edge g794))).get 11 4 5 (by decide) middle123

def g805p5 : Rule (edge g805) :=
  labelled_rule g805 g26 g808 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 9 (by exact @boundg26) (by exact @boundg808) (by decide) (by decide)

theorem boundg820 : Universal (edge g820) 11 :=
  combine_pieces g820 g821 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8]).get
    11 1 (by exact @boundg821) (by exact @boundg13) (by decide) (by decide)

noncomputable def site028387620v7 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,7,true,8,LeafCertificates.tail PortBatch.entry028387620.tree 7 true g825 24 8
    (by exact @PortBatch.case028387620) (by exact @boundg825) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g851p2 : Rule (edge g851) :=
  labelled_rule g851 g3 g855 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg3) (by exact @boundg855) (by decide) (by decide)

def g844p5 : Rule (edge g844) :=
  labelled_rule g844 g866 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg866) (by exact @boundg3) (by decide) (by decide)

def g836p2 : Rule (edge g836) :=
  labelled_rule g836 g6 g855 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 13 (by exact @boundg6) (by exact @boundg855) (by decide) (by decide)

def g878p8 : Rule (edge g878) :=
  labelled_rule g878 g13 g879 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg13) (by exact @boundg879) (by decide) (by decide)

theorem boundg883 : Universal (edge g883) 11 :=
  combine_pieces g883 g756 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg756) (by exact @boundg26) (by decide) (by decide)

theorem boundg885 : Universal (edge g885) 17 :=
  ScoreSeed.by_scores ([g885p0, g885p1, g885p3, g885p4] : List (Rule (edge g885))).get 17 6 9 (by decide) middle141

theorem boundg898 : Universal (edge g898) 18 :=
  ScoreSeed.by_scores ([g898p6, g898p1, g898p3] : List (Rule (edge g898))).get 18 6 9 (by decide) middle145

noncomputable def site028387621v7 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,7,true,8,LeafCertificates.tail PortBatch.entry028387621.tree 7 true g904 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg904) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg927 : Universal (edge g927) 12 :=
  by_window ([g927p0, g927p6] : List (Rule (edge g927))).get 12 0 6 (by decide) (by decide)

theorem boundg941 : Universal (edge g941) 10 :=
  by_window ([g941p0, g941p3, g941p5] : List (Rule (edge g941))).get 10 0 5 (by decide) (by decide)

def g950p8 : Rule (edge g950) :=
  labelled_rule g950 g24 g952 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inr (.inl 10)]).get
    2 11 (by exact @boundg24) (by exact @boundg952) (by decide) (by decide)

theorem boundg956 : Universal (edge g956) 10 :=
  combine_pieces g956 g756 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    10 2 (by exact @boundg756) (by exact @boundg24) (by decide) (by decide)

def g950p6 : Rule (edge g950) :=
  labelled_rule g950 g961 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg961) (by exact @boundg3) (by decide) (by decide)

theorem boundg990 : Universal (edge g990) 12 :=
  by_window ([g990p0, g990p5] : List (Rule (edge g990))).get 12 0 6 (by decide) (by decide)

def g999p3 : Rule (edge g999) :=
  labelled_rule g999 g3 g1001 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg1001) (by decide) (by decide)

def g1010p8 : Rule (edge g1010) :=
  labelled_rule g1010 g26 g1011 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 11 (by exact @boundg26) (by exact @boundg1011) (by decide) (by decide)

def g1031p3 : Rule (edge g1031) :=
  labelled_rule g1031 g3 g1037 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg1037) (by decide) (by decide)

theorem boundg1046 : Universal (edge g1046) 10 :=
  ScoreSeed.by_scores ([g1046p0, g1046p1, g1046p2, g1046p3] : List (Rule (edge g1046))).get 10 4 5 (by decide) (PortOrder.turn_middle (D:=edge g1046) (E:=edge g1047) (by decide) middle171 (by decide))

def g1055p8 : Rule (edge g1055) :=
  labelled_rule g1055 g1058 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8]).get
    12 0 (by exact @boundg1058) (by exact @boundg3) (by decide) (by decide)

def g1072p0 : Rule (edge g1072) :=
  labelled_rule g1072 g1073 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg1073) (by exact @boundg13) (by decide) (by decide)

theorem boundg1087 : Universal (edge g1087) 13 :=
  ScoreSeed.by_scores ([g1087p0, g1087p3, g1087p5] : List (Rule (edge g1087))).get 13 6 7 (by decide) middle177

def g1104p3 : Rule (edge g1104) :=
  labelled_rule g1104 g3 g1106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg3) (by exact @boundg1106) (by decide) (by decide)

def g1128p3 : Rule (edge g1128) :=
  labelled_rule g1128 g3 g1133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg1133) (by decide) (by decide)

theorem boundg1144 : Universal (edge g1144) 14 :=
  ScoreSeed.by_scores ([g1144p3, g1144p2] : List (Rule (edge g1144))).get 14 6 8 (by decide) (PortOrder.turn_middle (D:=edge g1144) (E:=edge g1145) (by decide) middle186 (by decide))

theorem boundg1161 : Universal (edge g1161) 18 :=
  combine_pieces g1161 g1162 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @boundg1162) (by exact @boundg6) (by decide) (by decide)

theorem boundg1187 : Universal (edge g1187) 18 :=
  combine_pieces g1187 g1162 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 1 (by exact @boundg1162) (by exact @boundg13) (by decide) (by decide)

theorem boundg1191 : Universal (edge g1191) 16 :=
  ScoreSeed.by_scores ([g1191p3, g1191p2] : List (Rule (edge g1191))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g1191) (E:=edge g1192) (by decide) middle195 (by decide))

def g1198p1 : Rule (edge g1198) :=
  labelled_rule g1198 g13 g1201 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg13) (by exact @boundg1201) (by decide) (by decide)

theorem boundg1217 : Universal (edge g1217) 10 :=
  LeafCertificates.relabel g1217 g1106 ([2, 1, 0, 6, 5, 3, 4]).get false (by decide) (by decide) (by exact @boundg1106) (by decide)

theorem boundg1243 : Universal (edge g1243) 20 :=
  by_window ([g1243p0, g1243p2] : List (Rule (edge g1243))).get 20 10 0 (by decide) (by decide)

noncomputable def site117865175v13 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,13,true,6,LeafCertificates.tail PortBatch.entry117865175.tree 13 true g1280 24 6
    (by exact @PortBatch.case117865175) (by exact @boundg1280) (by decide) {13,12,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1285 : Universal (edge g1285) 20 :=
  by_window ([g1285p6] : List (Rule (edge g1285))).get 20 0 10 (by decide) (by decide)

theorem boundg1290 : Universal (edge g1290) 22 :=
  by_window ([g1290p7] : List (Rule (edge g1290))).get 22 0 11 (by decide) (by decide)

theorem boundg1294 : Universal (edge g1294) 24 :=
  combine_pieces g1294 g1295 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1295) (by exact @boundg24) (by decide) (by decide)

theorem boundg1311 : Universal (edge g1311) 20 :=
  by_window ([g1311p1, g1311p6] : List (Rule (edge g1311))).get 20 0 10 (by decide) (by decide)

theorem boundg1314 : Universal (edge g1314) 24 :=
  ScoreSeed.by_scores ([g1314p0, g1314p1] : List (Rule (edge g1314))).get 24 11 13 (by decide) middle210

theorem boundg1321 : Universal (edge g1321) 28 :=
  ScoreSeed.by_scores ([g1321p0, g1321p1] : List (Rule (edge g1321))).get 28 12 15 (by decide) middle211

theorem boundg1329 : Universal (edge g1329) 20 :=
  combine_pieces g1329 g1330 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg1330) (by exact @boundg11) (by decide) (by decide)

theorem boundg1335 : Universal (edge g1335) 22 :=
  by_window ([g1335p7] : List (Rule (edge g1335))).get 22 0 11 (by decide) (by decide)

theorem boundg1338 : Universal (edge g1338) 24 :=
  combine_pieces g1338 g1339 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1339) (by exact @boundg24) (by decide) (by decide)

theorem boundg1342 : Universal (edge g1342) 28 :=
  by_window ([g1342p0] : List (Rule (edge g1342))).get 28 14 0 (by decide) (by decide)

theorem boundg1347 : Universal (edge g1347) 28 :=
  by_window ([g1347p0] : List (Rule (edge g1347))).get 28 14 0 (by decide) (by decide)

theorem boundg1351 : Universal (edge g1351) 20 :=
  combine_pieces g1351 g1352 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg1352) (by exact @boundg1288) (by decide) (by decide)

def g1358p0 : Rule (edge g1358) :=
  labelled_rule g1358 g1359 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1359) (by exact @boundg3) (by decide) (by decide)

theorem boundg1364 : Universal (edge g1364) 16 :=
  combine_pieces g1364 g1365 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg1365) (by exact @boundg11) (by decide) (by decide)

theorem boundg1370 : Universal (edge g1370) 18 :=
  ScoreSeed.by_scores ([g1370p6, g1370p7] : List (Rule (edge g1370))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g1370) (E:=edge g1371) (by decide) middle213 (by decide))

theorem boundg1384 : Universal (edge g1384) 11 :=
  combine_pieces g1384 g1385 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg1385) (by exact @boundg1288) (by decide) (by decide)

def g1388p8 : Rule (edge g1388) :=
  labelled_rule g1388 g3 g1392 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1392) (by decide) (by decide)

def g1400p3 : Rule (edge g1400) :=
  labelled_rule g1400 g3 g1401 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1401) (by decide) (by decide)

theorem boundg1408 : Universal (edge g1408) 17 :=
  combine_pieces g1408 g1409 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 6 (by exact @boundg1409) (by exact @boundg11) (by decide) (by decide)

def g1414p3 : Rule (edge g1414) :=
  labelled_rule g1414 g3 g1415 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg1415) (by decide) (by decide)

theorem boundg1418 : Universal (edge g1418) 22 :=
  ScoreSeed.by_scores ([g1418p0, g1418p1] : List (Rule (edge g1418))).get 22 10 12 (by decide) (PortOrder.turn_middle (D:=edge g1418) (E:=edge g1419) (by decide) middle220 (by decide))

def g1423p0 : Rule (edge g1423) :=
  labelled_rule g1423 g1425 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1425) (by exact @boundg3) (by decide) (by decide)

theorem boundg1427 : Universal (edge g1427) 16 :=
  combine_pieces g1427 g1428 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg1428) (by exact @boundg11) (by decide) (by decide)

theorem boundg1431 : Universal (edge g1431) 27 :=
  ScoreSeed.by_scores ([g1431p0, g1431p1] : List (Rule (edge g1431))).get 27 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1431) (E:=edge g1432) (by decide) middle222 (by decide))

noncomputable def site125393888v3 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,3,true,6,LeafCertificates.tail PortBatch.entry125393888.tree 3 true g1440 24 6
    (by exact @PortBatch.case125393888) (by exact @boundg1440) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1446 : Universal (edge g1446) 20 :=
  by_window ([g1446p6] : List (Rule (edge g1446))).get 20 0 10 (by decide) (by decide)

def g1449p7 : Rule (edge g1449) :=
  labelled_rule g1449 g3 g1450 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1450) (by decide) (by decide)

def g1455p3 : Rule (edge g1455) :=
  labelled_rule g1455 g1456 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg1456) (by exact @boundg3) (by decide) (by decide)

noncomputable def site125393888v15 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,15,false,12,LeafCertificates.tail PortBatch.entry125393888.tree 15 false g1466 28 12
    (by exact @PortBatch.case125393888) (by exact @boundg1466) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1470 : Universal (edge g1470) 21 :=
  ScoreSeed.by_scores ([g1470p2, g1470p0] : List (Rule (edge g1470))).get 21 9 10 (by decide) middle223

def g1477p3 : Rule (edge g1477) :=
  labelled_rule g1477 g3 g1480 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1480) (by decide) (by decide)

theorem boundg1487 : Universal (edge g1487) 14 :=
  LeafCertificates.relabel g1487 g1359 ([12, 11, 10, 13, 3, 2, 1, 0, 4, 8, 7, 6, 5, 9]).get true (by decide) (by decide) (by exact @boundg1359) (by decide)

theorem boundg1489 : Universal (edge g1489) 16 :=
  by_window ([g1489p6, g1489p1] : List (Rule (edge g1489))).get 16 0 8 (by decide) (by decide)

def g1493p7 : Rule (edge g1493) :=
  labelled_rule g1493 g3 g1494 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1494) (by decide) (by decide)

def g1497p0 : Rule (edge g1497) :=
  labelled_rule g1497 g1499 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg1499) (by exact @boundg3) (by decide) (by decide)

theorem boundg1508 : Universal (edge g1508) 14 :=
  combine_pieces g1508 g1326 g1509 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg1326) (by exact @boundg1509) (by decide) (by decide)

theorem boundg1513 : Universal (edge g1513) 9 :=
  LeafCertificates.relabel g1513 g1509 ([3, 2, 1, 0, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg1509) (by decide)

theorem boundg1518 : Universal (edge g1518) 20 :=
  ScoreSeed.by_scores ([g1518p2, g1518p0] : List (Rule (edge g1518))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g1518) (E:=edge g1519) (by decide) middle229 (by decide))

def g1523p3 : Rule (edge g1523) :=
  labelled_rule g1523 g3 g1526 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg1526) (by decide) (by decide)

theorem boundg1528 : Universal (edge g1528) 14 :=
  combine_pieces g1528 g1501 g1529 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    7 9 (by exact @boundg1501) (by exact @boundg1529) (by decide) (by decide)

theorem boundg1534 : Universal (edge g1534) 14 :=
  combine_pieces g1534 g1326 g1535 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg1326) (by exact @boundg1535) (by decide) (by decide)

noncomputable def site125394024v3 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,3,false,6,LeafCertificates.tail PortBatch.entry125394024.tree 3 false g1440 24 6
    (by exact @PortBatch.case125394024) (by exact @boundg1440) (by decide) {3,2,4,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1543p0 : Rule (edge g1543) :=
  labelled_rule g1543 g1544 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1544) (by exact @boundg3) (by decide) (by decide)

theorem boundg1546 : Universal (edge g1546) 20 :=
  combine_pieces g1546 g1547 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg1547) (by exact @boundg14) (by decide) (by decide)

def g1550p7 : Rule (edge g1550) :=
  labelled_rule g1550 g3 g1551 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1551) (by decide) (by decide)

theorem boundg1555 : Universal (edge g1555) 13 :=
  combine_pieces g1555 g1556 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @boundg1556) (by exact @boundg14) (by decide) (by decide)

noncomputable def site125394024v9 : LeafCertificates.Entry :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,9,true,12,LeafCertificates.tail PortBatch.entry125394024.tree 9 true g1558 28 12
    (by exact @PortBatch.case125394024) (by exact @boundg1558) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1559p0 : Rule (edge g1559) :=
  labelled_rule g1559 g1560 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1560) (by exact @boundg3) (by decide) (by decide)

theorem boundg1564 : Universal (edge g1564) 28 :=
  LeafCertificates.relabel g1564 g1558 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1558) (by decide)

def g1568p0 : Rule (edge g1568) :=
  labelled_rule g1568 g1570 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1570) (by exact @boundg3) (by decide) (by decide)

def g1568p5 : Rule (edge g1568) :=
  labelled_rule g1568 g3 g1572 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1572) (by decide) (by decide)

theorem boundg1575 : Universal (edge g1575) 16 :=
  combine_pieces g1575 g1576 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg1576) (by exact @boundg14) (by decide) (by decide)

def g1579p7 : Rule (edge g1579) :=
  labelled_rule g1579 g3 g1580 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg1580) (by decide) (by decide)

theorem boundg1584 : Universal (edge g1584) 13 :=
  combine_pieces g1584 g1556 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @boundg1556) (by exact @boundg1103) (by decide) (by decide)

def g1583p0 : Rule (edge g1583) :=
  labelled_rule g1583 g1585 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg1585) (by exact @boundg3) (by decide) (by decide)

noncomputable def site125394025v9 : LeafCertificates.Entry :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,9,true,12,LeafCertificates.tail PortBatch.entry125394025.tree 9 true g1586 28 12
    (by exact @PortBatch.case125394025) (by exact @boundg1586) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1590 : Universal (edge g1590) 9 :=
  LeafCertificates.relabel g1590 g1529 ([3, 2, 1, 0, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg1529) (by decide)

theorem boundg1591 : Universal (edge g1591) 16 :=
  combine_pieces g1591 g1576 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg1576) (by exact @boundg23) (by decide) (by decide)

theorem boundg1592 : Universal (edge g1592) 20 :=
  combine_pieces g1592 g1547 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg1547) (by exact @boundg1103) (by decide) (by decide)

theorem boundg1595 : Universal (edge g1595) 14 :=
  combine_pieces g1595 g2 g1596 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg2) (by exact @boundg1596) (by decide) (by decide)

def g1598p0 : Rule (edge g1598) :=
  labelled_rule g1598 g1596 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1596) (by exact @boundg3) (by decide) (by decide)

def g1600p0 : Rule (edge g1600) :=
  labelled_rule g1600 g1602 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1602) (by exact @boundg3) (by decide) (by decide)

def g1600p5 : Rule (edge g1600) :=
  labelled_rule g1600 g3 g1603 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1603) (by decide) (by decide)

theorem boundg1604 : Universal (edge g1604) 16 :=
  combine_pieces g1604 g1576 g1103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg1576) (by exact @boundg1103) (by decide) (by decide)

noncomputable def site125394034v9 : LeafCertificates.Entry :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,9,false,12,LeafCertificates.tail PortBatch.entry125394034.tree 9 false g1586 28 12
    (by exact @PortBatch.case125394034) (by exact @boundg1586) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1608 : Universal (edge g1608) 14 :=
  combine_pieces g1608 g1346 g1535 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    7 9 (by exact @boundg1346) (by exact @boundg1535) (by decide) (by decide)

theorem boundg1612 : Universal (edge g1612) 28 :=
  LeafCertificates.relabel g1612 g1586 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1586) (by decide)

def g1616p0 : Rule (edge g1616) :=
  labelled_rule g1616 g1617 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1617) (by exact @boundg3) (by decide) (by decide)

theorem boundg1624 : Universal (edge g1624) 9 :=
  LeafCertificates.relabel g1624 g1385 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @boundg1385) (by decide)

theorem boundg1631 : Universal (edge g1631) 24 :=
  ScoreSeed.by_scores ([g1631p9, g1631p0] : List (Rule (edge g1631))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge g1631) (E:=edge g1632) (by decide) middle241 (by decide))

theorem boundg1638 : Universal (edge g1638) 27 :=
  ScoreSeed.by_scores ([g1638p0, g1638p10] : List (Rule (edge g1638))).get 27 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1638) (E:=edge g1639) (by decide) middle242 (by decide))

def g1642p0 : Rule (edge g1642) :=
  labelled_rule g1642 g1644 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1644) (by exact @boundg3) (by decide) (by decide)

theorem boundg1653 : Universal (edge g1653) 27 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1653))).get ([a30, a31] : List (PortOrder.Rule (edge g1653))).get 27 13 (by decide) (by decide) (by decide)

theorem boundg1663 : Universal (edge g1663) 24 :=
  ScoreSeed.by_scores ([g1663p9, g1663p0] : List (Rule (edge g1663))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge g1663) (E:=edge g1664) (by decide) middle245 (by decide))

theorem boundg1675 : Universal (edge g1675) 14 :=
  combine_pieces g1675 g1501 g1676 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 9 (by exact @boundg1501) (by exact @boundg1676) (by decide) (by decide)

theorem boundg1682 : Universal (edge g1682) 14 :=
  combine_pieces g1682 g2 g1683 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg2) (by exact @boundg1683) (by decide) (by decide)

def g1685p2 : Rule (edge g1685) :=
  labelled_rule g1685 g92 g1687 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg92) (by exact @boundg1687) (by decide) (by decide)

theorem boundg1689 : Universal (edge g1689) 27 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1689))).get ([a32, a33] : List (PortOrder.Rule (edge g1689))).get 27 13 (by decide) (by decide) (by decide)

theorem boundg1694 : Universal (edge g1694) 14 :=
  combine_pieces g1694 g1501 g1683 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 9 (by exact @boundg1501) (by exact @boundg1683) (by decide) (by decide)

theorem boundg1708 : Universal (edge g1708) 24 :=
  combine_pieces g1708 g1709 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg1709) (by exact @boundg24) (by decide) (by decide)

noncomputable def site125432633v4 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,4,true,12,LeafCertificates.tail PortBatch.entry125432633.tree 4 true g1711 28 12
    (by exact @PortBatch.case125432633) (by exact @boundg1711) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432633v5 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,5,true,12,LeafCertificates.tail PortBatch.entry125432633.tree 5 true g1711 28 12
    (by exact @PortBatch.case125432633) (by exact @boundg1711) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125432633v10 : LeafCertificates.Entry :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,10,false,12,LeafCertificates.tail PortBatch.entry125432633.tree 10 false g1721 28 12
    (by exact @PortBatch.case125432633) (by exact @boundg1721) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1725 : Universal (edge g1725) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1725))).get ([a38] : List (PortOrder.Rule (edge g1725))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg1727 : Universal (edge g1727) 28 :=
  by_window ([g1727p0] : List (Rule (edge g1727))).get 28 14 0 (by decide) (by decide)

noncomputable def site125432669v1 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,1,false,2,LeafCertificates.tail PortBatch.entry125432669.tree 1 false g1731 19 2
    (by exact @PortBatch.case125432669) (by exact @boundg1731) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1737 : Universal (edge g1737) 21 :=
  PortOrder.by_crossing ([g1737p7] : List (Rule (edge g1737))).get ([a41] : List (PortOrder.Rule (edge g1737))).get 21 10 (by decide) (by decide) (by decide)

theorem boundg1743 : Universal (edge g1743) 23 :=
  PortOrder.by_crossing ([g1743p8] : List (Rule (edge g1743))).get ([a42] : List (PortOrder.Rule (edge g1743))).get 23 11 (by decide) (by decide) (by decide)

noncomputable def site125432669v7 : LeafCertificates.Entry :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,7,false,4,LeafCertificates.tail PortBatch.entry125432669.tree 7 false g1750 22 4
    (by exact @PortBatch.case125432669) (by exact @boundg1750) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1757 : Universal (edge g1757) 19 :=
  PortOrder.by_crossing ([g1757p3, g1757p6] : List (Rule (edge g1757))).get ([a47] : List (PortOrder.Rule (edge g1757))).get 19 9 (by decide) (by decide) (by decide)

theorem boundg1761 : Universal (edge g1761) 13 :=
  combine_pieces g1761 g5 g1762 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg5) (by exact @boundg1762) (by decide) (by decide)

def g1760p1 : Rule (edge g1760) :=
  labelled_rule g1760 g3 g1763 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg1763) (by decide) (by decide)

theorem boundg1765 : Universal (edge g1765) 28 :=
  by_window ([g1765p0] : List (Rule (edge g1765))).get 28 14 0 (by decide) (by decide)

theorem boundg1774 : Universal (edge g1774) 8 :=
  LeafCertificates.relabel g1774 g1687 ([4, 5, 3, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg1687) (by decide)

theorem boundg1776 : Universal (edge g1776) 21 :=
  PortOrder.by_crossing ([g1776p3] : List (Rule (edge g1776))).get ([a51] : List (PortOrder.Rule (edge g1776))).get 21 10 (by decide) (by decide) (by decide)

theorem boundg1780 : Universal (edge g1780) 23 :=
  combine_pieces g1780 g1781 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    23 2 (by exact @boundg1781) (by exact @boundg24) (by decide) (by decide)

theorem boundg1787 : Universal (edge g1787) 19 :=
  combine_pieces g1787 g1788 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 4 (by exact @boundg1788) (by exact @boundg1288) (by decide) (by decide)

def g1791p1 : Rule (edge g1791) :=
  labelled_rule g1791 g1792 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg1792) (by exact @boundg3) (by decide) (by decide)

theorem boundg1794 : Universal (edge g1794) 28 :=
  by_window ([g1794p1] : List (Rule (edge g1794))).get 28 14 0 (by decide) (by decide)

noncomputable def site206679362v12 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,12,false,5,LeafCertificates.tail PortBatch.entry206679362.tree 12 false g1799 22 5
    (by exact @PortBatch.case206679362) (by exact @boundg1799) (by decide) {12,0,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206679362v13 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,13,true,7,LeafCertificates.tail PortBatch.entry206679362.tree 13 true g1801 24 7
    (by exact @PortBatch.case206679362) (by exact @boundg1801) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206679362v14 : LeafCertificates.Entry :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,14,false,9,LeafCertificates.tail PortBatch.entry206679362.tree 14 false g1803 26 9
    (by exact @PortBatch.case206679362) (by exact @boundg1803) (by decide) {14,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site206683162v2 : LeafCertificates.Entry :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,2,true,3,LeafCertificates.tail PortBatch.entry206683162.tree 2 true g1807 20 3
    (by exact @PortBatch.case206683162) (by exact @boundg1807) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
