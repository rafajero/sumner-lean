import Sumner_LeafCertificates
import Sumner_PureSites04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x10

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1021 : Universal (edge g1021) 15 :=
  LeafCertificates.relabel g1021 PortBatch.g491 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg491) (by decide)

theorem boundg1023 : Universal (edge g1023) 12 :=
  LeafCertificates.relabel g1023 PortBatch.g423 ([0, 2, 3, 6, 7, 4, 5, 8, 1]).get true (by decide) (by decide) (by exact @PortBatch.boundg423) (by decide)

theorem middle168 : PortOrder.Middle (edge g1024) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1024) middle168grade 22 9 12 {7}
    [(6,7,false,0), (8,7,true,0), (10,7,false,0), (0,6,true,0), (1,0,false,0), (13,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (11,7,false,0), (5,1,false,0), (12,0,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1024) (edge g13) middle168grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1028 : Universal (edge g1028) 7 :=
  LeafCertificates.relabel g1028 g314 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg314) (by decide)

theorem middle169 : PortOrder.Middle (edge g1032) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1032) middle169grade 19 7 9 {6}
    [(5,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (12,0,true,0), (2,1,false,0), (3,2,true,0), (10,6,true,0), (4,1,true,0), (7,6,false,0), (8,6,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1032) (edge g13) middle169grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle170 : PortOrder.Middle (edge g1038) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1038) middle170grade 17 5 8 {5}
    [(4,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (11,0,true,0), (3,1,true,0), (9,5,true,0), (6,5,false,0), (2,1,false,0), (7,5,false,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1038) (edge g13) middle170grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1042 : Universal (edge g1042) 7 :=
  LeafCertificates.relabel g1042 PortBatch.g311 ([1, 0, 4, 5, 3, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg311) (by decide)

theorem boundg1044 : Universal (edge g1044) 9 :=
  LeafCertificates.relabel g1044 g296 ([2, 1, 0, 6, 3, 5, 4]).get true (by decide) (by decide) (by exact @boundg296) (by decide)

theorem middle171 : PortOrder.Middle (edge g1047) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1047) middle171grade 10 4 5 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (3,2,true,0), (7,0,true,0), (4,1,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1047) (edge g13) middle171grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1048 : Universal (edge g1048) 6 :=
  LeafCertificates.relabel g1048 PortBatch.g111 ([2, 0, 1, 5, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

theorem boundg1051 : Universal (edge g1051) 8 :=
  LeafCertificates.relabel g1051 g234 ([1, 0, 5, 2, 4, 3]).get true (by decide) (by decide) (by exact @boundg234) (by decide)

theorem middle172 : PortOrder.Middle (edge g1053) 25 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1053) middle172grade 25 9 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (14,0,true,0), (8,7,false,0), (11,8,true,0), (12,8,true,0), (5,2,true,0), (6,2,true,0), (13,0,false,0), (9,8,false,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1053) (edge g13) middle172grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1062 : Universal (edge g1062) 14 :=
  LeafCertificates.relabel g1062 PortBatch.g532 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg532) (by decide)

theorem boundg1064 : Universal (edge g1064) 15 :=
  LeafCertificates.relabel g1064 PortBatch.g510 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg510) (by decide)

theorem middle173 : PortOrder.Middle (edge g1066) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1066) middle173grade 25 10 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (14,0,true,0), (9,8,false,0), (11,9,true,0), (12,9,true,0), (6,2,true,0), (7,1,true,0), (13,0,false,0), (10,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1066) (edge g13) middle173grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1068 : Universal (edge g1068) 12 :=
  LeafCertificates.relabel g1068 PortBatch.g507 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg507) (by decide)

theorem middle174 : PortOrder.Middle (edge g1072) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1072) middle174grade 15 7 8 {0}
    [(1,0,false,0), (3,0,false,0), (9,0,false,0), (4,3,true,0), (6,4,false,0), (7,4,false,0), (2,1,false,0), (8,0,true,0), (5,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1072) (edge g13) middle174grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1075 : Universal (edge g1075) 3 :=
  LeafCertificates.relabel g1075 g44 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg44) (by decide)

theorem boundg1079 : Universal (edge g1079) 7 :=
  LeafCertificates.relabel g1079 PortBatch.g918 ([1, 0, 3, 2, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg918) (by decide)

theorem boundg1080 : Universal (edge g1080) 8 :=
  LeafCertificates.relabel g1080 PortBatch.g496 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg496) (by decide)

theorem middle175 : PortOrder.Middle (edge g1081) 25 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1081) middle175grade 25 11 14 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,true,0), (8,0,false,0), (14,0,false,0), (9,8,true,0), (10,9,true,0), (12,9,false,0), (7,1,false,0), (11,9,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1081) (edge g13) middle175grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle176 : PortOrder.Middle (edge g1083) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1083) middle176grade 14 6 8 {0}
    [(1,0,false,0), (3,0,false,0), (9,0,false,0), (4,3,true,0), (7,4,false,0), (2,1,false,0), (5,4,true,0), (6,4,true,0), (8,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1083) (edge g13) middle176grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1086 : Universal (edge g1086) 9 :=
  LeafCertificates.relabel g1086 g241 ([1, 0, 8, 4, 5, 6, 7, 3, 2]).get false (by decide) (by decide) (by exact @boundg241) (by decide)

theorem middle177 : PortOrder.Middle (edge g1087) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1087) middle177grade 13 6 7 {0}
    [(1,0,false,0), (3,0,false,0), (8,0,false,0), (4,3,true,0), (6,4,false,0), (2,1,false,0), (7,0,true,0), (5,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1087) (edge g13) middle177grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1092 : Universal (edge g1092) 6 :=
  LeafCertificates.relabel g1092 PortBatch.g922 ([1, 0, 3, 2, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg922) (by decide)

theorem middle178 : PortOrder.Middle (edge g1096) 25 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1096) middle178grade 25 9 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (8,0,true,0), (14,0,true,0), (9,8,false,0), (12,9,true,0), (13,9,true,0), (5,2,true,0), (7,1,true,0), (6,2,true,0), (10,9,false,0), (11,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1096) (edge g13) middle178grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1098 : Universal (edge g1098) 14 :=
  LeafCertificates.relabel g1098 PortBatch.g501 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg501) (by decide)

theorem middle179 : PortOrder.Middle (edge g1101) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1101) middle179grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (6,2,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1101) (edge g13) middle179grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1110 : Universal (edge g1110) 5 :=
  LeafCertificates.relabel g1110 g318 ([2, 1, 0, 4, 3]).get true (by decide) (by decide) (by exact @boundg318) (by decide)

theorem boundg1111 : Universal (edge g1111) 24 :=
  LeafCertificates.relabel g1111 g371 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11, 14]).get true (by decide) (by decide) (by exact @boundg371) (by decide)

theorem boundg1112 : Universal (edge g1112) 17 :=
  LeafCertificates.relabel g1112 PortBatch.g523 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg523) (by decide)

theorem middle180 : PortOrder.Middle (edge g1114) 25 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1114) middle180grade 25 10 14 {8}
    [(7,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,8,true,0), (6,1,true,0), (13,0,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1114) (edge g13) middle180grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1116 : Universal (edge g1116) 10 :=
  LeafCertificates.relabel g1116 g262 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg262) (by decide)

theorem boundg1121 : Universal (edge g1121) 17 :=
  LeafCertificates.relabel g1121 PortBatch.g524 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg524) (by decide)

theorem middle181 : PortOrder.Middle (edge g1123) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1123) middle181grade 22 9 12 {7}
    [(6,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (13,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (11,7,true,0), (5,1,true,0), (12,0,false,0), (8,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1123) (edge g13) middle181grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle182 : PortOrder.Middle (edge g1129) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1129) middle182grade 20 7 10 {6}
    [(5,6,true,0), (8,6,true,0), (0,5,false,0), (1,0,true,0), (12,0,true,0), (2,1,false,0), (3,2,true,0), (9,6,true,0), (4,1,true,0), (10,6,true,0), (7,6,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1129) (edge g13) middle182grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle183 : PortOrder.Middle (edge g1134) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1134) middle183grade 18 6 9 {5}
    [(4,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (11,0,true,0), (3,1,true,0), (9,5,true,0), (2,1,false,0), (6,5,false,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1134) (edge g13) middle183grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle184 : PortOrder.Middle (edge g1138) 25 9 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1138) middle184grade 25 9 14 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (7,0,true,0), (14,0,true,0), (8,7,false,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (13,0,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1138) (edge g13) middle184grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle185 : PortOrder.Middle (edge g1141) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1141) middle185grade 15 5 7 {3}
    [(2,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (9,0,true,0), (6,3,true,0), (7,3,true,0), (4,3,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1141) (edge g13) middle185grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle186 : PortOrder.Middle (edge g1145) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1145) middle186grade 14 5 7 {0}
    [(2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,0,true,0), (8,0,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1145) (edge g13) middle186grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1146 : Universal (edge g1146) 9 :=
  LeafCertificates.relabel g1146 PortBatch.g374 ([0, 6, 1, 2, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

theorem boundg1148 : Universal (edge g1148) 17 :=
  LeafCertificates.relabel g1148 PortBatch.g509 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg509) (by decide)

theorem middle187 : PortOrder.Middle (edge g1150) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1150) middle187grade 26 10 14 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (8,0,true,0), (14,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (5,2,true,0), (7,1,true,0), (6,2,true,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1150) (edge g13) middle187grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1152 : Universal (edge g1152) 8 :=
  LeafCertificates.relabel g1152 PortBatch.g618 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

theorem boundg1155 : Universal (edge g1155) 16 :=
  LeafCertificates.relabel g1155 PortBatch.g527 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg527) (by decide)

theorem middle188 : PortOrder.Middle (edge g1157) 26 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1157) middle188grade 26 10 15 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (8,0,true,0), (14,0,true,0), (9,8,false,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (5,2,true,0), (7,1,true,0), (6,2,true,0), (10,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1157) (edge g13) middle188grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1158 : Universal (edge g1158) 16 :=
  LeafCertificates.relabel g1158 PortBatch.g506 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg506) (by decide)

theorem boundg1160 : Universal (edge g1160) 26 :=
  LeafCertificates.relabel g1160 g273 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14]).get true (by decide) (by decide) (by exact @boundg273) (by decide)

theorem middle189 : PortOrder.Middle (edge g1162) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1162) middle189grade 18 8 9 {4}
    [(3,4,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (0,3,true,0), (1,0,false,0), (10,0,false,0), (2,1,false,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1162) (edge g13) middle189grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle190 : PortOrder.Middle (edge g1166) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1166) middle190grade 26 11 14 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,8,true,0), (6,1,true,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1166) (edge g13) middle190grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle191 : PortOrder.Middle (edge g1169) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1169) middle191grade 15 6 8 {0}
    [(1,0,true,0), (7,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,0,true,0), (6,1,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1169) (edge g13) middle191grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1170 : Universal (edge g1170) 9 :=
  LeafCertificates.relabel g1170 PortBatch.g530 ([0, 1, 4, 5, 6, 2, 3, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg530) (by decide)

theorem middle192 : PortOrder.Middle (edge g1173) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1173) middle192grade 13 5 6 {0}
    [(1,0,true,0), (6,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (8,0,true,0), (5,1,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1173) (edge g13) middle192grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1174 : Universal (edge g1174) 7 :=
  LeafCertificates.relabel g1174 PortBatch.g502 ([1, 0, 3, 6, 2, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

theorem middle193 : PortOrder.Middle (edge g1180) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1180) middle193grade 24 10 12 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (13,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (11,7,true,0), (5,1,true,0), (12,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1180) (edge g13) middle193grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1186 : Universal (edge g1186) 5 :=
  linear g1186 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

theorem middle194 : PortOrder.Middle (edge g1189) 27 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1189) middle194grade 27 10 15 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (7,0,true,0), (14,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1189) (edge g13) middle194grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle195 : PortOrder.Middle (edge g1192) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1192) middle195grade 16 6 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (9,0,true,0), (6,3,true,0), (7,3,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1192) (edge g13) middle195grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1196 : Universal (edge g1196) 18 :=
  LeafCertificates.relabel g1196 PortBatch.g536 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg536) (by decide)

theorem middle196 : PortOrder.Middle (edge g1199) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1199) middle196grade 17 7 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (10,0,true,0), (6,2,true,0), (7,1,true,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1199) (edge g13) middle196grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle197 : PortOrder.Middle (edge g1203) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1203) middle197grade 28 12 15 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (14,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (6,2,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1203) (edge g13) middle197grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle198 : PortOrder.Middle (edge g1206) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1206) middle198grade 16 7 8 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (9,0,true,0), (6,2,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1206) (edge g13) middle198grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1209 : Universal (edge g1209) 9 :=
  LeafCertificates.relabel g1209 g64 ([5, 0, 1, 2, 3, 4, 6, 7]).get false (by decide) (by decide) (by exact @boundg64) (by decide)

theorem middle199 : PortOrder.Middle (edge g1211) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1211) middle199grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,0,true,0), (5,2,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1211) (edge g13) middle199grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1213 : Universal (edge g1213) 8 :=
  LeafCertificates.relabel g1213 g120 ([4, 1, 0, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @boundg120) (by decide)

theorem middle200 : PortOrder.Middle (edge g1215) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1215) middle200grade 12 5 6 {0}
    [(1,0,true,0), (6,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (7,0,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1215) (edge g13) middle200grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1216 : Universal (edge g1216) 7 :=
  LeafCertificates.relabel g1216 g133 ([1, 3, 4, 5, 0, 2]).get false (by decide) (by decide) (by exact @boundg133) (by decide)

theorem boundg1220 : Universal (edge g1220) 7 :=
  LeafCertificates.relabel g1220 PortBatch.g806 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg806) (by decide)

theorem middle201 : PortOrder.Middle (edge g1222) 25 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1222) middle201grade 25 11 13 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (13,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,8,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1222) (edge g13) middle201grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle202 : PortOrder.Middle (edge g1228) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1228) middle202grade 27 11 14 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (6,2,true,0), (7,1,true,0), (14,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1228) (edge g13) middle202grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1232 : Universal (edge g1232) 13 :=
  LeafCertificates.relabel g1232 g210 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg210) (by decide)

theorem middle203 : PortOrder.Middle (edge g1234) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1234) middle203grade 24 10 12 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,8,true,0), (6,1,true,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1234) (edge g13) middle203grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1236 : Universal (edge g1236) 13 :=
  LeafCertificates.relabel g1236 PortPilot.g52 ([0, 2, 3, 4, 5, 6, 7, 1, 8]).get true (by decide) (by decide) (by exact @PortPilot.boundg52) (by decide)

theorem middle204 : PortOrder.Middle (edge g1239) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1239) middle204grade 22 9 11 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (11,7,true,0), (5,1,true,0), (12,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1239) (edge g13) middle204grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle205 : PortOrder.Middle (edge g1246) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1246) middle205grade 16 7 8 {4}
    [(3,4,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (0,3,true,0), (1,0,false,0), (2,1,false,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1246) (edge g13) middle205grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1248 : Universal (edge g1248) 9 :=
  LeafCertificates.relabel g1248 PortBatch.g511 ([0, 1, 6, 8, 2, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg511) (by decide)

theorem boundg1249 : Universal (edge g1249) 17 :=
  LeafCertificates.relabel g1249 PortBatch.g539 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg539) (by decide)

theorem boundg1250 : Universal (edge g1250) 19 :=
  LeafCertificates.relabel g1250 PortBatch.g544 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg544) (by decide)

theorem middle206 : PortOrder.Middle (edge g1253) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1253) middle206grade 18 8 9 {0}
    [(2,0,true,0), (6,0,true,0), (3,2,false,0), (7,6,false,0), (4,3,true,0), (5,3,true,0), (8,7,true,0), (9,7,true,0), (1,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1253) (edge g13) middle206grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1255 : Universal (edge g1255) 6 :=
  LeafCertificates.relabel g1255 g105 ([4, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg105) (by decide)

theorem boundg1256 : Universal (edge g1256) 10 :=
  combine_pieces g1256 g51 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg51) (by exact @boundg92) (by decide) (by decide)

theorem boundg1259 : Universal (edge g1259) 10 :=
  LeafCertificates.relabel g1259 PortBatch.g541 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

theorem middle207 : PortOrder.Middle (edge g1261) 28 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1261) middle207grade 28 11 15 {8}
    [(7,8,true,0), (0,7,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,false,0), (3,2,true,0), (6,2,true,0), (13,12,true,0), (14,12,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1261) (edge g13) middle207grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1264 : Universal (edge g1264) 16 :=
  LeafCertificates.relabel g1264 PortBatch.g545 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg545) (by decide)

theorem boundg1265 : Universal (edge g1265) 8 :=
  LeafCertificates.relabel g1265 g2 ([2, 1, 0, 4, 3]).get true (by decide) (by decide) (by exact @boundg2) (by decide)

theorem middle208 : PortOrder.Middle (edge g1266) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1266) middle208grade 28 12 16 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (11,0,false,0), (8,7,true,0), (12,11,true,0), (9,8,false,0), (10,8,false,0), (13,12,false,0), (14,12,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1266) (edge g13) middle208grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1268 : Universal (edge g1268) 10 :=
  LeafCertificates.relabel g1268 g99 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg99) (by decide)

theorem boundg1270 : Universal (edge g1270) 8 :=
  LeafCertificates.relabel g1270 g216 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg216) (by decide)

theorem boundg1271 : Universal (edge g1271) 22 :=
  combine_pieces g1271 g160 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg160) (by exact @boundg92) (by decide) (by decide)

theorem middle209 : PortOrder.Middle (edge g1274) 24 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1274) middle209grade 24 8 12 {0}
    [(1,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,false,0), (3,2,true,0), (7,2,true,0), (11,10,true,0), (12,10,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (8,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1274) (edge g13) middle209grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1276 : Universal (edge g1276) 16 :=
  combine_pieces g1276 g51 g99 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 10 (by exact @boundg51) (by exact @boundg99) (by decide) (by decide)

theorem boundg1278 : Universal (edge g1278) 13 :=
  combine_pieces g1278 g95 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg95) (by exact @boundg101) (by decide) (by decide)

theorem boundg1283 : Universal (edge g1283) 13 :=
  LeafCertificates.relabel g1283 g178 ([3, 2, 1, 0, 4, 7, 6, 5, 9, 8]).get false (by decide) (by decide) (by exact @boundg178) (by decide)

noncomputable def a21 : PortOrder.Rule (edge g1292) :=
  PortOrder.labelled g1292 (PortOrder.four 0 3 0 2) (PortOrder.four 0 4 0 2) (PortOrder.four 0 4 0 5)
    (PortOrder.forests g3 g92 g3 g45) (PortOrder.four_bounds g3 g92 g3 g45 (by exact @boundg3) (by exact @boundg92) (by exact @boundg3) (by exact @boundg45))
    a21roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1292.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g92 g3 g45) p)) (a21roles e.1) (a21roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1298 : Universal (edge g1298) 7 :=
  LeafCertificates.relabel g1298 g398 ([0, 1, 2, 3, 6, 4, 5]).get true (by decide) (by decide) (by exact @boundg398) (by decide)

def g1297p3 : Rule (edge g1297) :=
  labelled_rule g1297 g101 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg101) (by exact @boundg23) (by decide) (by decide)

theorem boundg1300 : Universal (edge g1300) 14 :=
  LeafCertificates.relabel g1300 g191 ([0, 1, 2, 3, 7, 6, 5, 4, 8, 11, 10, 9, 13, 12]).get false (by decide) (by decide) (by exact @boundg191) (by decide)

theorem boundg1303 : Universal (edge g1303) 8 :=
  LeafCertificates.relabel g1303 g184 ([4, 3, 2, 1, 5, 0]).get true (by decide) (by decide) (by exact @boundg184) (by decide)

theorem boundg1306 : Universal (edge g1306) 8 :=
  combine_pieces g1306 g5 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    8 2 (by exact @boundg5) (by exact @boundg45) (by decide) (by decide)

theorem boundg1309 : Universal (edge g1309) 9 :=
  LeafCertificates.relabel g1309 g192 ([3, 2, 1, 0, 6, 5, 4, 8, 7]).get false (by decide) (by decide) (by exact @boundg192) (by decide)

def g1311p6 : Rule (edge g1311) :=
  labelled_rule g1311 g101 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @boundg101) (by exact @boundg21) (by decide) (by decide)

theorem middle210 : PortOrder.Middle (edge g1314) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1314) middle210grade 24 11 13 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (12,11,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1314) (edge g13) middle210grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle211 : PortOrder.Middle (edge g1321) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1321) middle211grade 28 12 15 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,true,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1321) (edge g13) middle211grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1323 : Universal (edge g1323) 11 :=
  LeafCertificates.relabel g1323 g189 ([7, 6, 5, 4, 8, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg189) (by decide)

theorem boundg1328 : Universal (edge g1328) 12 :=
  LeafCertificates.relabel g1328 PortBatch.g572 ([0, 1, 2, 3, 4, 7, 6, 5, 9, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg572) (by decide)

theorem boundg1333 : Universal (edge g1333) 5 :=
  PortSmall.certified g1333 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 0, 3, 4]).get, ([2, 4, 3, 0, 1]).get, ([4, 2, 1, 0, 3]).get] (by decide) (by decide) (by decide)

def g1332p2 : Rule (edge g1332) :=
  labelled_rule g1332 g52 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg52) (by exact @boundg45) (by decide) (by decide)

def g1337p3 : Rule (edge g1337) :=
  labelled_rule g1337 g52 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg52) (by exact @boundg92) (by decide) (by decide)

def g1341p4 : Rule (edge g1341) :=
  labelled_rule g1341 g52 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg52) (by exact @boundg14) (by decide) (by decide)

def g1352p6 : Rule (edge g1352) :=
  labelled_rule g1352 g11 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @boundg11) (by exact @boundg21) (by decide) (by decide)

theorem boundg1357 : Universal (edge g1357) 7 :=
  LeafCertificates.relabel g1357 g306 ([4, 0, 1, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @boundg306) (by decide)

theorem middle212 : PortOrder.Middle (edge g1361) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1361) middle212grade 28 12 15 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,true,0), (8,7,false,0), (13,12,false,0), (14,12,false,0), (9,8,true,0), (10,8,true,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1361) (edge g13) middle212grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1368 : Universal (edge g1368) 11 :=
  LeafCertificates.relabel g1368 PortBatch.g577 ([0, 1, 2, 3, 4, 7, 6, 5, 9, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg577) (by decide)

theorem middle213 : PortOrder.Middle (edge g1371) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1371) middle213grade 18 8 9 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (10,6,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1371) (edge g13) middle213grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1373 : Universal (edge g1373) 7 :=
  LeafCertificates.relabel g1373 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

theorem boundg1378 : Universal (edge g1378) 4 :=
  LeafCertificates.relabel g1378 g193 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg193) (by decide)

theorem middle214 : PortOrder.Middle (edge g1381) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1381) middle214grade 20 9 10 {4}
    [(3,4,false,0), (2,3,false,0), (0,2,false,0), (1,0,true,0), (7,0,true,0), (8,7,false,0), (11,7,false,0), (9,8,true,0), (10,8,true,0), (5,4,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1381) (edge g13) middle214grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle215 : PortOrder.Middle (edge g1389) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1389) middle215grade 22 10 11 {5}
    [(4,5,false,0), (3,4,false,0), (0,3,false,0), (1,0,true,0), (8,0,true,0), (2,1,false,0), (9,8,false,0), (12,8,false,0), (10,9,true,0), (11,9,true,0), (6,5,true,0), (7,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1389) (edge g13) middle215grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle216 : PortOrder.Middle (edge g1395) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1395) middle216grade 26 10 13 {7}
    [(6,7,false,0), (5,6,false,0), (0,5,false,0), (1,0,true,0), (10,0,true,0), (2,1,false,0), (11,10,false,0), (3,2,true,0), (12,11,true,0), (13,11,true,0), (14,10,false,0), (4,3,false,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1395) (edge g13) middle216grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1402 : Universal (edge g1402) 8 :=
  LeafCertificates.relabel g1402 PortBatch.g603 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg603) (by decide)

theorem middle217 : PortOrder.Middle (edge g1404) 27 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1404) middle217grade 27 10 13 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (10,0,true,0), (2,1,false,0), (11,10,false,0), (3,2,true,0), (12,11,true,0), (13,11,true,0), (14,10,false,0), (4,3,false,0), (5,3,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1404) (edge g13) middle217grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle218 : PortOrder.Middle (edge g1409) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1409) middle218grade 17 8 8 {5}
    [(0,5,true,0), (6,5,true,0), (9,5,true,0), (1,0,false,0), (7,6,false,0), (8,6,false,0), (2,1,false,0), (3,2,false,0), (4,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1409) (edge g13) middle218grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1412 : Universal (edge g1412) 5 :=
  LeafCertificates.relabel g1412 PortBatch.g585 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

theorem middle219 : PortOrder.Middle (edge g1414) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1414) middle219grade 19 8 9 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,false,0), (8,7,false,0), (9,8,false,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1414) (edge g13) middle219grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1416 : Universal (edge g1416) 11 :=
  LeafCertificates.relabel g1416 PortBatch.g562 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg562) (by decide)

theorem middle220 : PortOrder.Middle (edge g1419) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1419) middle220grade 22 9 11 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1419) (edge g13) middle220grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle221 : PortOrder.Middle (edge g1424) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1424) middle221grade 26 10 13 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,false,0), (14,11,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1424) (edge g13) middle221grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle222 : PortOrder.Middle (edge g1432) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1432) middle222grade 27 11 14 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,false,0), (3,2,true,0), (13,12,true,0), (14,12,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1432) (edge g13) middle222grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1438 : Universal (edge g1438) 18 :=
  LeafCertificates.relabel g1438 g177 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg177) (by decide)

theorem boundg1439 : Universal (edge g1439) 22 :=
  combine_pieces g1439 g183 g92 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg183) (by exact @boundg92) (by decide) (by decide)

def g1457p1 : Rule (edge g1457) :=
  labelled_rule g1457 g13 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg13) (by exact @boundg48) (by decide) (by decide)

def g1455p1 : Rule (edge g1455) :=
  labelled_rule g1455 g101 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @boundg101) (by exact @boundg48) (by decide) (by decide)

theorem boundg1468 : Universal (edge g1468) 12 :=
  LeafCertificates.relabel g1468 PortBatch.g558 ([3, 2, 1, 0, 4, 8, 7, 6, 5, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg558) (by decide)

theorem middle223 : PortOrder.Middle (edge g1470) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1470) middle223grade 21 9 10 {0}
    [(1,0,false,0), (2,0,false,0), (7,0,false,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (6,3,false,0), (9,8,false,0), (5,4,true,0), (11,8,false,0), (10,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1470) (edge g13) middle223grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1473 : Universal (edge g1473) 6 :=
  LeafCertificates.relabel g1473 g309 ([4, 5, 1, 0, 3, 2]).get true (by decide) (by decide) (by exact @boundg309) (by decide)

theorem middle224 : PortOrder.Middle (edge g1478) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1478) middle224grade 22 10 11 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (7,4,true,0), (10,9,true,0), (12,9,true,0), (6,5,false,0), (11,10,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1478) (edge g13) middle224grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle225 : PortOrder.Middle (edge g1482) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1482) middle225grade 12 5 6 {1}
    [(0,1,false,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (7,4,true,0), (6,5,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1482) (edge g13) middle225grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1491 : Universal (edge g1491) 8 :=
  LeafCertificates.relabel g1491 PortBatch.g586 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg586) (by decide)

theorem middle226 : PortOrder.Middle (edge g1493) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1493) middle226grade 21 9 10 {0}
    [(1,0,false,0), (6,0,false,0), (7,0,false,0), (2,1,false,0), (8,7,true,0), (3,2,true,0), (9,8,false,0), (11,8,false,0), (4,3,false,0), (5,3,false,0), (10,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1493) (edge g13) middle226grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle227 : PortOrder.Middle (edge g1497) 25 11 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1497) middle227grade 25 11 12 {0}
    [(1,0,false,0), (6,0,false,0), (9,0,false,0), (2,1,false,0), (7,6,true,0), (10,9,true,0), (3,2,true,0), (8,7,false,0), (11,10,false,0), (13,10,false,0), (4,3,false,0), (5,3,false,0), (12,11,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1497) (edge g13) middle227grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle228 : PortOrder.Middle (edge g1507) 27 13 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1507) middle228grade 27 13 13 {0}
    [(1,0,false,0), (6,0,false,0), (11,0,false,0), (2,1,false,0), (7,6,true,0), (12,11,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (13,12,false,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (14,13,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1507) (edge g13) middle228grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1516 : Universal (edge g1516) 12 :=
  LeafCertificates.relabel g1516 PortBatch.g756 ([3, 0, 1, 2, 4, 8, 5, 6, 7, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg756) (by decide)

theorem middle229 : PortOrder.Middle (edge g1519) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1519) middle229grade 20 9 11 {4}
    [(3,4,false,0), (2,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (11,8,true,0), (10,9,true,0), (5,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1519) (edge g13) middle229grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle230 : PortOrder.Middle (edge g1524) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1524) middle230grade 22 10 11 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (7,4,true,0), (10,9,true,0), (12,9,true,0), (6,5,true,0), (11,10,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1524) (edge g13) middle230grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle231 : PortOrder.Middle (edge g1533) 26 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1533) middle231grade 26 12 13 {8}
    [(7,8,false,0), (6,7,true,0), (0,6,false,0), (1,0,true,0), (10,0,true,0), (2,1,true,0), (11,10,false,0), (3,2,false,0), (12,11,true,0), (14,11,true,0), (4,3,true,0), (5,3,true,0), (13,12,true,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1533) (edge g13) middle231grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1556p1 : Rule (edge g1556) :=
  labelled_rule g1556 g11 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @boundg11) (by exact @boundg48) (by decide) (by decide)

theorem boundg1567 : Universal (edge g1567) 12 :=
  LeafCertificates.relabel g1567 PortBatch.g575 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg575) (by decide)

theorem middle232 : PortOrder.Middle (edge g1569) 27 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1569) middle232grade 27 11 13 {12}
    [(11,12,false,0), (10,11,true,0), (14,11,true,0), (0,10,false,0), (1,0,true,0), (5,0,true,0), (2,1,true,0), (6,5,false,0), (3,2,true,0), (7,6,true,0), (9,6,true,0), (4,3,false,0), (8,7,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1569) (edge g13) middle232grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle233 : PortOrder.Middle (edge g1579) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1579) middle233grade 21 9 10 {0}
    [(1,0,false,0), (6,0,false,0), (7,0,false,0), (2,1,false,0), (8,7,true,0), (3,2,false,0), (9,8,false,0), (4,3,true,0), (5,3,true,0), (11,8,false,0), (10,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1579) (edge g13) middle233grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle234 : PortOrder.Middle (edge g1583) 25 11 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1583) middle234grade 25 11 12 {0}
    [(1,0,false,0), (6,0,false,0), (9,0,false,0), (2,1,false,0), (7,6,true,0), (10,9,true,0), (3,2,false,0), (8,7,false,0), (11,10,false,0), (4,3,true,0), (5,3,true,0), (13,10,false,0), (12,11,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1583) (edge g13) middle234grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle235 : PortOrder.Middle (edge g1588) 27 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1588) middle235grade 27 11 13 {12}
    [(11,12,false,0), (10,11,true,0), (14,11,true,0), (0,10,false,0), (1,0,true,0), (6,0,true,0), (2,1,true,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1588) (edge g13) middle235grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle236 : PortOrder.Middle (edge g1594) 27 13 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1594) middle236grade 27 13 13 {0}
    [(1,0,false,0), (6,0,false,0), (11,0,false,0), (2,1,false,0), (7,6,true,0), (12,11,true,0), (3,2,false,0), (8,7,false,0), (10,7,false,0), (13,12,false,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (14,13,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1594) (edge g13) middle236grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle237 : PortOrder.Middle (edge g1601) 27 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1601) middle237grade 27 11 13 {7}
    [(6,7,false,0), (5,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (10,0,true,0), (2,1,true,0), (11,10,false,0), (3,2,true,0), (12,11,true,0), (14,11,true,0), (13,12,true,0), (4,3,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1601) (edge g13) middle237grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle238 : PortOrder.Middle (edge g1607) 26 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1607) middle238grade 26 12 13 {8}
    [(7,8,false,0), (6,7,true,0), (0,6,false,0), (1,0,true,0), (10,0,true,0), (2,1,true,0), (11,10,false,0), (3,2,true,0), (12,11,true,0), (14,11,true,0), (4,3,false,0), (5,3,false,0), (13,12,true,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1607) (edge g13) middle238grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle239 : PortOrder.Middle (edge g1621) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1621) middle239grade 18 8 9 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (10,7,true,0), (9,8,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1621) (edge g13) middle239grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle240 : PortOrder.Middle (edge g1627) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1627) middle240grade 20 9 10 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (11,8,true,0), (10,9,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1627) (edge g13) middle240grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle241 : PortOrder.Middle (edge g1632) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1632) middle241grade 24 11 13 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (9,0,true,0), (7,6,false,0), (10,9,false,0), (8,7,true,0), (11,10,true,0), (12,11,false,0), (13,10,true,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1632) (edge g13) middle241grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle242 : PortOrder.Middle (edge g1639) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1639) middle242grade 27 11 14 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (10,0,true,0), (7,6,false,0), (11,10,false,0), (8,7,true,0), (9,7,true,0), (12,11,true,0), (14,11,true,0), (13,12,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1639) (edge g13) middle242grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle243 : PortOrder.Middle (edge g1643) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1643) middle243grade 26 10 13 {3}
    [(2,3,false,0), (1,2,false,0), (0,1,false,0), (6,0,true,0), (10,0,true,0), (7,6,false,0), (11,10,false,0), (8,7,true,0), (12,11,true,0), (14,11,true,0), (9,8,false,0), (13,12,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1643) (edge g13) middle243grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1652 : Universal (edge g1652) 16 :=
  LeafCertificates.relabel g1652 PortBatch.g579 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg579) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
