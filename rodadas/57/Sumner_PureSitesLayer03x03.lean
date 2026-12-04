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
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg976 : Universal (edge g976) 16 :=
  combine_pieces g976 g835 g593 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 6 (by exact @boundg835) (by exact @boundg593) (by decide) (by decide)

theorem boundg979 : Universal (edge g979) 14 :=
  combine_pieces g979 g980 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg980) (by exact @boundg593) (by decide) (by decide)

theorem boundg983 : Universal (edge g983) 12 :=
  combine_pieces g983 g980 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg980) (by exact @boundg92) (by decide) (by decide)

theorem boundg985 : Universal (edge g985) 9 :=
  LeafCertificates.relabel g985 g849 ([1, 0, 3, 2, 8, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg849) (by decide)

theorem boundg993 : Universal (edge g993) 5 :=
  LeafCertificates.relabel g993 g556 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg556) (by decide)

def g992p4 : Rule (edge g992) :=
  labelled_rule g992 g13 g860 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @boundg13) (by exact @boundg860) (by decide) (by decide)

def g994p0 : Rule (edge g994) :=
  labelled_rule g994 g24 g995 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg24) (by exact @boundg995) (by decide) (by decide)

def g994p4 : Rule (edge g994) :=
  labelled_rule g994 g3 g860 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg3) (by exact @boundg860) (by decide) (by decide)

theorem boundg1003 : Universal (edge g1003) 12 :=
  LeafCertificates.relabel g1003 g830 ([0, 6, 1, 2, 3, 4, 5, 7, 8]).get false (by decide) (by decide) (by exact @boundg830) (by decide)

theorem boundg1009 : Universal (edge g1009) 13 :=
  combine_pieces g1009 g873 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inl 9]).get
    13 1 (by exact @boundg873) (by exact @boundg13) (by decide) (by decide)

def g1010p0 : Rule (edge g1010) :=
  labelled_rule g1010 g13 g1013 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 14 (by exact @boundg13) (by exact @boundg1013) (by decide) (by decide)

theorem boundg1015 : Universal (edge g1015) 10 :=
  combine_pieces g1015 g902 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    10 1 (by exact @boundg902) (by exact @boundg13) (by decide) (by decide)

def g1014p0 : Rule (edge g1014) :=
  labelled_rule g1014 g13 g1016 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg13) (by exact @boundg1016) (by decide) (by decide)

noncomputable def site028388366v2 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,2,true,0,LeafCertificates.tail PortBatch.entry028388366.tree 2 true g1017 15 0
    (by exact @PortBatch.case028388366) (by exact @boundg1017) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1020 : Universal (edge g1020) 15 :=
  combine_pieces g1020 g1021 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg1021) (by exact @boundg26) (by decide) (by decide)

theorem boundg1022 : Universal (edge g1022) 15 :=
  combine_pieces g1022 g1023 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg1023) (by exact @boundg593) (by decide) (by decide)

theorem boundg1027 : Universal (edge g1027) 7 :=
  combine_pieces g1027 g1028 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    7 1 (by exact @boundg1028) (by exact @boundg13) (by decide) (by decide)

theorem boundg1029 : Universal (edge g1029) 13 :=
  combine_pieces g1029 g1023 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg1023) (by exact @boundg92) (by decide) (by decide)

theorem boundg1030 : Universal (edge g1030) 15 :=
  combine_pieces g1030 g1021 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg1021) (by exact @boundg24) (by decide) (by decide)

theorem boundg1034 : Universal (edge g1034) 5 :=
  LeafCertificates.relabel g1034 g774 ([2, 0, 1, 4, 3]).get true (by decide) (by decide) (by exact @boundg774) (by decide)

theorem boundg1035 : Universal (edge g1035) 12 :=
  combine_pieces g1035 g1023 g45 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg1023) (by exact @boundg45) (by decide) (by decide)

theorem boundg1036 : Universal (edge g1036) 15 :=
  combine_pieces g1036 g1021 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg1021) (by exact @boundg13) (by decide) (by decide)

theorem boundg1041 : Universal (edge g1041) 12 :=
  combine_pieces g1041 g340 g1042 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg340) (by exact @boundg1042) (by decide) (by decide)

def g1037p2 : Rule (edge g1037) :=
  labelled_rule g1037 g1021 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg1021) (by exact @boundg3) (by decide) (by decide)

theorem boundg1043 : Universal (edge g1043) 9 :=
  combine_pieces g1043 g1044 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    9 2 (by exact @boundg1044) (by exact @boundg24) (by decide) (by decide)

def g1046p0 : Rule (edge g1046) :=
  labelled_rule g1046 g1048 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg1048) (by exact @boundg13) (by decide) (by decide)

theorem boundg1050 : Universal (edge g1050) 8 :=
  combine_pieces g1050 g1051 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg1051) (by exact @boundg13) (by decide) (by decide)

def g1046p3 : Rule (edge g1046) :=
  labelled_rule g1046 g3 g1044 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg1044) (by decide) (by decide)

theorem boundg1059 : Universal (edge g1059) 6 :=
  combine_pieces g1059 g593 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    6 2 (by exact @boundg593) (by exact @boundg24) (by decide) (by decide)

theorem boundg1061 : Universal (edge g1061) 16 :=
  combine_pieces g1061 g1062 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8]).get
    14 7 (by exact @boundg1062) (by exact @boundg340) (by decide) (by decide)

theorem boundg1063 : Universal (edge g1063) 17 :=
  combine_pieces g1063 g1064 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    15 7 (by exact @boundg1064) (by exact @boundg340) (by decide) (by decide)

theorem boundg1069 : Universal (edge g1069) 7 :=
  LeafCertificates.relabel g1069 g449 ([3, 1, 2, 4, 5, 0]).get false (by decide) (by decide) (by exact @boundg449) (by decide)

theorem boundg1070 : Universal (edge g1070) 15 :=
  combine_pieces g1070 g1064 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    15 5 (by exact @boundg1064) (by exact @boundg352) (by decide) (by decide)

def g1078p0 : Rule (edge g1078) :=
  labelled_rule g1078 g1079 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg1079) (by exact @boundg13) (by decide) (by decide)

def g1078p4 : Rule (edge g1078) :=
  labelled_rule g1078 g1080 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg1080) (by exact @boundg3) (by decide) (by decide)

theorem boundg1085 : Universal (edge g1085) 7 :=
  LeafCertificates.relabel g1085 g789 ([3, 1, 0, 2, 4]).get false (by decide) (by decide) (by exact @boundg789) (by decide)

def g1083p3 : Rule (edge g1083) :=
  labelled_rule g1083 g3 g1086 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1086) (by decide) (by decide)

def g1091p0 : Rule (edge g1091) :=
  labelled_rule g1091 g1092 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg1092) (by exact @boundg13) (by decide) (by decide)

theorem boundg1094 : Universal (edge g1094) 15 :=
  combine_pieces g1094 g1064 g222 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    15 5 (by exact @boundg1064) (by exact @boundg222) (by decide) (by decide)

theorem boundg1097 : Universal (edge g1097) 14 :=
  combine_pieces g1097 g1098 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg1098) (by exact @boundg6) (by decide) (by decide)

theorem boundg1103 : Universal (edge g1103) 4 :=
  LeafCertificates.relabel g1103 g557 ([0, 2, 3, 1]).get true (by decide) (by decide) (by exact @boundg557) (by decide)

def g1100p1 : Rule (edge g1100) :=
  labelled_rule g1100 g13 g877 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 8 (by exact @boundg13) (by exact @boundg877) (by decide) (by decide)

theorem boundg1105 : Universal (edge g1105) 6 :=
  LeafCertificates.relabel g1105 g862 ([0, 3, 2, 4, 5, 1]).get true (by decide) (by decide) (by exact @boundg862) (by decide)

theorem boundg1109 : Universal (edge g1109) 4 :=
  LeafCertificates.relabel g1109 g995 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg995) (by decide)

def g1108p3 : Rule (edge g1108) :=
  labelled_rule g1108 g3 g1110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg1110) (by decide) (by decide)

noncomputable def site028388366v15 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,15,false,8,LeafCertificates.tail PortBatch.entry028388366.tree 15 false g1111 24 8
    (by exact @PortBatch.case028388366) (by exact @boundg1111) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028388367v2 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,2,true,0,LeafCertificates.tail PortBatch.entry028388367.tree 2 true g1112 17 0
    (by exact @PortBatch.case028388367) (by exact @boundg1112) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1117 : Universal (edge g1117) 9 :=
  LeafCertificates.relabel g1117 g829 ([2, 1, 0, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg829) (by decide)

theorem boundg1119 : Universal (edge g1119) 13 :=
  LeafCertificates.relabel g1119 g897 ([0, 2, 3, 7, 4, 5, 6, 8, 1]).get true (by decide) (by decide) (by exact @boundg897) (by decide)

theorem boundg1120 : Universal (edge g1120) 17 :=
  combine_pieces g1120 g1121 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @boundg1121) (by exact @boundg26) (by decide) (by decide)

theorem boundg1125 : Universal (edge g1125) 9 :=
  LeafCertificates.relabel g1125 g968 ([2, 1, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg968) (by decide)

theorem boundg1127 : Universal (edge g1127) 17 :=
  combine_pieces g1127 g1121 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg1121) (by exact @boundg24) (by decide) (by decide)

theorem boundg1132 : Universal (edge g1132) 17 :=
  combine_pieces g1132 g1121 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @boundg1121) (by exact @boundg13) (by decide) (by decide)

theorem boundg1136 : Universal (edge g1136) 12 :=
  combine_pieces g1136 g407 g1042 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg407) (by exact @boundg1042) (by decide) (by decide)

def g1133p2 : Rule (edge g1133) :=
  labelled_rule g1133 g1121 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 0 (by exact @boundg1121) (by exact @boundg3) (by decide) (by decide)

def g1144p2 : Rule (edge g1144) :=
  labelled_rule g1144 g3 g1146 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg3) (by exact @boundg1146) (by decide) (by decide)

theorem boundg1147 : Universal (edge g1147) 16 :=
  combine_pieces g1147 g1062 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8]).get
    14 7 (by exact @boundg1062) (by exact @boundg407) (by decide) (by decide)

noncomputable def site028388367v8 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,8,false,0,LeafCertificates.tail PortBatch.entry028388367.tree 8 false g1148 17 0
    (by exact @PortBatch.case028388367) (by exact @boundg1148) (by decide) {8,0,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1151 : Universal (edge g1151) 15 :=
  combine_pieces g1151 g1068 g1152 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg1068) (by exact @boundg1152) (by decide) (by decide)

theorem boundg1153 : Universal (edge g1153) 16 :=
  combine_pieces g1153 g1064 g593 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    15 6 (by exact @boundg1064) (by exact @boundg593) (by decide) (by decide)

theorem boundg1154 : Universal (edge g1154) 16 :=
  combine_pieces g1154 g1155 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg1155) (by exact @boundg6) (by decide) (by decide)

def g1156p0 : Rule (edge g1156) :=
  labelled_rule g1156 g1158 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1158) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028388367v15 : LeafCertificates.Entry :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,15,false,10,LeafCertificates.tail PortBatch.entry028388367.tree 15 false g1160 26 10
    (by exact @PortBatch.case028388367) (by exact @boundg1160) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1164 : Universal (edge g1164) 10 :=
  combine_pieces g1164 g1051 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg1051) (by exact @boundg6) (by decide) (by decide)

def g1168p2 : Rule (edge g1168) :=
  labelled_rule g1168 g1170 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1170) (by exact @boundg3) (by decide) (by decide)

theorem boundg1171 : Universal (edge g1171) 9 :=
  LeafCertificates.relabel g1171 g1146 ([0, 2, 3, 4, 5, 1, 6, 7]).get false (by decide) (by decide) (by exact @boundg1146) (by decide)

def g1172p0 : Rule (edge g1172) :=
  labelled_rule g1172 g1174 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg1174) (by exact @boundg13) (by decide) (by decide)

theorem boundg1177 : Universal (edge g1177) 8 :=
  LeafCertificates.relabel g1177 g1080 ([0, 1, 4, 5, 2, 3, 6, 7]).get false (by decide) (by decide) (by exact @boundg1080) (by decide)

theorem boundg1178 : Universal (edge g1178) 15 :=
  combine_pieces g1178 g1062 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg1062) (by exact @boundg593) (by decide) (by decide)

theorem boundg1182 : Universal (edge g1182) 14 :=
  combine_pieces g1182 g1062 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg1062) (by exact @boundg92) (by decide) (by decide)

def g1185p1 : Rule (edge g1185) :=
  labelled_rule g1185 g1186 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg1186) (by exact @boundg3) (by decide) (by decide)

theorem boundg1195 : Universal (edge g1195) 17 :=
  combine_pieces g1195 g1062 g87 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @boundg1062) (by exact @boundg87) (by decide) (by decide)

noncomputable def site028388368v8 : LeafCertificates.Entry :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,8,false,1,LeafCertificates.tail PortBatch.entry028388368.tree 8 false g1196 18 1
    (by exact @PortBatch.case028388368) (by exact @boundg1196) (by decide) {8,0,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1208 : Universal (edge g1208) 7 :=
  LeafCertificates.relabel g1208 g1028 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @boundg1028) (by decide)

def g1205p1 : Rule (edge g1205) :=
  labelled_rule g1205 g13 g1209 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @boundg13) (by exact @boundg1209) (by decide) (by decide)

def g1210p1 : Rule (edge g1210) :=
  labelled_rule g1210 g13 g1213 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg13) (by exact @boundg1213) (by decide) (by decide)

def g1214p0 : Rule (edge g1214) :=
  labelled_rule g1214 g1174 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg1174) (by exact @boundg3) (by decide) (by decide)

def g1214p1 : Rule (edge g1214) :=
  labelled_rule g1214 g13 g1216 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @boundg13) (by exact @boundg1216) (by decide) (by decide)

def g1219p2 : Rule (edge g1219) :=
  labelled_rule g1219 g1220 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg1220) (by exact @boundg3) (by decide) (by decide)

theorem boundg1230 : Universal (edge g1230) 15 :=
  LeafCertificates.relabel g1230 g1064 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8]).get false (by decide) (by decide) (by exact @boundg1064) (by decide)

theorem boundg1231 : Universal (edge g1231) 16 :=
  combine_pieces g1231 g1232 g87 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @boundg1232) (by exact @boundg87) (by decide) (by decide)

theorem boundg1235 : Universal (edge g1235) 13 :=
  combine_pieces g1235 g1236 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    13 4 (by exact @boundg1236) (by exact @boundg6) (by decide) (by decide)

theorem boundg1237 : Universal (edge g1237) 14 :=
  combine_pieces g1237 g1232 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @boundg1232) (by exact @boundg593) (by decide) (by decide)

theorem boundg1241 : Universal (edge g1241) 11 :=
  LeafCertificates.relabel g1241 g524 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg524) (by decide)

theorem boundg1242 : Universal (edge g1242) 13 :=
  combine_pieces g1242 g1232 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @boundg1232) (by exact @boundg92) (by decide) (by decide)

theorem boundg1247 : Universal (edge g1247) 9 :=
  combine_pieces g1247 g87 g480 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 4 (by exact @boundg87) (by exact @boundg480) (by decide) (by decide)

def g1246p4 : Rule (edge g1246) :=
  labelled_rule g1246 g1248 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg1248) (by exact @boundg3) (by decide) (by decide)

noncomputable def site117865175v0 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,0,true,0,LeafCertificates.tail PortBatch.entry117865175.tree 0 true g1249 17 0
    (by exact @PortBatch.case117865175) (by exact @boundg1249) (by decide) {0,1,8,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site117865175v1 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,1,false,2,LeafCertificates.tail PortBatch.entry117865175.tree 1 false g1250 19 2
    (by exact @PortBatch.case117865175) (by exact @boundg1250) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1254 : Universal (edge g1254) 10 :=
  combine_pieces g1254 g101 g1255 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg101) (by exact @boundg1255) (by decide) (by decide)

def g1252p2 : Rule (edge g1252) :=
  labelled_rule g1252 g3 g1256 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg1256) (by decide) (by decide)

noncomputable def a19 : PortOrder.Rule (edge g1258) :=
  PortOrder.labelled g1258 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g3 g45 g1259 g3) (PortOrder.four_bounds g3 g45 g1259 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg1259) (by exact @boundg3))
    a19roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1258.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g1259 g3) p)) (a19roles e.1) (a19roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1262 : Universal (edge g1262) 16 :=
  combine_pieces g1262 g60 g1259 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    10 10 (by exact @boundg60) (by exact @boundg1259) (by decide) (by decide)

theorem boundg1263 : Universal (edge g1263) 17 :=
  combine_pieces g1263 g1264 g1265 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @boundg1264) (by exact @boundg1265) (by decide) (by decide)

theorem boundg1267 : Universal (edge g1267) 16 :=
  combine_pieces g1267 g1268 g1259 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    10 10 (by exact @boundg1268) (by exact @boundg1259) (by decide) (by decide)

theorem boundg1269 : Universal (edge g1269) 17 :=
  combine_pieces g1269 g1264 g1270 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @boundg1264) (by exact @boundg1270) (by decide) (by decide)

noncomputable def site117865175v8 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,8,false,5,LeafCertificates.tail PortBatch.entry117865175.tree 8 false g1271 22 5
    (by exact @PortBatch.case117865175) (by exact @boundg1271) (by decide) {8,0,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1275 : Universal (edge g1275) 13 :=
  combine_pieces g1275 g95 g1255 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 6 (by exact @boundg95) (by exact @boundg1255) (by decide) (by decide)

def g1273p1 : Rule (edge g1273) :=
  labelled_rule g1273 g3 g1276 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg3) (by exact @boundg1276) (by decide) (by decide)

noncomputable def a20 : PortOrder.Rule (edge g1277) :=
  PortOrder.labelled g1277 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g45 g1278 g3) (PortOrder.four_bounds g3 g45 g1278 g3 (by exact @boundg3) (by exact @boundg45) (by exact @boundg1278) (by exact @boundg3))
    a20roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1277.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g45 g1278 g3) p)) (a20roles e.1) (a20roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1279 : Universal (edge g1279) 22 :=
  LeafCertificates.relabel g1279 g1271 ([0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg1271) (by decide)

theorem boundg1282 : Universal (edge g1282) 18 :=
  combine_pieces g1282 g5 g1283 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 13 (by exact @boundg5) (by exact @boundg1283) (by decide) (by decide)

theorem boundg1288 : Universal (edge g1288) 4 :=
  LeafCertificates.relabel g1288 g945 ([2, 1, 3, 0]).get true (by decide) (by decide) (by exact @boundg945) (by decide)

theorem boundg1293 : Universal (edge g1293) 6 :=
  LeafCertificates.relabel g1293 g1048 ([1, 2, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg1048) (by decide)

def g1297p5 : Rule (edge g1297) :=
  labelled_rule g1297 g1298 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    7 0 (by exact @boundg1298) (by exact @boundg3) (by decide) (by decide)

def g1299p0 : Rule (edge g1299) :=
  labelled_rule g1299 g1300 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1300) (by exact @boundg3) (by decide) (by decide)

theorem boundg1308 : Universal (edge g1308) 14 :=
  combine_pieces g1308 g5 g1309 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg5) (by exact @boundg1309) (by decide) (by decide)

theorem boundg1316 : Universal (edge g1316) 8 :=
  LeafCertificates.relabel g1316 g1306 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg1306) (by decide)

theorem boundg1322 : Universal (edge g1322) 16 :=
  combine_pieces g1322 g5 g1323 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 11 (by exact @boundg5) (by exact @boundg1323) (by decide) (by decide)

def g1325p2 : Rule (edge g1325) :=
  labelled_rule g1325 g3 g1256 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg1256) (by decide) (by decide)

theorem boundg1326 : Universal (edge g1326) 8 :=
  LeafCertificates.relabel g1326 g1265 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg1265) (by decide)

theorem boundg1327 : Universal (edge g1327) 17 :=
  combine_pieces g1327 g5 g1328 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg5) (by exact @boundg1328) (by decide) (by decide)

def g1332p4 : Rule (edge g1332) :=
  labelled_rule g1332 g1333 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg1333) (by exact @boundg3) (by decide) (by decide)

def g1341p5 : Rule (edge g1341) :=
  labelled_rule g1341 g3 g1298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg1298) (by decide) (by decide)

theorem boundg1356 : Universal (edge g1356) 12 :=
  combine_pieces g1356 g5 g1357 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 7 (by exact @boundg5) (by exact @boundg1357) (by decide) (by decide)

theorem boundg1367 : Universal (edge g1367) 16 :=
  combine_pieces g1367 g5 g1368 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg5) (by exact @boundg1368) (by decide) (by decide)

theorem boundg1376 : Universal (edge g1376) 5 :=
  LeafCertificates.relabel g1376 g800 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @boundg800) (by decide)

theorem boundg1377 : Universal (edge g1377) 7 :=
  combine_pieces g1377 g1373 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg1373) (by exact @boundg13) (by decide) (by decide)

def g1375p2 : Rule (edge g1375) :=
  labelled_rule g1375 g92 g1378 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg92) (by exact @boundg1378) (by decide) (by decide)

theorem boundg1383 : Universal (edge g1383) 6 :=
  LeafCertificates.relabel g1383 g614 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg614) (by decide)

def g1385p1 : Rule (edge g1385) :=
  labelled_rule g1385 g3 g1373 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg3) (by exact @boundg1373) (by decide) (by decide)

def g1400p5 : Rule (edge g1400) :=
  labelled_rule g1400 g708 g1402 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg708) (by exact @boundg1402) (by decide) (by decide)

theorem boundg1411 : Universal (edge g1411) 6 :=
  combine_pieces g1411 g1412 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg1412) (by exact @boundg13) (by decide) (by decide)

def g1414p0 : Rule (edge g1414) :=
  labelled_rule g1414 g1416 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg1416) (by exact @boundg3) (by decide) (by decide)

theorem boundg1429 : Universal (edge g1429) 9 :=
  combine_pieces g1429 g1373 g1075 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    7 3 (by exact @boundg1373) (by exact @boundg1075) (by decide) (by decide)

theorem boundg1437 : Universal (edge g1437) 10 :=
  combine_pieces g1437 g1373 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    7 4 (by exact @boundg1373) (by exact @boundg92) (by decide) (by decide)

noncomputable def site125393888v0 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,0,true,0,LeafCertificates.tail PortBatch.entry125393888.tree 0 true g1438 18 0
    (by exact @PortBatch.case125393888) (by exact @boundg1438) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125393888v2 : LeafCertificates.Entry :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,2,false,5,LeafCertificates.tail PortBatch.entry125393888.tree 2 false g1439 22 5
    (by exact @PortBatch.case125393888) (by exact @boundg1439) (by decide) {2,1,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1444 : Universal (edge g1444) 14 :=
  LeafCertificates.relabel g1444 g1300 ([3, 2, 1, 0, 7, 6, 5, 4, 8, 11, 10, 9, 13, 12]).get false (by decide) (by decide) (by exact @boundg1300) (by decide)

noncomputable def a25 : PortOrder.Rule (edge g1459) :=
  PortOrder.labelled g1459 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests g3 g14 g1323 g3) (PortOrder.four_bounds g3 g14 g1323 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1323) (by exact @boundg3))
    a25roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1459.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1323 g3) p)) (a25roles e.1) (a25roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1472p2 : Rule (edge g1472) :=
  labelled_rule g1472 g3 g1473 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg1473) (by decide) (by decide)

theorem boundg1483 : Universal (edge g1483) 7 :=
  LeafCertificates.relabel g1483 g1357 ([5, 6, 3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg1357) (by decide)

theorem boundg1485 : Universal (edge g1485) 3 :=
  LeafCertificates.relabel g1485 g477 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg477) (by decide)

def g1489p1 : Rule (edge g1489) :=
  labelled_rule g1489 g101 g1491 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @boundg101) (by exact @boundg1491) (by decide) (by decide)

theorem boundg1542 : Universal (edge g1542) 12 :=
  LeafCertificates.relabel g1542 g1328 ([0, 1, 2, 3, 4, 7, 6, 5, 9, 8]).get false (by decide) (by decide) (by exact @boundg1328) (by decide)

theorem boundg1566 : Universal (edge g1566) 17 :=
  combine_pieces g1566 g2 g1567 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg2) (by exact @boundg1567) (by decide) (by decide)

def g1573p1 : Rule (edge g1573) :=
  labelled_rule g1573 g23 g1491 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg23) (by exact @boundg1491) (by decide) (by decide)

def g1576p1 : Rule (edge g1576) :=
  labelled_rule g1576 g11 g1491 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @boundg11) (by exact @boundg1491) (by decide) (by decide)

theorem boundg1615 : Universal (edge g1615) 11 :=
  LeafCertificates.relabel g1615 g1368 ([0, 1, 2, 3, 4, 7, 6, 5, 9, 8]).get false (by decide) (by decide) (by exact @boundg1368) (by decide)

theorem boundg1622 : Universal (edge g1622) 10 :=
  combine_pieces g1622 g1373 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg1373) (by exact @boundg14) (by decide) (by decide)

theorem boundg1635 : Universal (edge g1635) 8 :=
  combine_pieces g1635 g1373 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    7 2 (by exact @boundg1373) (by exact @boundg45) (by decide) (by decide)

def g1634p1 : Rule (edge g1634) :=
  labelled_rule g1634 g708 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    5 4 (by exact @boundg708) (by exact @boundg48) (by decide) (by decide)

noncomputable def site125394297v0 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,0,true,0,LeafCertificates.tail PortBatch.entry125394297.tree 0 true g1652 16 0
    (by exact @PortBatch.case125394297) (by exact @boundg1652) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394297v6 : LeafCertificates.Entry :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,6,false,0,LeafCertificates.tail PortBatch.entry125394297.tree 6 false g1655 16 0
    (by exact @PortBatch.case125394297) (by exact @boundg1655) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1669 : Universal (edge g1669) 15 :=
  combine_pieces g1669 g101 g1670 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 11 (by exact @boundg101) (by exact @boundg1670) (by decide) (by decide)

theorem boundg1671 : Universal (edge g1671) 16 :=
  combine_pieces g1671 g1672 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg1672) (by exact @boundg92) (by decide) (by decide)

theorem boundg1677 : Universal (edge g1677) 16 :=
  combine_pieces g1677 g1672 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg1672) (by exact @boundg23) (by decide) (by decide)

noncomputable def site125394306v0 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,0,true,0,LeafCertificates.tail PortBatch.entry125394306.tree 0 true g1688 16 0
    (by exact @PortBatch.case125394306) (by exact @boundg1688) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site125394306v6 : LeafCertificates.Entry :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,6,false,0,LeafCertificates.tail PortBatch.entry125394306.tree 6 false g1690 16 0
    (by exact @PortBatch.case125394306) (by exact @boundg1690) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1696 : Universal (edge g1696) 16 :=
  LeafCertificates.relabel g1696 g1690 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg1690) (by decide)

theorem boundg1703 : Universal (edge g1703) 10 :=
  combine_pieces g1703 g1704 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg1704) (by exact @boundg14) (by decide) (by decide)

theorem boundg1707 : Universal (edge g1707) 8 :=
  LeafCertificates.relabel g1707 g1303 ([5, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg1303) (by decide)

theorem boundg1713 : Universal (edge g1713) 20 :=
  combine_pieces g1713 g1714 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg1714) (by exact @boundg14) (by decide) (by decide)

noncomputable def a39 : PortOrder.Rule (edge g1729) :=
  PortOrder.labelled g1729 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests g3 g14 g1720 g3) (PortOrder.four_bounds g3 g14 g1720 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg1720) (by exact @boundg3))
    a39roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1729.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g1720 g3) p)) (a39roles e.1) (a39roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1734 : Universal (edge g1734) 8 :=
  LeafCertificates.relabel g1734 g1491 ([4, 3, 2, 1, 0, 5]).get true (by decide) (by decide) (by exact @boundg1491) (by decide)

theorem boundg1735 : Universal (edge g1735) 4 :=
  LeafCertificates.relabel g1735 g1378 ([2, 0, 1, 3]).get false (by decide) (by decide) (by exact @boundg1378) (by decide)

theorem boundg1740 : Universal (edge g1740) 6 :=
  combine_pieces g1740 g1741 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4]).get
    5 1 (by exact @boundg1741) (by exact @boundg13) (by decide) (by decide)

theorem boundg1746 : Universal (edge g1746) 7 :=
  combine_pieces g1746 g14 g1075 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg14) (by exact @boundg1075) (by decide) (by decide)

theorem boundg1748 : Universal (edge g1748) 9 :=
  LeafCertificates.relabel g1748 g1309 ([0, 1, 2, 3, 6, 5, 4, 8, 7]).get true (by decide) (by decide) (by exact @boundg1309) (by decide)

theorem boundg1755 : Universal (edge g1755) 11 :=
  LeafCertificates.relabel g1755 g1323 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg1323) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
