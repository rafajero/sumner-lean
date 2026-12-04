import Sumner_LeafCertificates
import Sumner_PureSites02
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g863p1 : Rule (edge g863) :=
  labelled_rule g863 g850 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg850) (by exact @boundg3) (by decide) (by decide)

def g866p1 : Rule (edge g866) :=
  labelled_rule g866 g846 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg846) (by exact @boundg3) (by decide) (by decide)

def g868p8 : Rule (edge g868) :=
  labelled_rule g868 g870 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg870) (by exact @boundg3) (by decide) (by decide)

def g871p9 : Rule (edge g871) :=
  labelled_rule g871 g13 g872 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 13 (by exact @boundg13) (by exact @boundg872) (by decide) (by decide)

def g875p2 : Rule (edge g875) :=
  labelled_rule g875 g6 g876 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg6) (by exact @boundg876) (by decide) (by decide)

def g878p1 : Rule (edge g878) :=
  labelled_rule g878 g881 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg881) (by exact @boundg13) (by decide) (by decide)

def g882p1 : Rule (edge g882) :=
  labelled_rule g882 g884 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg884) (by exact @boundg13) (by decide) (by decide)

def g885p1 : Rule (edge g885) :=
  labelled_rule g885 g887 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg887) (by exact @boundg13) (by decide) (by decide)

theorem boundg888 : Universal (edge g888) 16 :=
  ScoreSeed.by_scores ([g888p0, g888p4, g888p2] : List (Rule (edge g888))).get 16 6 8 (by decide) middle142

def g891p0 : Rule (edge g891) :=
  labelled_rule g891 g13 g892 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg892) (by decide) (by decide)

theorem boundg894 : Universal (edge g894) 14 :=
  ScoreSeed.by_scores ([g894p3, g894p4, g894p2] : List (Rule (edge g894))).get 14 5 7 (by decide) middle144

def g898p1 : Rule (edge g898) :=
  labelled_rule g898 g884 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg884) (by exact @boundg3) (by decide) (by decide)

def g900p7 : Rule (edge g900) :=
  labelled_rule g900 g13 g901 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg13) (by exact @boundg901) (by decide) (by decide)

def g900p1 : Rule (edge g900) :=
  labelled_rule g900 g881 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg881) (by exact @boundg3) (by decide) (by decide)

def g904p7 : Rule (edge g904) :=
  labelled_rule g904 g905 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg905) (by exact @boundg3) (by decide) (by decide)

def g909p8 : Rule (edge g909) :=
  labelled_rule g909 g911 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg911) (by exact @boundg3) (by decide) (by decide)

def g909p0 : Rule (edge g909) :=
  labelled_rule g909 g24 g912 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 14 (by exact @boundg24) (by exact @boundg912) (by decide) (by decide)

def g913p7 : Rule (edge g913) :=
  labelled_rule g913 g915 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg915) (by exact @boundg3) (by decide) (by decide)

def g913p0 : Rule (edge g913) :=
  labelled_rule g913 g24 g916 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg24) (by exact @boundg916) (by decide) (by decide)

def g917p0 : Rule (edge g917) :=
  labelled_rule g917 g24 g918 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 11 (by exact @boundg24) (by exact @boundg918) (by decide) (by decide)

def g917p1 : Rule (edge g917) :=
  labelled_rule g917 g919 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg919) (by exact @boundg13) (by decide) (by decide)

theorem boundg926 : Universal (edge g926) 7 :=
  LeafCertificates.relabel g926 g792 ([5, 6, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg792) (by decide)

theorem boundg928 : Universal (edge g928) 6 :=
  LeafCertificates.relabel g928 g795 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg795) (by decide)

theorem boundg930 : Universal (edge g930) 5 :=
  LeafCertificates.relabel g930 g798 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg798) (by decide)

def g929p4 : Rule (edge g929) :=
  labelled_rule g929 g3 g931 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg931) (by decide) (by decide)

def g932p1 : Rule (edge g932) :=
  labelled_rule g932 g919 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg919) (by exact @boundg3) (by decide) (by decide)

def g934p0 : Rule (edge g934) :=
  labelled_rule g934 g24 g935 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg24) (by exact @boundg935) (by decide) (by decide)

def g938p0 : Rule (edge g938) :=
  labelled_rule g938 g24 g939 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 7 (by exact @boundg24) (by exact @boundg939) (by decide) (by decide)

theorem boundg943 : Universal (edge g943) 7 :=
  LeafCertificates.relabel g943 g939 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @boundg939) (by decide)

def g946p9 : Rule (edge g946) :=
  labelled_rule g946 g24 g948 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inr (.inl 11)]).get
    2 13 (by exact @boundg24) (by exact @boundg948) (by decide) (by decide)

def g950p1 : Rule (edge g950) :=
  labelled_rule g950 g953 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg953) (by exact @boundg13) (by decide) (by decide)

def g954p1 : Rule (edge g954) :=
  labelled_rule g954 g957 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg957) (by exact @boundg13) (by decide) (by decide)

def g958p6 : Rule (edge g958) :=
  labelled_rule g958 g24 g959 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8)]).get
    2 9 (by exact @boundg24) (by exact @boundg959) (by decide) (by decide)

def g958p1 : Rule (edge g958) :=
  labelled_rule g958 g957 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg957) (by exact @boundg3) (by decide) (by decide)

def g961p7 : Rule (edge g961) :=
  labelled_rule g961 g24 g962 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9)]).get
    2 10 (by exact @boundg24) (by exact @boundg962) (by decide) (by decide)

def g961p1 : Rule (edge g961) :=
  labelled_rule g961 g953 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg953) (by exact @boundg3) (by decide) (by decide)

def g964p7 : Rule (edge g964) :=
  labelled_rule g964 g966 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg966) (by exact @boundg3) (by decide) (by decide)

theorem boundg967 : Universal (edge g967) 15 :=
  combine_pieces g967 g968 g640 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 9 (by exact @boundg968) (by exact @boundg640) (by decide) (by decide)

theorem boundg975 : Universal (edge g975) 7 :=
  LeafCertificates.relabel g975 g721 ([4, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg721) (by decide)

def g973p8 : Rule (edge g973) :=
  labelled_rule g973 g976 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg976) (by exact @boundg3) (by decide) (by decide)

def g977p1 : Rule (edge g977) :=
  labelled_rule g977 g979 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg979) (by exact @boundg13) (by decide) (by decide)

def g981p1 : Rule (edge g981) :=
  labelled_rule g981 g983 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg983) (by exact @boundg13) (by decide) (by decide)

def g984p0 : Rule (edge g984) :=
  labelled_rule g984 g24 g985 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg24) (by exact @boundg985) (by decide) (by decide)

theorem boundg987 : Universal (edge g987) 8 :=
  LeafCertificates.relabel g987 g864 ([1, 0, 2, 7, 4, 3, 5, 6]).get true (by decide) (by decide) (by exact @boundg864) (by decide)

theorem boundg989 : Universal (edge g989) 7 :=
  LeafCertificates.relabel g989 g856 ([1, 0, 6, 3, 2, 4, 5]).get true (by decide) (by decide) (by exact @boundg856) (by decide)

def g992p0 : Rule (edge g992) :=
  labelled_rule g992 g24 g993 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg24) (by exact @boundg993) (by decide) (by decide)

theorem boundg994 : Universal (edge g994) 9 :=
  by_window ([g994p0, g994p4] : List (Rule (edge g994))).get 9 0 4 (by decide) (by decide)

def g996p1 : Rule (edge g996) :=
  labelled_rule g996 g983 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg983) (by exact @boundg3) (by decide) (by decide)

def g1001p2 : Rule (edge g1001) :=
  labelled_rule g1001 g3 g1003 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg1003) (by decide) (by decide)

def g1004p1 : Rule (edge g1004) :=
  labelled_rule g1004 g979 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg979) (by exact @boundg3) (by decide) (by decide)

def g1007p9 : Rule (edge g1007) :=
  labelled_rule g1007 g26 g1009 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10)]).get
    3 13 (by exact @boundg26) (by exact @boundg1009) (by decide) (by decide)

def g1014p7 : Rule (edge g1014) :=
  labelled_rule g1014 g26 g1015 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 10 (by exact @boundg26) (by exact @boundg1015) (by decide) (by decide)

def g1018p2 : Rule (edge g1018) :=
  labelled_rule g1018 g1020 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg1020) (by exact @boundg3) (by decide) (by decide)

def g1018p1 : Rule (edge g1018) :=
  labelled_rule g1018 g13 g1022 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @boundg13) (by exact @boundg1022) (by decide) (by decide)

theorem boundg1026 : Universal (edge g1026) 9 :=
  LeafCertificates.relabel g1026 g640 ([3, 1, 0, 2, 4, 5]).get false (by decide) (by decide) (by exact @boundg640) (by decide)

def g1024p1 : Rule (edge g1024) :=
  labelled_rule g1024 g13 g1029 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 13 (by exact @boundg13) (by exact @boundg1029) (by decide) (by decide)

def g1024p2 : Rule (edge g1024) :=
  labelled_rule g1024 g1030 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg1030) (by exact @boundg3) (by decide) (by decide)

def g1031p1 : Rule (edge g1031) :=
  labelled_rule g1031 g13 g1035 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 12 (by exact @boundg13) (by exact @boundg1035) (by decide) (by decide)

def g1031p2 : Rule (edge g1031) :=
  labelled_rule g1031 g1036 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @boundg1036) (by exact @boundg3) (by decide) (by decide)

theorem boundg1040 : Universal (edge g1040) 4 :=
  LeafCertificates.relabel g1040 g634 ([0, 1, 3, 2]).get false (by decide) (by decide) (by exact @boundg634) (by decide)

def g1037p4 : Rule (edge g1037) :=
  labelled_rule g1037 g3 g1041 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg1041) (by decide) (by decide)

def g1037p5 : Rule (edge g1037) :=
  labelled_rule g1037 g1043 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 2 (by exact @boundg1043) (by exact @boundg24) (by decide) (by decide)

def g1046p2 : Rule (edge g1046) :=
  labelled_rule g1046 g1050 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg1050) (by exact @boundg3) (by decide) (by decide)

def g1058p3 : Rule (edge g1058) :=
  labelled_rule g1058 g1059 g24 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5]).get
    6 2 (by exact @boundg1059) (by exact @boundg24) (by decide) (by decide)

def g1052p7 : Rule (edge g1052) :=
  labelled_rule g1052 g3 g1061 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1061) (by decide) (by decide)

noncomputable def site028388366v8 : LeafCertificates.Entry :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,8,false,0,LeafCertificates.tail PortBatch.entry028388366.tree 8 false g1063 17 0
    (by exact @PortBatch.case028388366) (by exact @boundg1063) (by decide) {8,0,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1067 : Universal (edge g1067) 14 :=
  combine_pieces g1067 g1068 g1069 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 7 (by exact @boundg1068) (by exact @boundg1069) (by decide) (by decide)

def g1065p8 : Rule (edge g1065) :=
  labelled_rule g1065 g3 g1070 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg1070) (by decide) (by decide)

theorem boundg1077 : Universal (edge g1077) 5 :=
  LeafCertificates.relabel g1077 g589 ([0, 2, 3, 4, 1]).get true (by decide) (by decide) (by exact @boundg589) (by decide)

theorem boundg1078 : Universal (edge g1078) 14 :=
  by_window ([g1078p0, g1078p4] : List (Rule (edge g1078))).get 14 7 0 (by decide) (by decide)

theorem boundg1084 : Universal (edge g1084) 8 :=
  combine_pieces g1084 g1085 g1075 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    7 3 (by exact @boundg1085) (by exact @boundg1075) (by decide) (by decide)

theorem boundg1089 : Universal (edge g1089) 5 :=
  LeafCertificates.relabel g1089 g804 ([0, 1, 3, 2]).get true (by decide) (by decide) (by exact @boundg804) (by decide)

theorem boundg1093 : Universal (edge g1093) 8 :=
  LeafCertificates.relabel g1093 g1050 ([0, 1, 3, 4, 2, 5, 6]).get false (by decide) (by decide) (by exact @boundg1050) (by decide)

def g1081p8 : Rule (edge g1081) :=
  labelled_rule g1081 g3 g1094 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg1094) (by decide) (by decide)

def g1095p2 : Rule (edge g1095) :=
  labelled_rule g1095 g1097 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1097) (by exact @boundg3) (by decide) (by decide)

theorem boundg1102 : Universal (edge g1102) 8 :=
  combine_pieces g1102 g1103 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3]).get
    4 4 (by exact @boundg1103) (by exact @boundg6) (by decide) (by decide)

def g1104p1 : Rule (edge g1104) :=
  labelled_rule g1104 g13 g1105 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg13) (by exact @boundg1105) (by decide) (by decide)

def g1108p1 : Rule (edge g1108) :=
  labelled_rule g1108 g13 g1109 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg13) (by exact @boundg1109) (by decide) (by decide)

theorem boundg1115 : Universal (edge g1115) 15 :=
  combine_pieces g1115 g1116 g1117 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 9 (by exact @boundg1116) (by exact @boundg1117) (by decide) (by decide)

theorem boundg1118 : Universal (edge g1118) 15 :=
  combine_pieces g1118 g1119 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg1119) (by exact @boundg593) (by decide) (by decide)

def g1113p2 : Rule (edge g1113) :=
  labelled_rule g1113 g1120 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @boundg1120) (by exact @boundg3) (by decide) (by decide)

theorem boundg1124 : Universal (edge g1124) 13 :=
  combine_pieces g1124 g1125 g1027 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5]).get
    9 7 (by exact @boundg1125) (by exact @boundg1027) (by decide) (by decide)

theorem boundg1126 : Universal (edge g1126) 13 :=
  combine_pieces g1126 g1119 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg1119) (by exact @boundg92) (by decide) (by decide)

def g1122p2 : Rule (edge g1122) :=
  labelled_rule g1122 g1127 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 0 (by exact @boundg1127) (by exact @boundg3) (by decide) (by decide)

theorem boundg1130 : Universal (edge g1130) 11 :=
  combine_pieces g1130 g1125 g1034 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4]).get
    9 5 (by exact @boundg1125) (by exact @boundg1034) (by decide) (by decide)

theorem boundg1131 : Universal (edge g1131) 13 :=
  combine_pieces g1131 g1119 g45 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg1119) (by exact @boundg45) (by decide) (by decide)

def g1128p2 : Rule (edge g1128) :=
  labelled_rule g1128 g1132 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg1132) (by exact @boundg3) (by decide) (by decide)

def g1133p4 : Rule (edge g1133) :=
  labelled_rule g1133 g3 g1136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg1136) (by decide) (by decide)

def g1137p7 : Rule (edge g1137) :=
  labelled_rule g1137 g3 g1147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1147) (by decide) (by decide)

def g1149p0 : Rule (edge g1149) :=
  labelled_rule g1149 g1151 g13 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg1151) (by exact @boundg13) (by decide) (by decide)

def g1149p8 : Rule (edge g1149) :=
  labelled_rule g1149 g3 g1153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg1153) (by decide) (by decide)

def g1149p2 : Rule (edge g1149) :=
  labelled_rule g1149 g1154 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1154) (by exact @boundg3) (by decide) (by decide)

def g1162p4 : Rule (edge g1162) :=
  labelled_rule g1162 g1164 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg1164) (by exact @boundg3) (by decide) (by decide)

def g1168p1 : Rule (edge g1168) :=
  labelled_rule g1168 g13 g1171 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @boundg13) (by exact @boundg1171) (by decide) (by decide)

def g1172p2 : Rule (edge g1172) :=
  labelled_rule g1172 g1177 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg1177) (by exact @boundg3) (by decide) (by decide)

def g1165p1 : Rule (edge g1165) :=
  labelled_rule g1165 g13 g1178 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @boundg13) (by exact @boundg1178) (by decide) (by decide)

def g1179p1 : Rule (edge g1179) :=
  labelled_rule g1179 g13 g1182 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @boundg13) (by exact @boundg1182) (by decide) (by decide)

theorem boundg1185 : Universal (edge g1185) 10 :=
  by_window ([g1185p1] : List (Rule (edge g1185))).get 10 5 0 (by decide) (by decide)

def g1188p1 : Rule (edge g1188) :=
  labelled_rule g1188 g3 g1195 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg1195) (by decide) (by decide)

theorem boundg1200 : Universal (edge g1200) 10 :=
  LeafCertificates.relabel g1200 g1164 ([0, 1, 4, 5, 6, 7, 2, 3, 8, 9]).get false (by decide) (by decide) (by exact @boundg1164) (by decide)

theorem boundg1207 : Universal (edge g1207) 9 :=
  combine_pieces g1207 g1208 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg1208) (by exact @boundg6) (by decide) (by decide)

theorem boundg1212 : Universal (edge g1212) 8 :=
  combine_pieces g1212 g1208 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    7 3 (by exact @boundg1208) (by exact @boundg26) (by decide) (by decide)

theorem boundg1219 : Universal (edge g1219) 14 :=
  by_window ([g1219p2] : List (Rule (edge g1219))).get 14 7 0 (by decide) (by decide)

theorem boundg1229 : Universal (edge g1229) 15 :=
  combine_pieces g1229 g1230 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inl 9]).get
    15 4 (by exact @boundg1230) (by exact @boundg6) (by decide) (by decide)

def g1227p1 : Rule (edge g1227) :=
  labelled_rule g1227 g13 g1231 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @boundg13) (by exact @boundg1231) (by decide) (by decide)

def g1233p8 : Rule (edge g1233) :=
  labelled_rule g1233 g1235 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg1235) (by exact @boundg3) (by decide) (by decide)

def g1233p1 : Rule (edge g1233) :=
  labelled_rule g1233 g13 g1237 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @boundg13) (by exact @boundg1237) (by decide) (by decide)

theorem boundg1240 : Universal (edge g1240) 12 :=
  combine_pieces g1240 g1241 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7]).get
    11 4 (by exact @boundg1241) (by exact @boundg6) (by decide) (by decide)

def g1238p1 : Rule (edge g1238) :=
  labelled_rule g1238 g13 g1242 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg13) (by exact @boundg1242) (by decide) (by decide)

def g1246p3 : Rule (edge g1246) :=
  labelled_rule g1246 g3 g1247 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1247) (by decide) (by decide)

def g1252p0 : Rule (edge g1252) :=
  labelled_rule g1252 g1254 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg1254) (by exact @boundg3) (by decide) (by decide)

theorem boundg1258 : Universal (edge g1258) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1258))).get ([a19] : List (PortOrder.Rule (edge g1258))).get 22 11 (by decide) (by decide) (by decide)

def g1260p0 : Rule (edge g1260) :=
  labelled_rule g1260 g1262 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1262) (by exact @boundg3) (by decide) (by decide)

def g1260p1 : Rule (edge g1260) :=
  labelled_rule g1260 g3 g1263 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg1263) (by decide) (by decide)

def g1266p0 : Rule (edge g1266) :=
  labelled_rule g1266 g1267 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1267) (by exact @boundg3) (by decide) (by decide)

def g1266p1 : Rule (edge g1266) :=
  labelled_rule g1266 g3 g1269 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg1269) (by decide) (by decide)

def g1273p0 : Rule (edge g1273) :=
  labelled_rule g1273 g1275 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg1275) (by exact @boundg3) (by decide) (by decide)

theorem boundg1277 : Universal (edge g1277) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1277))).get ([a20] : List (PortOrder.Rule (edge g1277))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site117865175v12 : LeafCertificates.Entry :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,12,false,5,LeafCertificates.tail PortBatch.entry117865175.tree 12 false g1279 22 5
    (by exact @PortBatch.case117865175) (by exact @boundg1279) (by decide) {12,0,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site124415525v0 : LeafCertificates.Entry :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,0,true,0,LeafCertificates.tail PortBatch.entry124415525.tree 0 true g1282 18 0
    (by exact @PortBatch.case124415525) (by exact @boundg1282) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1292p4 : Rule (edge g1292) :=
  labelled_rule g1292 g1293 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg1293) (by exact @boundg3) (by decide) (by decide)

theorem boundg1297 : Universal (edge g1297) 12 :=
  by_window ([g1297p5, g1297p3] : List (Rule (edge g1297))).get 12 6 0 (by decide) (by decide)

theorem boundg1299 : Universal (edge g1299) 28 :=
  by_window ([g1299p0] : List (Rule (edge g1299))).get 28 14 0 (by decide) (by decide)

noncomputable def a22 : PortOrder.Rule (edge g1302) :=
  PortOrder.labelled g1302 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g3 g1288 g1303 g3) (PortOrder.four_bounds g3 g1288 g1303 g3 (by exact @boundg3) (by exact @boundg1288) (by exact @boundg1303) (by exact @boundg3))
    a22roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1302.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1288 g1303 g3) p)) (a22roles e.1) (a22roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a23 : PortOrder.Rule (edge g1305) :=
  PortOrder.labelled g1305 (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests g3 g1288 g1306 g3) (PortOrder.four_bounds g3 g1288 g1306 g3 (by exact @boundg3) (by exact @boundg1288) (by exact @boundg1306) (by exact @boundg3))
    a23roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1305.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g1288 g1306 g3) p)) (a23roles e.1) (a23roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g1307p0 : Rule (edge g1307) :=
  labelled_rule g1307 g1308 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1308) (by exact @boundg3) (by decide) (by decide)

theorem boundg1315 : Universal (edge g1315) 13 :=
  combine_pieces g1315 g5 g1316 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg5) (by exact @boundg1316) (by decide) (by decide)

theorem boundg1320 : Universal (edge g1320) 14 :=
  LeafCertificates.relabel g1320 g1308 ([0, 1, 2, 3, 4, 13, 9, 10, 11, 12, 6, 7, 8, 5]).get false (by decide) (by decide) (by exact @boundg1308) (by decide)

def g1321p0 : Rule (edge g1321) :=
  labelled_rule g1321 g1322 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg1322) (by exact @boundg3) (by decide) (by decide)

def g1325p1 : Rule (edge g1325) :=
  labelled_rule g1325 g101 g1326 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @boundg101) (by exact @boundg1326) (by decide) (by decide)

noncomputable def site124415537v0 : LeafCertificates.Entry :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,0,true,0,LeafCertificates.tail PortBatch.entry124415537.tree 0 true g1327 17 0
    (by exact @PortBatch.case124415537) (by exact @boundg1327) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1332 : Universal (edge g1332) 8 :=
  by_window ([g1332p4, g1332p2] : List (Rule (edge g1332))).get 8 4 0 (by decide) (by decide)

def g1337p4 : Rule (edge g1337) :=
  labelled_rule g1337 g3 g1293 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg1293) (by decide) (by decide)

theorem boundg1341 : Universal (edge g1341) 11 :=
  by_window ([g1341p5, g1341p4] : List (Rule (edge g1341))).get 11 0 4 (by decide) (by decide)

theorem boundg1344 : Universal (edge g1344) 8 :=
  LeafCertificates.relabel g1344 g1326 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @boundg1326) (by decide)

theorem boundg1346 : Universal (edge g1346) 7 :=
  LeafCertificates.relabel g1346 g1208 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @boundg1208) (by decide)

theorem boundg1350 : Universal (edge g1350) 4 :=
  LeafCertificates.relabel g1350 g1103 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg1103) (by decide)

def g1355p0 : Rule (edge g1355) :=
  labelled_rule g1355 g1356 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg1356) (by exact @boundg3) (by decide) (by decide)

def g1365p1 : Rule (edge g1365) :=
  labelled_rule g1365 g11 g1326 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @boundg11) (by exact @boundg1326) (by decide) (by decide)

noncomputable def site124415561v0 : LeafCertificates.Entry :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,0,true,0,LeafCertificates.tail PortBatch.entry124415561.tree 0 true g1367 16 0
    (by exact @PortBatch.case124415561) (by exact @boundg1367) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg1372 : Universal (edge g1372) 10 :=
  combine_pieces g1372 g1373 g1288 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg1373) (by exact @boundg1288) (by decide) (by decide)

def g1375p3 : Rule (edge g1375) :=
  labelled_rule g1375 g24 g1376 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg24) (by exact @boundg1376) (by decide) (by decide)

def g1375p6 : Rule (edge g1375) :=
  labelled_rule g1375 g3 g1377 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg1377) (by decide) (by decide)

theorem boundg1391 : Universal (edge g1391) 7 :=
  LeafCertificates.relabel g1391 g699 ([5, 6, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg699) (by decide)

theorem boundg1398 : Universal (edge g1398) 6 :=
  LeafCertificates.relabel g1398 g858 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @boundg858) (by decide)

theorem boundg1407 : Universal (edge g1407) 4 :=
  LeafCertificates.relabel g1407 g876 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg876) (by decide)

theorem boundg1410 : Universal (edge g1410) 9 :=
  combine_pieces g1410 g92 g1411 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inr 5]).get
    4 6 (by exact @boundg92) (by exact @boundg1411) (by decide) (by decide)

def g1428p6 : Rule (edge g1428) :=
  labelled_rule g1428 g3 g1429 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg1429) (by decide) (by decide)

def g1436p6 : Rule (edge g1436) :=
  labelled_rule g1436 g3 g1437 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg1437) (by decide) (by decide)

def g1436p1 : Rule (edge g1436) :=
  labelled_rule g1436 g708 g1326 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 8 (by exact @boundg708) (by exact @boundg1326) (by decide) (by decide)

theorem boundg1442 : Universal (edge g1442) 8 :=
  LeafCertificates.relabel g1442 g1316 ([6, 5, 3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg1316) (by decide)

def g1443p0 : Rule (edge g1443) :=
  labelled_rule g1443 g1444 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg1444) (by exact @boundg3) (by decide) (by decide)

theorem boundg1458 : Universal (edge g1458) 5 :=
  LeafCertificates.relabel g1458 g993 ([2, 3, 4, 1, 0]).get false (by decide) (by decide) (by exact @boundg993) (by decide)

theorem boundg1459 : Universal (edge g1459) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g1459))).get ([a25] : List (PortOrder.Rule (edge g1459))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg1461 : Universal (edge g1461) 14 :=
  LeafCertificates.relabel g1461 g1444 ([7, 6, 5, 4, 8, 3, 2, 1, 0, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg1444) (by decide)

theorem boundg1467 : Universal (edge g1467) 17 :=
  combine_pieces g1467 g1326 g1468 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg1326) (by exact @boundg1468) (by decide) (by decide)

noncomputable def a26 : PortOrder.Rule (edge g1472) :=
  PortOrder.labelled g1472 (PortOrder.four 1 0 4 0) (PortOrder.four 1 0 4 0) (PortOrder.four 5 0 4 0)
    (PortOrder.forests g13 g3 g1288 g3) (PortOrder.four_bounds g13 g3 g1288 g3 (by exact @boundg13) (by exact @boundg3) (by exact @boundg1288) (by exact @boundg3))
    a26roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1472.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g3 g1288 g3) p)) (a26roles e.1) (a26roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg1475 : Universal (edge g1475) 7 :=
  LeafCertificates.relabel g1475 g1027 ([5, 2, 1, 0, 4, 3]).get false (by decide) (by decide) (by exact @boundg1027) (by decide)

theorem boundg1479 : Universal (edge g1479) 12 :=
  LeafCertificates.relabel g1479 g1356 ([10, 11, 3, 2, 1, 0, 4, 8, 7, 6, 5, 9]).get true (by decide) (by decide) (by exact @boundg1356) (by decide)

def g1481p0 : Rule (edge g1481) :=
  labelled_rule g1481 g1483 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg1483) (by exact @boundg3) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
