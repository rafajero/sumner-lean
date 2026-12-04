import Sumner_PilotChildren28

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def middle264grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle264 : PortOrder.Middle (edge g1078) 19 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1078) middle264grade 19 8 10 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,false,0), (12,6,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1078) (edge g2) middle264grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1078p0 : Rule (edge g1078) :=
  labelled_rule g1078 g10 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg10) (by exact @boundg92) (by decide) (by decide)

def g1079 : Edges 11 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg1079 : Universal (edge g1079) 11 :=
  combine_pieces g1079 g566 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg566) (by exact @boundg30) (by decide) (by decide)

def g1078p1 : Rule (edge g1078) :=
  labelled_rule g1078 g1079 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg1079) (by exact @boundg2) (by decide) (by decide)

def g1080 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

noncomputable def middle265grade : Fin 12 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle265 : PortOrder.Middle (edge g1080) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1080) middle265grade 17 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (3,2,false,0), (11,5,true,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1080) (edge g2) middle265grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1080p0 : Rule (edge g1080) :=
  labelled_rule g1080 g10 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg10) (by exact @boundg98) (by decide) (by decide)

def g1081 : Edges 10 := [(0,1), (1,4), (2,1), (3,2), (5,6), (5,7), (5,8), (9,5)]

theorem boundg1081 : Universal (edge g1081) 10 :=
  combine_pieces g1081 g4 g575 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 5 (by exact @boundg4) (by exact @boundg575) (by decide) (by decide)

def g1080p5 : Rule (edge g1080) :=
  labelled_rule g1080 g1081 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg1081) (by exact @boundg2) (by decide) (by decide)

def g1082 : Edges 11 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

noncomputable def middle266grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]).get

theorem middle266 : PortOrder.Middle (edge g1082) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1082) middle266grade 16 7 8 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1082) (edge g2) middle266grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1083 : Edges 9 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,4)]

theorem boundg1083 : Universal (edge g1083) 9 :=
  combine_pieces g1083 g4 g562 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg4) (by exact @boundg562) (by decide) (by decide)

def g1082p4 : Rule (edge g1082) :=
  labelled_rule g1082 g1083 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0)]).get
    9 1 (by exact @boundg1083) (by exact @boundg2) (by decide) (by decide)

def g1084 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (4,8)]

theorem boundg1084 : Universal (edge g1084) 9 :=
  combine_pieces g1084 g1076 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    8 3 (by exact @boundg1076) (by exact @boundg7) (by decide) (by decide)

def g1082p5 : Rule (edge g1082) :=
  labelled_rule g1082 g2 g1084 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg1084) (by decide) (by decide)

def g1085 : Edges 10 := [(1,0), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg1085 : Universal (edge g1085) 11 :=
  combine_pieces g1085 g93 g122 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 3 (by exact @boundg93) (by exact @boundg122) (by decide) (by decide)

def g1082p0 : Rule (edge g1082) :=
  labelled_rule g1082 g10 g1085 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg10) (by exact @boundg1085) (by decide) (by decide)

def g1086 : Edges 10 := [(0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg1086 : Universal (edge g1086) 11 :=
  combine_pieces g1086 g566 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg566) (by exact @boundg14) (by decide) (by decide)

def g1082p1 : Rule (edge g1082) :=
  labelled_rule g1082 g1086 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg1086) (by exact @boundg10) (by decide) (by decide)

theorem boundg1082 : Universal (edge g1082) 16 :=
  ScoreSeed.by_scores ([g1082p4, g1082p5, g1082p0, g1082p1] : List (Rule (edge g1082))).get 16 7 8 (by decide) middle266

def g1080p4 : Rule (edge g1080) :=
  labelled_rule g1080 g1082 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg1082) (by exact @boundg10) (by decide) (by decide)

def g1087 : Edges 10 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,9)]

theorem boundg1087 : Universal (edge g1087) 10 :=
  combine_pieces g1087 g1073 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6]).get
    9 3 (by exact @boundg1073) (by exact @boundg7) (by decide) (by decide)

def g1080p6 : Rule (edge g1080) :=
  labelled_rule g1080 g2 g1087 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg1087) (by decide) (by decide)

theorem boundg1080 : Universal (edge g1080) 17 :=
  ScoreSeed.by_scores ([g1080p0, g1080p5, g1080p4, g1080p6] : List (Rule (edge g1080))).get 17 7 9 (by decide) middle265

def g1078p3 : Rule (edge g1078) :=
  labelled_rule g1078 g1080 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg1080) (by exact @boundg10) (by decide) (by decide)

def g1088 : Edges 11 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,10)]

theorem boundg1088 : Universal (edge g1088) 11 :=
  combine_pieces g1088 g1071 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg1071) (by exact @boundg7) (by decide) (by decide)

def g1078p7 : Rule (edge g1078) :=
  labelled_rule g1078 g2 g1088 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg1088) (by decide) (by decide)

theorem boundg1078 : Universal (edge g1078) 19 :=
  ScoreSeed.by_scores ([g1078p0, g1078p1, g1078p3, g1078p7] : List (Rule (edge g1078))).get 19 8 10 (by decide) middle264

def g1067p3 : Rule (edge g1067) :=
  labelled_rule g1067 g1078 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg1078) (by exact @boundg10) (by decide) (by decide)

theorem boundg1067 : Universal (edge g1067) 22 :=
  ScoreSeed.by_scores ([g1067p8, g1067p1, g1067p0, g1067p3] : List (Rule (edge g1067))).get 22 9 11 (by decide) middle260

theorem boundg1066 : Universal (edge g1066) 22 :=
  combine_pieces g1066 g1067 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0]).get
    22 1 (by exact @boundg1067) (by exact @boundg2) (by decide) (by decide)

def g1063p14 : Rule (edge g1063) :=
  labelled_rule g1063 g10 g1066 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14)]).get
    0 22 (by exact @boundg10) (by exact @boundg1066) (by decide) (by decide)

def g1089 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (13,14)]

def g1089p0 : Rule (edge g1089) :=
  labelled_rule g1089 g9 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg92) (by decide) (by decide)

def g1090 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (12,13)]

def g1090p0 : Rule (edge g1090) :=
  labelled_rule g1090 g9 g127 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 11 (by exact @boundg9) (by exact @boundg127) (by decide) (by decide)

def g1091 : Edges 13 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (11,12)]

theorem boundg1091 : Universal (edge g1091) 18 :=
  combine_pieces g1091 g1049 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @boundg1049) (by exact @boundg2) (by decide) (by decide)

def g1090p2 : Rule (edge g1090) :=
  labelled_rule g1090 g10 g1091 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg10) (by exact @boundg1091) (by decide) (by decide)

theorem boundg1090 : Universal (edge g1090) 22 :=
  by_window ([g1090p0, g1090p2] : List (Rule (edge g1090))).get 22 0 11 (by decide) (by decide)

def g1089p4 : Rule (edge g1089) :=
  labelled_rule g1089 g10 g1090 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg10) (by exact @boundg1090) (by decide) (by decide)

theorem boundg1089 : Universal (edge g1089) 24 :=
  by_window ([g1089p0, g1089p4] : List (Rule (edge g1089))).get 24 0 12 (by decide) (by decide)

def g1063p3 : Rule (edge g1063) :=
  labelled_rule g1063 g1089 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg1089) (by exact @boundg10) (by decide) (by decide)

theorem boundg1063 : Universal (edge g1063) 26 :=
  ScoreSeed.by_scores ([g1063p1, g1063p0, g1063p14, g1063p3] : List (Rule (edge g1063))).get 26 11 14 (by decide) middle259

def g1032p3 : Rule (edge g1032) :=
  labelled_rule g1032 g1063 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg1063) (by exact @boundg10) (by decide) (by decide)

def g1092 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (14,15)]

noncomputable def middle267grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle267 : PortOrder.Middle (edge g1092) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1092) middle267grade 28 12 16 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (14,0,false,0), (2,1,false,0), (15,14,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1092) (edge g2) middle267grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1093 : Edges 14 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (12,13)]

theorem boundg1093 : Universal (edge g1093) 16 :=
  combine_pieces g1093 g1034 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @boundg1034) (by exact @boundg49) (by decide) (by decide)

def g1092p1 : Rule (edge g1092) :=
  labelled_rule g1092 g1093 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg1093) (by exact @boundg2) (by decide) (by decide)

def g1092p2 : Rule (edge g1092) :=
  labelled_rule g1092 g10 g1048 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg10) (by exact @boundg1048) (by decide) (by decide)

def g1092p0 : Rule (edge g1092) :=
  labelled_rule g1092 g9 g1031 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 17 (by exact @boundg9) (by exact @boundg1031) (by decide) (by decide)

def g1094 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (13,14)]

noncomputable def middle268grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle268 : PortOrder.Middle (edge g1094) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1094) middle268grade 26 11 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (13,0,false,0), (2,1,false,0), (14,13,true,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1094) (edge g2) middle268grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1095 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0), (11,12)]

def g1096 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0), (8,9)]

def g1096p0 : Rule (edge g1096) :=
  labelled_rule g1096 g9 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg90) (by decide) (by decide)

def g1097 : Edges 9 := [(0,1), (0,5), (1,4), (5,6), (7,0), (7,8)]

theorem boundg1097 : Universal (edge g1097) 9 :=
  combine_pieces g1097 g1052 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg1052) (by exact @boundg8) (by decide) (by decide)

def g1096p2 : Rule (edge g1096) :=
  labelled_rule g1096 g10 g1097 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg1097) (by decide) (by decide)

theorem boundg1096 : Universal (edge g1096) 14 :=
  by_window ([g1096p0, g1096p2] : List (Rule (edge g1096))).get 14 0 7 (by decide) (by decide)

theorem boundg1095 : Universal (edge g1095) 14 :=
  combine_pieces g1095 g1096 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg1096) (by exact @boundg7) (by decide) (by decide)

def g1094p7 : Rule (edge g1094) :=
  labelled_rule g1094 g2 g1095 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg1095) (by decide) (by decide)

def g1098 : Edges 13 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (11,12)]

theorem boundg1098 : Universal (edge g1098) 15 :=
  combine_pieces g1098 g1034 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg1034) (by exact @boundg42) (by decide) (by decide)

def g1094p1 : Rule (edge g1094) :=
  labelled_rule g1094 g1098 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg1098) (by exact @boundg2) (by decide) (by decide)

def g1099 : Edges 14 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (12,13)]

theorem boundg1099 : Universal (edge g1099) 18 :=
  combine_pieces g1099 g1049 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg1049) (by exact @boundg8) (by decide) (by decide)

def g1094p2 : Rule (edge g1094) :=
  labelled_rule g1094 g10 g1099 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg10) (by exact @boundg1099) (by decide) (by decide)

def g1094p3 : Rule (edge g1094) :=
  labelled_rule g1094 g1090 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg1090) (by exact @boundg10) (by decide) (by decide)

theorem boundg1094 : Universal (edge g1094) 26 :=
  ScoreSeed.by_scores ([g1094p7, g1094p1, g1094p2, g1094p3] : List (Rule (edge g1094))).get 26 11 13 (by decide) middle268

def g1092p3 : Rule (edge g1092) :=
  labelled_rule g1092 g1094 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 0 (by exact @boundg1094) (by exact @boundg10) (by decide) (by decide)

theorem boundg1092 : Universal (edge g1092) 28 :=
  ScoreSeed.by_scores ([g1092p1, g1092p2, g1092p0, g1092p3] : List (Rule (edge g1092))).get 28 12 16 (by decide) middle267

def g1032p6 : Rule (edge g1032) :=
  labelled_rule g1032 g10 g1092 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @boundg10) (by exact @boundg1092) (by decide) (by decide)

noncomputable def a21roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a21 : PortOrder.Rule (edge g1032) :=
  PortOrder.labelled g1032 (PortOrder.four 2 7 5 1) (PortOrder.four 2 11 7 1) (PortOrder.four 14 11 14 15)
    (PortOrder.forests g9 g93 g4 g2) (PortOrder.four_bounds g9 g93 g4 g2 (by exact @boundg9) (by exact @boundg93) (by exact @boundg4) (by exact @boundg2))
    a21roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g1032.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g93 g4 g2) p)) (a21roles e.1) (a21roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case15Out : Universal (edge g1032) 32 :=
  PortOrder.by_crossing ([g1032p1, g1032p2, g1032p3, g1032p6] : List (Rule (edge g1032))).get ([a21] : List (PortOrder.Rule (edge g1032))).get 32 16 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
