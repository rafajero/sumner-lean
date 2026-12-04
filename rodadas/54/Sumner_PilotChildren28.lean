import Sumner_PilotChildren27

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1043 : Universal (edge g1043) 6 :=
  combine_pieces g1043 g1036 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg1036) (by exact @boundg2) (by decide) (by decide)

def g1042p2 : Rule (edge g1042) :=
  labelled_rule g1042 g10 g1043 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg1043) (by decide) (by decide)

theorem boundg1042 : Universal (edge g1042) 8 :=
  by_window ([g1042p0, g1042p2] : List (Rule (edge g1042))).get 8 0 4 (by decide) (by decide)

def g1041p4 : Rule (edge g1041) :=
  labelled_rule g1041 g10 g1042 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg1042) (by decide) (by decide)

theorem boundg1041 : Universal (edge g1041) 10 :=
  by_window ([g1041p0, g1041p4] : List (Rule (edge g1041))).get 10 0 5 (by decide) (by decide)

def g1038p3 : Rule (edge g1038) :=
  labelled_rule g1038 g1041 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg1041) (by exact @boundg10) (by decide) (by decide)

def g1044 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0), (6,7)]

noncomputable def middle253grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle253 : PortOrder.Middle (edge g1044) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1044) middle253grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,false,0), (7,6,true,0), (4,2,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1044) (edge g2) middle253grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1044p2 : Rule (edge g1044) :=
  labelled_rule g1044 g10 g1039 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg1039) (by decide) (by decide)

def g1045 : Edges 6 := [(1,2), (1,3), (4,0), (4,5)]

theorem boundg1045 : Universal (edge g1045) 7 :=
  combine_pieces g1045 g635 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 4 (by exact @boundg635) (by exact @boundg42) (by decide) (by decide)

def g1044p1 : Rule (edge g1044) :=
  labelled_rule g1044 g1045 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    7 1 (by exact @boundg1045) (by exact @boundg2) (by decide) (by decide)

def g1044p3 : Rule (edge g1044) :=
  labelled_rule g1044 g1042 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg1042) (by exact @boundg10) (by decide) (by decide)

theorem boundg1044 : Universal (edge g1044) 12 :=
  ScoreSeed.by_scores ([g1044p2, g1044p1, g1044p3] : List (Rule (edge g1044))).get 12 5 6 (by decide) middle253

def g1038p5 : Rule (edge g1038) :=
  labelled_rule g1038 g10 g1044 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg10) (by exact @boundg1044) (by decide) (by decide)

theorem boundg1038 : Universal (edge g1038) 13 :=
  ScoreSeed.by_scores ([g1038p2, g1038p1, g1038p3, g1038p5] : List (Rule (edge g1038))).get 13 5 6 (by decide) middle252

def g1034p3 : Rule (edge g1034) :=
  labelled_rule g1034 g1038 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg1038) (by exact @boundg10) (by decide) (by decide)

def g1046 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0), (7,8)]

noncomputable def middle254grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle254 : PortOrder.Middle (edge g1046) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1046) middle254grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (8,7,true,0), (5,2,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1046) (edge g2) middle254grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1046p2 : Rule (edge g1046) :=
  labelled_rule g1046 g10 g1035 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg1035) (by decide) (by decide)

def g1047 : Edges 7 := [(1,2), (1,3), (1,4), (5,0), (5,6)]

theorem boundg1047 : Universal (edge g1047) 8 :=
  combine_pieces g1047 g49 g635 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    6 4 (by exact @boundg49) (by exact @boundg635) (by decide) (by decide)

def g1046p1 : Rule (edge g1046) :=
  labelled_rule g1046 g1047 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg1047) (by exact @boundg2) (by decide) (by decide)

def g1046p3 : Rule (edge g1046) :=
  labelled_rule g1046 g1044 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg1044) (by exact @boundg10) (by decide) (by decide)

theorem boundg1046 : Universal (edge g1046) 14 :=
  ScoreSeed.by_scores ([g1046p2, g1046p1, g1046p3] : List (Rule (edge g1046))).get 14 6 7 (by decide) middle254

def g1034p6 : Rule (edge g1034) :=
  labelled_rule g1034 g10 g1046 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg10) (by exact @boundg1046) (by decide) (by decide)

theorem boundg1034 : Universal (edge g1034) 15 :=
  ScoreSeed.by_scores ([g1034p2, g1034p1, g1034p3, g1034p6] : List (Rule (edge g1034))).get 15 6 7 (by decide) middle251

theorem boundg1033 : Universal (edge g1033) 17 :=
  combine_pieces g1033 g1034 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 7 (by exact @boundg1034) (by exact @boundg4) (by decide) (by decide)

def g1032p1 : Rule (edge g1032) :=
  labelled_rule g1032 g1033 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg1033) (by exact @boundg2) (by decide) (by decide)

def g1048 : Edges 15 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (13,14)]

def g1049 : Edges 12 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (10,11)]

noncomputable def middle255grade : Fin 12 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle255 : PortOrder.Middle (edge g1049) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1049) middle255grade 18 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (10,0,false,0), (11,10,true,0), (2,1,true,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1049) (edge g2) middle255grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1050 : Edges 10 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0), (8,9)]

theorem boundg1050 : Universal (edge g1050) 10 :=
  combine_pieces g1050 g4 g1036 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg1036) (by decide) (by decide)

def g1049p3 : Rule (edge g1049) :=
  labelled_rule g1049 g1050 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg1050) (by exact @boundg2) (by decide) (by decide)

def g1051 : Edges 10 := [(0,1), (0,3), (1,2), (3,7), (8,0), (8,9)]

def g1052 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,0), (5,6)]

def g1052p0 : Rule (edge g1052) :=
  labelled_rule g1052 g9 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg54) (by decide) (by decide)

def g1053 : Edges 6 := [(0,1), (0,3), (1,2), (3,4)]

theorem boundg1053 : Universal (edge g1053) 6 :=
  combine_pieces g1053 g57 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg57) (by exact @boundg2) (by decide) (by decide)

def g1052p5 : Rule (edge g1052) :=
  labelled_rule g1052 g10 g1053 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg1053) (by decide) (by decide)

theorem boundg1052 : Universal (edge g1052) 8 :=
  by_window ([g1052p0, g1052p5] : List (Rule (edge g1052))).get 8 0 4 (by decide) (by decide)

theorem boundg1051 : Universal (edge g1051) 10 :=
  combine_pieces g1051 g1052 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg1052) (by exact @boundg7) (by decide) (by decide)

def g1049p4 : Rule (edge g1049) :=
  labelled_rule g1049 g2 g1051 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg1051) (by decide) (by decide)

def g1054 : Edges 11 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0), (9,10)]

noncomputable def middle256grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle256 : PortOrder.Middle (edge g1054) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1054) middle256grade 16 7 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (9,0,false,0), (10,9,true,0), (1,0,true,0), (8,2,true,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1054) (edge g2) middle256grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1055 : Edges 9 := [(0,1), (2,3), (2,4), (2,5), (6,2), (7,0), (7,8)]

theorem boundg1055 : Universal (edge g1055) 9 :=
  combine_pieces g1055 g4 g781 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    7 4 (by exact @boundg4) (by exact @boundg781) (by decide) (by decide)

def g1054p2 : Rule (edge g1054) :=
  labelled_rule g1054 g1055 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg1055) (by exact @boundg2) (by decide) (by decide)

def g1056 : Edges 9 := [(0,1), (0,2), (2,6), (7,0), (7,8)]

def g1057 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (4,5)]

def g1057p0 : Rule (edge g1057) :=
  labelled_rule g1057 g9 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg62) (by decide) (by decide)

def g1058 : Edges 5 := [(0,1), (0,2), (2,3)]

theorem boundg1058 : Universal (edge g1058) 5 :=
  combine_pieces g1058 g497 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg497) (by exact @boundg2) (by decide) (by decide)

def g1057p4 : Rule (edge g1057) :=
  labelled_rule g1057 g10 g1058 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg1058) (by decide) (by decide)

theorem boundg1057 : Universal (edge g1057) 7 :=
  by_window ([g1057p0, g1057p4] : List (Rule (edge g1057))).get 7 0 3 (by decide) (by decide)

theorem boundg1056 : Universal (edge g1056) 9 :=
  combine_pieces g1056 g1057 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg1057) (by exact @boundg7) (by decide) (by decide)

def g1054p3 : Rule (edge g1054) :=
  labelled_rule g1054 g2 g1056 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg1056) (by decide) (by decide)

def g1054p1 : Rule (edge g1054) :=
  labelled_rule g1054 g1034 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg1034) (by exact @boundg10) (by decide) (by decide)

def g1059 : Edges 10 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9)]

noncomputable def middle257grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle257 : PortOrder.Middle (edge g1059) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1059) middle257grade 15 7 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (8,0,false,0), (9,8,true,0), (1,0,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1059) (edge g2) middle257grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1060 : Edges 8 := [(0,1), (2,3), (2,4), (2,5), (6,0), (6,7)]

theorem boundg1060 : Universal (edge g1060) 8 :=
  combine_pieces g1060 g49 g781 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3]).get
    6 4 (by exact @boundg49) (by exact @boundg781) (by decide) (by decide)

def g1059p2 : Rule (edge g1059) :=
  labelled_rule g1059 g1060 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg1060) (by exact @boundg2) (by decide) (by decide)

def g1059p3 : Rule (edge g1059) :=
  labelled_rule g1059 g10 g1056 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg1056) (by decide) (by decide)

def g1059p1 : Rule (edge g1059) :=
  labelled_rule g1059 g1046 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg1046) (by exact @boundg10) (by decide) (by decide)

theorem boundg1059 : Universal (edge g1059) 15 :=
  ScoreSeed.by_scores ([g1059p2, g1059p3, g1059p1] : List (Rule (edge g1059))).get 15 7 8 (by decide) middle257

def g1054p7 : Rule (edge g1054) :=
  labelled_rule g1054 g10 g1059 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg10) (by exact @boundg1059) (by decide) (by decide)

theorem boundg1054 : Universal (edge g1054) 16 :=
  ScoreSeed.by_scores ([g1054p2, g1054p3, g1054p1, g1054p7] : List (Rule (edge g1054))).get 16 7 8 (by decide) middle256

def g1049p2 : Rule (edge g1049) :=
  labelled_rule g1049 g1054 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg1054) (by exact @boundg10) (by decide) (by decide)

def g1061 : Edges 11 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0), (9,10)]

noncomputable def middle258grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle258 : PortOrder.Middle (edge g1061) 17 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1061) middle258grade 17 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (9,0,false,0), (10,9,true,0), (2,1,true,0), (8,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1061) (edge g2) middle258grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1062 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0), (7,8)]

theorem boundg1062 : Universal (edge g1062) 9 :=
  combine_pieces g1062 g49 g1036 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @boundg49) (by exact @boundg1036) (by decide) (by decide)

def g1061p3 : Rule (edge g1061) :=
  labelled_rule g1061 g1062 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg1062) (by exact @boundg2) (by decide) (by decide)

def g1061p4 : Rule (edge g1061) :=
  labelled_rule g1061 g10 g1051 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg1051) (by decide) (by decide)

def g1061p2 : Rule (edge g1061) :=
  labelled_rule g1061 g1059 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg1059) (by exact @boundg10) (by decide) (by decide)

theorem boundg1061 : Universal (edge g1061) 17 :=
  ScoreSeed.by_scores ([g1061p3, g1061p4, g1061p2] : List (Rule (edge g1061))).get 17 8 9 (by decide) middle258

def g1049p8 : Rule (edge g1049) :=
  labelled_rule g1049 g10 g1061 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg10) (by exact @boundg1061) (by decide) (by decide)

theorem boundg1049 : Universal (edge g1049) 18 :=
  ScoreSeed.by_scores ([g1049p3, g1049p4, g1049p2, g1049p8] : List (Rule (edge g1049))).get 18 8 9 (by decide) middle255

theorem boundg1048 : Universal (edge g1048) 18 :=
  combine_pieces g1048 g1049 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 3 (by exact @boundg1049) (by exact @boundg7) (by decide) (by decide)

def g1032p2 : Rule (edge g1032) :=
  labelled_rule g1032 g2 g1048 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @boundg2) (by exact @boundg1048) (by decide) (by decide)

def g1063 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (14,15)]

noncomputable def middle259grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle259 : PortOrder.Middle (edge g1063) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1063) middle259grade 26 11 14 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (14,0,false,0), (2,1,false,0), (15,14,true,0), (3,2,true,0), (4,2,true,0), (13,7,true,0), (6,1,true,0), (5,2,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1063) (edge g2) middle259grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1064 : Edges 14 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (12,13)]

theorem boundg1064 : Universal (edge g1064) 15 :=
  combine_pieces g1064 g1034 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 5 (by exact @boundg1034) (by exact @boundg18) (by decide) (by decide)

def g1063p1 : Rule (edge g1063) :=
  labelled_rule g1063 g1064 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 1 (by exact @boundg1064) (by exact @boundg2) (by decide) (by decide)

def g1065 : Edges 13 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

theorem boundg1065 : Universal (edge g1065) 15 :=
  combine_pieces g1065 g93 g79 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @boundg93) (by exact @boundg79) (by decide) (by decide)

def g1063p0 : Rule (edge g1063) :=
  labelled_rule g1063 g9 g1065 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 15 (by exact @boundg9) (by exact @boundg1065) (by decide) (by decide)

def g1066 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8)]

def g1067 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8)]

noncomputable def middle260grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]).get

theorem middle260 : PortOrder.Middle (edge g1067) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1067) middle260grade 22 9 11 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (13,7,true,0), (6,1,true,0), (12,8,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1067) (edge g2) middle260grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1068 : Edges 12 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,11)]

def g1069 : Edges 9 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8)]

noncomputable def middle261grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle261 : PortOrder.Middle (edge g1069) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1069) middle261grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1069) (edge g2) middle261grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1069p0 : Rule (edge g1069) :=
  labelled_rule g1069 g10 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg78) (by decide) (by decide)

def g1070 : Edges 7 := [(0,5), (1,2), (1,3), (4,1), (5,6)]

theorem boundg1070 : Universal (edge g1070) 7 :=
  combine_pieces g1070 g18 g181 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    5 3 (by exact @boundg18) (by exact @boundg181) (by decide) (by decide)

def g1069p1 : Rule (edge g1069) :=
  labelled_rule g1069 g1070 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg1070) (by exact @boundg2) (by decide) (by decide)

def g1069p2 : Rule (edge g1069) :=
  labelled_rule g1069 g2 g500 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg500) (by decide) (by decide)

def g1071 : Edges 8 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7)]

noncomputable def middle262grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle262 : PortOrder.Middle (edge g1071) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1071) middle262grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (7,6,true,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1071) (edge g2) middle262grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1071p0 : Rule (edge g1071) :=
  labelled_rule g1071 g10 g85 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg85) (by decide) (by decide)

def g1072 : Edges 6 := [(0,4), (1,2), (3,1), (4,5)]

theorem boundg1072 : Universal (edge g1072) 6 :=
  combine_pieces g1072 g181 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    3 3 (by exact @boundg181) (by exact @boundg30) (by decide) (by decide)

def g1071p1 : Rule (edge g1071) :=
  labelled_rule g1071 g1072 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg1072) (by exact @boundg2) (by decide) (by decide)

def g1071p2 : Rule (edge g1071) :=
  labelled_rule g1071 g2 g506 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg506) (by decide) (by decide)

def g1073 : Edges 7 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,6)]

noncomputable def middle263grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle263 : PortOrder.Middle (edge g1073) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1073) middle263grade 9 4 4 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,false,0), (6,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1073) (edge g2) middle263grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1074 : Edges 6 := [(0,3), (1,0), (2,1), (4,5)]

theorem boundg1074 : Universal (edge g1074) 6 :=
  combine_pieces g1074 g32 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    4 2 (by exact @boundg32) (by exact @boundg9) (by decide) (by decide)

def g1073p0 : Rule (edge g1073) :=
  labelled_rule g1073 g10 g1074 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg1074) (by decide) (by decide)

def g1075 : Edges 5 := [(0,3), (2,1), (3,4)]

theorem boundg1075 : Universal (edge g1075) 5 :=
  combine_pieces g1075 g181 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    3 2 (by exact @boundg181) (by exact @boundg14) (by decide) (by decide)

def g1073p1 : Rule (edge g1073) :=
  labelled_rule g1073 g1075 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg1075) (by exact @boundg2) (by decide) (by decide)

def g1073p2 : Rule (edge g1073) :=
  labelled_rule g1073 g2 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg57) (by decide) (by decide)

def g1076 : Edges 6 := [(0,1), (0,4), (2,1), (3,2), (4,5)]

def g1076p0 : Rule (edge g1076) :=
  labelled_rule g1076 g10 g121 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg121) (by decide) (by decide)

def g1076p2 : Rule (edge g1076) :=
  labelled_rule g1076 g2 g497 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg497) (by decide) (by decide)

theorem boundg1076 : Universal (edge g1076) 8 :=
  by_window ([g1076p0, g1076p2] : List (Rule (edge g1076))).get 8 0 4 (by decide) (by decide)

def g1073p4 : Rule (edge g1073) :=
  labelled_rule g1073 g1076 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    8 0 (by exact @boundg1076) (by exact @boundg10) (by decide) (by decide)

theorem boundg1073 : Universal (edge g1073) 9 :=
  ScoreSeed.by_scores ([g1073p0, g1073p1, g1073p2, g1073p4] : List (Rule (edge g1073))).get 9 4 4 (by decide) middle263

def g1071p3 : Rule (edge g1071) :=
  labelled_rule g1071 g1073 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg1073) (by exact @boundg10) (by decide) (by decide)

theorem boundg1071 : Universal (edge g1071) 10 :=
  ScoreSeed.by_scores ([g1071p0, g1071p1, g1071p2, g1071p3] : List (Rule (edge g1071))).get 10 4 5 (by decide) middle262

def g1069p3 : Rule (edge g1069) :=
  labelled_rule g1069 g1071 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg1071) (by exact @boundg10) (by decide) (by decide)

theorem boundg1069 : Universal (edge g1069) 12 :=
  ScoreSeed.by_scores ([g1069p0, g1069p1, g1069p2, g1069p3] : List (Rule (edge g1069))).get 12 5 6 (by decide) middle261

theorem boundg1068 : Universal (edge g1068) 12 :=
  combine_pieces g1068 g1069 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8]).get
    12 3 (by exact @boundg1069) (by exact @boundg7) (by decide) (by decide)

def g1067p8 : Rule (edge g1067) :=
  labelled_rule g1067 g2 g1068 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg1068) (by decide) (by decide)

def g1077 : Edges 12 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

theorem boundg1077 : Universal (edge g1077) 13 :=
  combine_pieces g1077 g566 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 5 (by exact @boundg566) (by exact @boundg18) (by decide) (by decide)

def g1067p1 : Rule (edge g1067) :=
  labelled_rule g1067 g1077 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg1077) (by exact @boundg2) (by decide) (by decide)

def g1067p0 : Rule (edge g1067) :=
  labelled_rule g1067 g10 g1065 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg10) (by exact @boundg1065) (by decide) (by decide)

def g1078 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
