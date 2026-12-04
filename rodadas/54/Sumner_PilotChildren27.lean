import Sumner_PilotChildren26

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g1002p5 : Rule (edge g1002) :=
  labelled_rule g1002 g1003 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11]).get
    13 1 (by exact @boundg1003) (by exact @boundg2) (by decide) (by decide)

def g1006 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle244grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle244 : PortOrder.Middle (edge g1006) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1006) middle244grade 19 7 10 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (3,2,false,0), (11,5,true,0), (12,0,false,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1006) (edge g2) middle244grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1006p0 : Rule (edge g1006) :=
  labelled_rule g1006 g2 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg2) (by exact @boundg98) (by decide) (by decide)

def g1006p1 : Rule (edge g1006) :=
  labelled_rule g1006 g392 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg392) (by exact @boundg2) (by decide) (by decide)

def g1006p3 : Rule (edge g1006) :=
  labelled_rule g1006 g10 g673 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg673) (by decide) (by decide)

def g1006p4 : Rule (edge g1006) :=
  labelled_rule g1006 g837 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg837) (by exact @boundg10) (by decide) (by decide)

theorem boundg1006 : Universal (edge g1006) 19 :=
  ScoreSeed.by_scores ([g1006p0, g1006p1, g1006p3, g1006p4] : List (Rule (edge g1006))).get 19 7 10 (by decide) middle244

def g1002p13 : Rule (edge g1002) :=
  labelled_rule g1002 g10 g1006 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ())]).get
    0 19 (by exact @boundg10) (by exact @boundg1006) (by decide) (by decide)

def g1007 : Edges 13 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,11)]

noncomputable def middle245grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle245 : PortOrder.Middle (edge g1007) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1007) middle245grade 20 9 10 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (11,0,false,0), (2,1,false,0), (12,11,false,0), (3,2,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1007) (edge g2) middle245grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1008 : Edges 11 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,4), (9,0), (10,9)]

def g1009 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (5,4)]

def g1009p0 : Rule (edge g1009) :=
  labelled_rule g1009 g14 g122 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg122) (by decide) (by decide)

def g1009p2 : Rule (edge g1009) :=
  labelled_rule g1009 g2 g729 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg729) (by decide) (by decide)

def g1010 : Edges 5 := [(0,1), (2,1), (3,0), (4,3)]

theorem boundg1010 : Universal (edge g1010) 5 :=
  PortSmall.certified g1010 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 4, 3, 1, 0]).get, ([1, 2, 4, 0, 3]).get, ([4, 2, 1, 3, 0]).get] (by decide) (by decide) (by decide)

def g1009p3 : Rule (edge g1009) :=
  labelled_rule g1009 g10 g1010 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg1010) (by decide) (by decide)

theorem boundg1009 : Universal (edge g1009) 6 :=
  by_window ([g1009p0, g1009p2, g1009p3] : List (Rule (edge g1009))).get 6 0 3 (by decide) (by decide)

theorem boundg1008 : Universal (edge g1008) 11 :=
  combine_pieces g1008 g4 g1009 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 6 (by exact @boundg4) (by exact @boundg1009) (by decide) (by decide)

def g1007p4 : Rule (edge g1007) :=
  labelled_rule g1007 g1008 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    11 1 (by exact @boundg1008) (by exact @boundg2) (by decide) (by decide)

def g1011 : Edges 11 := [(0,1), (0,4), (2,1), (3,2), (4,8), (9,0), (10,9)]

def g1012 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,6)]

def g1012p0 : Rule (edge g1012) :=
  labelled_rule g1012 g14 g121 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg121) (by decide) (by decide)

def g1013 : Edges 7 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,5)]

def g1013p0 : Rule (edge g1013) :=
  labelled_rule g1013 g14 g109 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg109) (by decide) (by decide)

def g1013p2 : Rule (edge g1013) :=
  labelled_rule g1013 g10 g984 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg984) (by decide) (by decide)

theorem boundg1013 : Universal (edge g1013) 8 :=
  by_window ([g1013p0, g1013p2] : List (Rule (edge g1013))).get 8 0 4 (by decide) (by decide)

def g1012p3 : Rule (edge g1012) :=
  labelled_rule g1012 g10 g1013 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg1013) (by decide) (by decide)

theorem boundg1012 : Universal (edge g1012) 10 :=
  by_window ([g1012p0, g1012p3] : List (Rule (edge g1012))).get 10 0 5 (by decide) (by decide)

theorem boundg1011 : Universal (edge g1011) 11 :=
  combine_pieces g1011 g1012 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg1012) (by exact @boundg7) (by decide) (by decide)

def g1007p5 : Rule (edge g1007) :=
  labelled_rule g1007 g2 g1011 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg1011) (by decide) (by decide)

def g1014 : Edges 12 := [(0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,10)]

theorem boundg1014 : Universal (edge g1014) 14 :=
  combine_pieces g1014 g960 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg960) (by exact @boundg14) (by decide) (by decide)

def g1007p1 : Rule (edge g1007) :=
  labelled_rule g1007 g1014 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg1014) (by exact @boundg10) (by decide) (by decide)

def g1015 : Edges 12 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,10)]

noncomputable def middle246grade : Fin 12 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle246 : PortOrder.Middle (edge g1015) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1015) middle246grade 18 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (11,10,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1015) (edge g2) middle246grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1016 : Edges 10 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0), (9,8)]

theorem boundg1016 : Universal (edge g1016) 10 :=
  combine_pieces g1016 g4 g1010 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg1010) (by decide) (by decide)

def g1015p3 : Rule (edge g1015) :=
  labelled_rule g1015 g1016 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg1016) (by exact @boundg2) (by decide) (by decide)

def g1017 : Edges 10 := [(0,1), (0,3), (2,1), (3,7), (8,0), (9,8)]

theorem boundg1017 : Universal (edge g1017) 10 :=
  combine_pieces g1017 g1013 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg1013) (by exact @boundg7) (by decide) (by decide)

def g1015p4 : Rule (edge g1015) :=
  labelled_rule g1015 g2 g1017 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg1017) (by decide) (by decide)

def g1018 : Edges 11 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0), (10,9)]

theorem boundg1018 : Universal (edge g1018) 14 :=
  combine_pieces g1018 g960 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg960) (by exact @boundg2) (by decide) (by decide)

def g1015p1 : Rule (edge g1015) :=
  labelled_rule g1015 g1018 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg1018) (by exact @boundg10) (by decide) (by decide)

def g1015p2 : Rule (edge g1015) :=
  labelled_rule g1015 g10 g981 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg981) (by decide) (by decide)

theorem boundg1015 : Universal (edge g1015) 18 :=
  ScoreSeed.by_scores ([g1015p3, g1015p4, g1015p1, g1015p2] : List (Rule (edge g1015))).get 18 8 9 (by decide) middle246

def g1007p3 : Rule (edge g1007) :=
  labelled_rule g1007 g10 g1015 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg10) (by exact @boundg1015) (by decide) (by decide)

theorem boundg1007 : Universal (edge g1007) 20 :=
  ScoreSeed.by_scores ([g1007p4, g1007p5, g1007p1, g1007p3] : List (Rule (edge g1007))).get 20 9 10 (by decide) middle245

def g1002p4 : Rule (edge g1002) :=
  labelled_rule g1002 g1007 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg1007) (by exact @boundg10) (by decide) (by decide)

theorem boundg1002 : Universal (edge g1002) 21 :=
  ScoreSeed.by_scores ([g1002p0, g1002p5, g1002p13, g1002p4] : List (Rule (edge g1002))).get 21 8 10 (by decide) middle243

def g999p3 : Rule (edge g999) :=
  labelled_rule g999 g1002 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg1002) (by exact @boundg10) (by decide) (by decide)

def g1019 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,12)]

noncomputable def middle247grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle247 : PortOrder.Middle (edge g1019) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1019) middle247grade 21 8 10 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (12,0,false,0), (11,5,true,0), (13,12,false,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1019) (edge g2) middle247grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1019p0 : Rule (edge g1019) :=
  labelled_rule g1019 g14 g127 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 11 (by exact @boundg14) (by exact @boundg127) (by decide) (by decide)

def g1020 : Edges 12 := [(0,1), (1,4), (2,1), (2,3), (5,6), (5,7), (5,8), (9,5), (10,0), (11,10)]

theorem boundg1020 : Universal (edge g1020) 13 :=
  combine_pieces g1020 g4 g968 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg4) (by exact @boundg968) (by decide) (by decide)

def g1019p5 : Rule (edge g1019) :=
  labelled_rule g1019 g1020 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11]).get
    13 1 (by exact @boundg1020) (by exact @boundg2) (by decide) (by decide)

def g1019p2 : Rule (edge g1019) :=
  labelled_rule g1019 g10 g1001 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg10) (by exact @boundg1001) (by decide) (by decide)

def g1021 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,11)]

noncomputable def middle248grade : Fin 13 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle248 : PortOrder.Middle (edge g1021) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1021) middle248grade 20 8 10 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (11,0,false,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,4,true,0), (12,11,false,0), (3,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1021) (edge g2) middle248grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1022 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,8), (9,0), (10,9)]

def g1023 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0), (7,6)]

def g1023p0 : Rule (edge g1023) :=
  labelled_rule g1023 g14 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg105) (by decide) (by decide)

def g1023p2 : Rule (edge g1023) :=
  labelled_rule g1023 g10 g980 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg980) (by decide) (by decide)

theorem boundg1023 : Universal (edge g1023) 10 :=
  by_window ([g1023p0, g1023p2] : List (Rule (edge g1023))).get 10 0 5 (by decide) (by decide)

theorem boundg1022 : Universal (edge g1022) 11 :=
  combine_pieces g1022 g1023 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg1023) (by exact @boundg7) (by decide) (by decide)

def g1021p5 : Rule (edge g1021) :=
  labelled_rule g1021 g2 g1022 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg1022) (by decide) (by decide)

def g1024 : Edges 11 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (8,4), (9,0), (10,9)]

theorem boundg1024 : Universal (edge g1024) 12 :=
  combine_pieces g1024 g4 g1005 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg4) (by exact @boundg1005) (by decide) (by decide)

def g1021p4 : Rule (edge g1021) :=
  labelled_rule g1021 g1024 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg1024) (by exact @boundg2) (by decide) (by decide)

def g1021p2 : Rule (edge g1021) :=
  labelled_rule g1021 g10 g977 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg10) (by exact @boundg977) (by decide) (by decide)

def g1021p3 : Rule (edge g1021) :=
  labelled_rule g1021 g1015 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg1015) (by exact @boundg10) (by decide) (by decide)

theorem boundg1021 : Universal (edge g1021) 20 :=
  ScoreSeed.by_scores ([g1021p5, g1021p4, g1021p2, g1021p3] : List (Rule (edge g1021))).get 20 8 10 (by decide) middle248

def g1019p3 : Rule (edge g1019) :=
  labelled_rule g1019 g1021 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg1021) (by exact @boundg10) (by decide) (by decide)

theorem boundg1019 : Universal (edge g1019) 21 :=
  ScoreSeed.by_scores ([g1019p0, g1019p5, g1019p2, g1019p3] : List (Rule (edge g1019))).get 21 8 10 (by decide) middle247

def g999p4 : Rule (edge g999) :=
  labelled_rule g999 g10 g1019 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg10) (by exact @boundg1019) (by decide) (by decide)

theorem boundg999 : Universal (edge g999) 22 :=
  ScoreSeed.by_scores ([g999p0, g999p1, g999p2, g999p3, g999p4] : List (Rule (edge g999))).get 22 8 11 (by decide) middle242

def g989p3 : Rule (edge g989) :=
  labelled_rule g989 g999 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg999) (by exact @boundg10) (by decide) (by decide)

def g1025 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,13)]

noncomputable def middle249grade : Fin 15 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle249 : PortOrder.Middle (edge g1025) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1025) middle249grade 24 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (13,0,false,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,13,false,0), (12,6,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1025) (edge g2) middle249grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1026 : Edges 13 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,11)]

theorem boundg1026 : Universal (edge g1026) 14 :=
  combine_pieces g1026 g960 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg960) (by exact @boundg42) (by decide) (by decide)

def g1025p1 : Rule (edge g1025) :=
  labelled_rule g1025 g1026 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg1026) (by exact @boundg2) (by decide) (by decide)

def g1027 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0), (12,11)]

theorem boundg1027 : Universal (edge g1027) 14 :=
  combine_pieces g1027 g998 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg998) (by exact @boundg7) (by decide) (by decide)

def g1025p7 : Rule (edge g1025) :=
  labelled_rule g1025 g2 g1027 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg1027) (by decide) (by decide)

def g1028 : Edges 14 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,12)]

theorem boundg1028 : Universal (edge g1028) 18 :=
  combine_pieces g1028 g977 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg977) (by exact @boundg8) (by decide) (by decide)

def g1025p2 : Rule (edge g1025) :=
  labelled_rule g1025 g10 g1028 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg10) (by exact @boundg1028) (by decide) (by decide)

def g1025p3 : Rule (edge g1025) :=
  labelled_rule g1025 g1019 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg1019) (by exact @boundg10) (by decide) (by decide)

theorem boundg1025 : Universal (edge g1025) 24 :=
  ScoreSeed.by_scores ([g1025p1, g1025p7, g1025p2, g1025p3] : List (Rule (edge g1025))).get 24 10 13 (by decide) middle249

def g989p5 : Rule (edge g989) :=
  labelled_rule g989 g10 g1025 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg10) (by exact @boundg1025) (by decide) (by decide)

theorem boundg989 : Universal (edge g989) 26 :=
  ScoreSeed.by_scores ([g989p1, g989p8, g989p3, g989p5] : List (Rule (edge g989))).get 26 11 14 (by decide) middle240

def g958p3 : Rule (edge g958) :=
  labelled_rule g958 g989 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg989) (by exact @boundg10) (by decide) (by decide)

def g1029 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,14)]

noncomputable def middle250grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle250 : PortOrder.Middle (edge g1029) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1029) middle250grade 28 12 16 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (14,0,false,0), (2,1,false,0), (15,14,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1029) (edge g2) middle250grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1030 : Edges 14 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,12)]

theorem boundg1030 : Universal (edge g1030) 16 :=
  combine_pieces g1030 g960 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @boundg960) (by exact @boundg49) (by decide) (by decide)

def g1029p1 : Rule (edge g1029) :=
  labelled_rule g1029 g1030 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg1030) (by exact @boundg2) (by decide) (by decide)

def g1029p2 : Rule (edge g1029) :=
  labelled_rule g1029 g10 g976 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg10) (by exact @boundg976) (by decide) (by decide)

def g1031 : Edges 13 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

theorem boundg1031 : Universal (edge g1031) 17 :=
  combine_pieces g1031 g583 g93 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 11 (by exact @boundg583) (by exact @boundg93) (by decide) (by decide)

def g1029p0 : Rule (edge g1029) :=
  labelled_rule g1029 g14 g1031 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 17 (by exact @boundg14) (by exact @boundg1031) (by decide) (by decide)

def g1029p3 : Rule (edge g1029) :=
  labelled_rule g1029 g1025 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg1025) (by exact @boundg10) (by decide) (by decide)

theorem boundg1029 : Universal (edge g1029) 28 :=
  ScoreSeed.by_scores ([g1029p1, g1029p2, g1029p0, g1029p3] : List (Rule (edge g1029))).get 28 12 16 (by decide) middle250

def g958p6 : Rule (edge g958) :=
  labelled_rule g958 g10 g1029 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @boundg10) (by exact @boundg1029) (by decide) (by decide)

noncomputable def a20roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a20 : PortOrder.Rule (edge g958) :=
  PortOrder.labelled g958 (PortOrder.four 2 7 5 1) (PortOrder.four 2 11 7 1) (PortOrder.four 14 11 14 15)
    (PortOrder.forests g14 g93 g4 g2) (PortOrder.four_bounds g14 g93 g4 g2 (by exact @boundg14) (by exact @boundg93) (by exact @boundg4) (by exact @boundg2))
    a20roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g958.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g93 g4 g2) p)) (a20roles e.1) (a20roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case15In : Universal (edge g958) 32 :=
  PortOrder.by_crossing ([g958p1, g958p2, g958p3, g958p6] : List (Rule (edge g958))).get ([a20] : List (PortOrder.Rule (edge g958))).get 32 16 (by decide) (by decide) (by decide)

def g1032 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0), (15,16)]

def g1033 : Edges 15 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (13,14)]

def g1034 : Edges 10 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0), (8,9)]

noncomputable def middle251grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle251 : PortOrder.Middle (edge g1034) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1034) middle251grade 15 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (8,0,false,0), (9,8,true,0), (5,2,true,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1034) (edge g2) middle251grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1035 : Edges 8 := [(0,1), (1,5), (6,0), (6,7)]

def g1036 : Edges 5 := [(0,1), (1,2), (3,0), (3,4)]

theorem boundg1036 : Universal (edge g1036) 5 :=
  PortSmall.certified g1036 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([1, 2, 3, 0, 4]).get, ([1, 2, 3, 4, 0]).get, ([4, 0, 3, 1, 2]).get] (by decide) (by decide) (by decide)

theorem boundg1035 : Universal (edge g1035) 8 :=
  combine_pieces g1035 g1036 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg1036) (by exact @boundg7) (by decide) (by decide)

def g1034p2 : Rule (edge g1034) :=
  labelled_rule g1034 g2 g1035 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg1035) (by decide) (by decide)

def g1037 : Edges 8 := [(1,2), (1,3), (1,4), (5,1), (6,0), (6,7)]

theorem boundg1037 : Universal (edge g1037) 9 :=
  combine_pieces g1037 g4 g635 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2]).get
    7 4 (by exact @boundg4) (by exact @boundg635) (by decide) (by decide)

def g1034p1 : Rule (edge g1034) :=
  labelled_rule g1034 g1037 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    9 1 (by exact @boundg1037) (by exact @boundg2) (by decide) (by decide)

def g1038 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0), (7,8)]

noncomputable def middle252grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle252 : PortOrder.Middle (edge g1038) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1038) middle252grade 13 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (7,0,false,0), (8,7,true,0), (4,2,true,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1038) (edge g2) middle252grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g1039 : Edges 7 := [(0,1), (1,4), (5,0), (5,6)]

theorem boundg1039 : Universal (edge g1039) 7 :=
  combine_pieces g1039 g1036 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg1036) (by exact @boundg8) (by decide) (by decide)

def g1038p2 : Rule (edge g1038) :=
  labelled_rule g1038 g2 g1039 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg1039) (by decide) (by decide)

def g1040 : Edges 7 := [(1,2), (1,3), (4,1), (5,0), (5,6)]

theorem boundg1040 : Universal (edge g1040) 8 :=
  combine_pieces g1040 g635 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2]).get
    4 5 (by exact @boundg635) (by exact @boundg18) (by decide) (by decide)

def g1038p1 : Rule (edge g1038) :=
  labelled_rule g1038 g1040 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg1040) (by exact @boundg2) (by decide) (by decide)

def g1041 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (4,2), (6,0), (6,7)]

def g1041p0 : Rule (edge g1041) :=
  labelled_rule g1041 g9 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg20) (by decide) (by decide)

def g1042 : Edges 7 := [(0,1), (1,4), (2,1), (2,3), (5,0), (5,6)]

def g1042p0 : Rule (edge g1042) :=
  labelled_rule g1042 g9 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg22) (by decide) (by decide)

def g1043 : Edges 6 := [(0,1), (1,3), (4,0), (4,5)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
