import Sumner_PilotChildren03

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g97p4 : Rule (edge g97) :=
  labelled_rule g97 g118 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg118) (by exact @boundg10) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 20 :=
  ScoreSeed.by_scores ([g97p0, g97p5, g97p2, g97p3, g97p4] : List (Rule (edge g97))).get 20 7 10 (by decide) middle19

def g91p3 : Rule (edge g91) :=
  labelled_rule g91 g97 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg97) (by exact @boundg10) (by decide) (by decide)

def g126 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,0)]

noncomputable def middle25grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle25 : PortOrder.Middle (edge g126) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g126) middle25grade 21 8 10 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (12,0,false,0), (13,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g126) (edge g2) middle25grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g127 : Edges 11 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg127 : Universal (edge g127) 11 :=
  combine_pieces g127 g93 g22 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg93) (by exact @boundg22) (by decide) (by decide)

def g126p0 : Rule (edge g126) :=
  labelled_rule g126 g8 g127 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 11 (by exact @boundg8) (by exact @boundg127) (by decide) (by decide)

def g128 : Edges 12 := [(0,1), (1,4), (2,1), (2,3), (5,6), (5,7), (5,8), (9,5), (10,0), (11,0)]

theorem boundg128 : Universal (edge g128) 13 :=
  combine_pieces g128 g4 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

def g126p5 : Rule (edge g126) :=
  labelled_rule g126 g128 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11]).get
    13 1 (by exact @boundg128) (by exact @boundg2) (by decide) (by decide)

def g126p2 : Rule (edge g126) :=
  labelled_rule g126 g10 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg10) (by exact @boundg96) (by decide) (by decide)

def g126p3 : Rule (edge g126) :=
  labelled_rule g126 g102 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg102) (by exact @boundg10) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 21 :=
  ScoreSeed.by_scores ([g126p0, g126p5, g126p2, g126p3] : List (Rule (edge g126))).get 21 8 10 (by decide) middle25

def g91p4 : Rule (edge g91) :=
  labelled_rule g91 g10 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg10) (by exact @boundg126) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 22 :=
  ScoreSeed.by_scores ([g91p0, g91p1, g91p2, g91p3, g91p4] : List (Rule (edge g91))).get 22 8 11 (by decide) middle18

def g74p3 : Rule (edge g74) :=
  labelled_rule g74 g91 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg91) (by exact @boundg10) (by decide) (by decide)

def g129 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,0)]

noncomputable def middle26grade : Fin 15 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle26 : PortOrder.Middle (edge g129) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g129) middle26grade 24 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (13,0,false,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,0,false,0), (12,6,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g129) (edge g2) middle26grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g130 : Edges 13 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,0)]

theorem boundg130 : Universal (edge g130) 14 :=
  combine_pieces g130 g3 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg3) (by exact @boundg42) (by decide) (by decide)

def g129p1 : Rule (edge g129) :=
  labelled_rule g129 g130 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg130) (by exact @boundg2) (by decide) (by decide)

def g131 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0), (12,0)]

theorem boundg131 : Universal (edge g131) 14 :=
  combine_pieces g131 g89 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg89) (by exact @boundg7) (by decide) (by decide)

def g129p7 : Rule (edge g129) :=
  labelled_rule g129 g2 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg131) (by decide) (by decide)

def g132 : Edges 14 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,0)]

theorem boundg132 : Universal (edge g132) 17 :=
  combine_pieces g132 g51 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg51) (by exact @boundg8) (by decide) (by decide)

def g129p2 : Rule (edge g129) :=
  labelled_rule g129 g10 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg10) (by exact @boundg132) (by decide) (by decide)

def g129p3 : Rule (edge g129) :=
  labelled_rule g129 g126 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg126) (by exact @boundg10) (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 24 :=
  ScoreSeed.by_scores ([g129p1, g129p7, g129p2, g129p3] : List (Rule (edge g129))).get 24 10 13 (by decide) middle26

def g74p5 : Rule (edge g74) :=
  labelled_rule g74 g10 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg10) (by exact @boundg129) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 26 :=
  ScoreSeed.by_scores ([g74p1, g74p8, g74p3, g74p5] : List (Rule (edge g74))).get 26 11 14 (by decide) middle16

def g0p3 : Rule (edge g0) :=
  labelled_rule g0 g74 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg74) (by exact @boundg10) (by decide) (by decide)

def g133 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,0)]

def g134 : Edges 16 := [(0,14), (0,15), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (8,12), (9,8), (10,8), (11,8), (13,7)]

noncomputable def middle27grade : Fin 16 → ℕ := ([13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle27 : PortOrder.Middle (edge g134) 26 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g134) middle27grade 26 10 15 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (6,1,false,0), (13,7,false,0), (14,0,true,0), (12,8,true,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g134) (edge g2) middle27grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g135 : Edges 14 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,0)]

theorem boundg135 : Universal (edge g135) 16 :=
  combine_pieces g135 g3 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @boundg3) (by exact @boundg49) (by decide) (by decide)

def g133p1 : Rule (edge g133) :=
  labelled_rule g133 g135 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg135) (by exact @boundg2) (by decide) (by decide)

def g133p2 : Rule (edge g133) :=
  labelled_rule g133 g10 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg10) (by exact @boundg50) (by decide) (by decide)

def g133p3 : Rule (edge g133) :=
  labelled_rule g133 g129 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg129) (by exact @boundg10) (by decide) (by decide)

def g136 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,11), (12,0), (13,0)]

def g137 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0), (10,0)]

def g138 : Edges 11 := [(0,9), (0,10), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (8,7)]

noncomputable def middle28grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle28 : PortOrder.Middle (edge g138) 16 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g138) middle28grade 16 6 9 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,false,0), (6,1,false,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g138) (edge g2) middle28grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g139 : Edges 10 := [(0,1), (0,6), (1,5), (6,7), (8,0), (9,0)]

theorem boundg139 : Universal (edge g139) 10 :=
  combine_pieces g139 g53 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg53) (by exact @boundg7) (by decide) (by decide)

def g137p2 : Rule (edge g137) :=
  labelled_rule g137 g10 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg139) (by decide) (by decide)

def g140 : Edges 9 := [(0,5), (1,2), (1,3), (1,4), (5,6), (7,0), (8,0)]

theorem boundg140 : Universal (edge g140) 10 :=
  combine_pieces g140 g49 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg49) (by exact @boundg6) (by decide) (by decide)

def g137p1 : Rule (edge g137) :=
  labelled_rule g137 g140 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg140) (by exact @boundg2) (by decide) (by decide)

def g137p3 : Rule (edge g137) :=
  labelled_rule g137 g89 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg89) (by exact @boundg10) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 16 :=
  ScoreSeed.by_scores ([g137p2, g137p1, g137p3] : List (Rule (edge g137))).get 16 6 9 (by decide) (PortOrder.turn_middle (D:=edge g137) (E:=edge g138) (by decide) middle28 (by decide))

theorem boundg136 : Universal (edge g136) 16 :=
  combine_pieces g136 g137 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg137) (by exact @boundg7) (by decide) (by decide)

def g133p8 : Rule (edge g133) :=
  labelled_rule g133 g2 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 16 (by exact @boundg2) (by exact @boundg136) (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 26 :=
  ScoreSeed.by_scores ([g133p1, g133p2, g133p3, g133p8] : List (Rule (edge g133))).get 26 10 15 (by decide) (PortOrder.turn_middle (D:=edge g133) (E:=edge g134) (by decide) middle27 (by decide))

def g0p6 : Rule (edge g0) :=
  labelled_rule g0 g10 g133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @boundg10) (by exact @boundg133) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 7 5 1) (PortOrder.four 2 11 7 1) (PortOrder.four 14 11 14 15)
    (PortOrder.forests g8 g93 g4 g2) (PortOrder.four_bounds g8 g93 g4 g2 (by exact @boundg8) (by exact @boundg93) (by exact @boundg4) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g93 g4 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case0In : Universal (edge g0) 32 :=
  PortOrder.by_crossing ([g0p1, g0p2, g0p3, g0p6] : List (Rule (edge g0))).get ([a1] : List (PortOrder.Rule (edge g0))).get 32 16 (by decide) (by decide) (by decide)

def g141 : Edges 17 := [(0,1), (0,8), (0,16), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

def g142 : Edges 15 := [(0,6), (0,14), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g143 : Edges 10 := [(0,1), (0,9), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0)]

noncomputable def middle29grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle29 : PortOrder.Middle (edge g143) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g143) middle29grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (9,0,true,0), (7,1,true,0), (8,0,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g143) (edge g2) middle29grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g144 : Edges 8 := [(0,7), (1,2), (1,3), (1,4), (5,1), (6,0)]

theorem boundg144 : Universal (edge g144) 8 :=
  combine_pieces g144 g4 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2]).get
    7 3 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

def g143p1 : Rule (edge g143) :=
  labelled_rule g143 g144 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg144) (by exact @boundg2) (by decide) (by decide)

def g145 : Edges 8 := [(0,1), (0,7), (1,5), (6,0)]

def g146 : Edges 5 := [(0,1), (0,4), (1,2), (3,0)]

theorem boundg146 : Universal (edge g146) 5 :=
  PortSmall.certified g146 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 3, 0, 4]).get, ([1, 3, 4, 0, 2]).get, ([2, 3, 4, 1, 0]).get, ([0, 2, 3, 4, 1]).get, ([0, 1, 2, 3, 4]).get, ([3, 1, 2, 0, 4]).get] (by decide) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 8 :=
  combine_pieces g145 g146 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg146) (by exact @boundg7) (by decide) (by decide)

def g143p2 : Rule (edge g143) :=
  labelled_rule g143 g2 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg145) (by decide) (by decide)

def g147 : Edges 9 := [(0,1), (0,8), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0)]

noncomputable def middle30grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle30 : PortOrder.Middle (edge g147) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g147) middle30grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (8,0,true,0), (6,1,true,0), (7,0,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g147) (edge g2) middle30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g148 : Edges 7 := [(0,6), (1,2), (1,3), (4,1), (5,0)]

theorem boundg148 : Universal (edge g148) 7 :=
  combine_pieces g148 g18 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    5 3 (by exact @boundg18) (by exact @boundg23) (by decide) (by decide)

def g147p1 : Rule (edge g147) :=
  labelled_rule g147 g148 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg148) (by exact @boundg2) (by decide) (by decide)

def g149 : Edges 7 := [(0,1), (0,6), (1,4), (5,0)]

theorem boundg149 : Universal (edge g149) 7 :=
  combine_pieces g149 g146 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg146) (by exact @boundg8) (by decide) (by decide)

def g147p2 : Rule (edge g147) :=
  labelled_rule g147 g2 g149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg149) (by decide) (by decide)

def g150 : Edges 8 := [(0,1), (0,7), (1,5), (2,1), (2,3), (4,2), (6,0)]

noncomputable def middle31grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle31 : PortOrder.Middle (edge g150) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g150) middle31grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (3,2,true,0), (6,0,false,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g150) (edge g2) middle31grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g151 : Edges 6 := [(0,4), (1,0), (1,2), (3,1)]

theorem boundg151 : Universal (edge g151) 6 :=
  combine_pieces g151 g20 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg20) (by exact @boundg2) (by decide) (by decide)

def g150p0 : Rule (edge g150) :=
  labelled_rule g150 g2 g151 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg151) (by decide) (by decide)

def g152 : Edges 6 := [(0,5), (1,2), (3,1), (4,0)]

theorem boundg152 : Universal (edge g152) 6 :=
  combine_pieces g152 g23 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    3 3 (by exact @boundg23) (by exact @boundg30) (by decide) (by decide)

def g150p1 : Rule (edge g150) :=
  labelled_rule g150 g152 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg152) (by exact @boundg2) (by decide) (by decide)

def g153 : Edges 7 := [(0,1), (0,6), (1,4), (2,1), (3,2), (5,0)]

noncomputable def middle32grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle32 : PortOrder.Middle (edge g153) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g153) middle32grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,false,0), (5,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g153) (edge g2) middle32grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g154 : Edges 5 := [(0,3), (1,0), (2,1)]

theorem boundg154 : Universal (edge g154) 5 :=
  combine_pieces g154 g32 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg32) (by exact @boundg2) (by decide) (by decide)

def g153p0 : Rule (edge g153) :=
  labelled_rule g153 g2 g154 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg154) (by decide) (by decide)

def g155 : Edges 5 := [(0,4), (2,1), (3,0)]

theorem boundg155 : Universal (edge g155) 5 :=
  combine_pieces g155 g23 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    3 2 (by exact @boundg23) (by exact @boundg14) (by decide) (by decide)

def g153p1 : Rule (edge g153) :=
  labelled_rule g153 g155 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg155) (by exact @boundg2) (by decide) (by decide)

def g156 : Edges 6 := [(0,1), (0,5), (1,3), (2,1), (4,0)]

noncomputable def middle33grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle33 : PortOrder.Middle (edge g156) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g156) middle33grade 7 3 3 {0}
    [(1,0,true,0), (5,0,true,0), (3,1,true,0), (2,1,false,0), (4,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g156) (edge g2) middle33grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g157 : Edges 4 := [(0,2), (1,0)]

theorem boundg157 : Universal (edge g157) 4 :=
  combine_pieces g157 g23 g2 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

def g156p0 : Rule (edge g156) :=
  labelled_rule g156 g2 g157 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg157) (by decide) (by decide)

def g158 : Edges 4 := [(0,3), (2,0)]

theorem boundg158 : Universal (edge g158) 4 :=
  combine_pieces g158 g23 g2 ([.inl 0, .inr 0, .inl 1, .inl 2]).get
    3 1 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

def g156p1 : Rule (edge g156) :=
  labelled_rule g156 g158 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3]).get
    4 1 (by exact @boundg158) (by exact @boundg2) (by decide) (by decide)

def g156p2 : Rule (edge g156) :=
  labelled_rule g156 g10 g146 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg146) (by decide) (by decide)

def g159 : Edges 5 := [(0,1), (0,4), (2,1), (3,0)]

theorem boundg159 : Universal (edge g159) 5 :=
  PortSmall.certified g159 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 4, 3, 0, 2]).get, ([3, 1, 0, 2, 4]).get, ([1, 2, 0, 4, 3]).get, ([0, 1, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get] (by decide) (by decide) (by decide)

def g156p3 : Rule (edge g156) :=
  labelled_rule g156 g159 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg159) (by exact @boundg10) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 7 :=
  ScoreSeed.by_scores ([g156p0, g156p1, g156p2, g156p3] : List (Rule (edge g156))).get 7 3 3 (by decide) middle33

def g153p3 : Rule (edge g153) :=
  labelled_rule g153 g10 g156 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg156) (by decide) (by decide)

def g160 : Edges 6 := [(0,1), (0,5), (2,1), (3,2), (4,0)]

noncomputable def middle34grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle34 : PortOrder.Middle (edge g160) 7 2 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g160) middle34grade 7 2 3 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (3,2,false,0), (4,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g160) (edge g2) middle34grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g161 : Edges 4 := [(1,0), (2,1)]

theorem boundg161 : Universal (edge g161) 4 :=
  combine_pieces g161 g122 g2 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg122) (by exact @boundg2) (by decide) (by decide)

def g160p0 : Rule (edge g160) :=
  labelled_rule g160 g2 g161 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg161) (by decide) (by decide)

def g160p1 : Rule (edge g160) :=
  labelled_rule g160 g155 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg155) (by exact @boundg10) (by decide) (by decide)

def g160p3 : Rule (edge g160) :=
  labelled_rule g160 g10 g159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg159) (by decide) (by decide)

theorem boundg160 : Universal (edge g160) 7 :=
  ScoreSeed.by_scores ([g160p0, g160p1, g160p3] : List (Rule (edge g160))).get 7 2 3 (by decide) middle34

def g153p4 : Rule (edge g153) :=
  labelled_rule g153 g160 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    7 0 (by exact @boundg160) (by exact @boundg10) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 8 :=
  ScoreSeed.by_scores ([g153p0, g153p1, g153p3, g153p4] : List (Rule (edge g153))).get 8 3 4 (by decide) middle32

def g150p3 : Rule (edge g150) :=
  labelled_rule g150 g153 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg153) (by exact @boundg10) (by decide) (by decide)

def g162 : Edges 7 := [(0,1), (0,6), (1,4), (2,1), (2,3), (5,0)]

noncomputable def middle35grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle35 : PortOrder.Middle (edge g162) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g162) middle35grade 9 4 4 {0}
    [(1,0,true,0), (6,0,true,0), (2,1,false,0), (3,2,true,0), (5,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g162) (edge g2) middle35grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g163 : Edges 5 := [(0,3), (1,0), (1,2)]

theorem boundg163 : Universal (edge g163) 5 :=
  combine_pieces g163 g22 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg22) (by exact @boundg2) (by decide) (by decide)

def g162p0 : Rule (edge g162) :=
  labelled_rule g162 g2 g163 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg163) (by decide) (by decide)

def g164 : Edges 5 := [(0,4), (1,2), (3,0)]

theorem boundg164 : Universal (edge g164) 5 :=
  combine_pieces g164 g23 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    3 2 (by exact @boundg23) (by exact @boundg9) (by decide) (by decide)

def g162p1 : Rule (edge g162) :=
  labelled_rule g162 g164 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg164) (by exact @boundg2) (by decide) (by decide)

def g165 : Edges 6 := [(0,1), (0,5), (1,3), (4,0)]

theorem boundg165 : Universal (edge g165) 6 :=
  combine_pieces g165 g146 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg146) (by exact @boundg2) (by decide) (by decide)

def g162p2 : Rule (edge g162) :=
  labelled_rule g162 g10 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg165) (by decide) (by decide)

def g162p3 : Rule (edge g162) :=
  labelled_rule g162 g156 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg156) (by exact @boundg10) (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 9 :=
  ScoreSeed.by_scores ([g162p0, g162p1, g162p2, g162p3] : List (Rule (edge g162))).get 9 4 4 (by decide) middle35

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
