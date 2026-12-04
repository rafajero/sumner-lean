import Sumner_PilotChildren02

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg87 : Universal (edge g87) 6 :=
  combine_pieces g87 g22 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    4 2 (by exact @boundg22) (by exact @boundg9) (by decide) (by decide)

def g86p0 : Rule (edge g86) :=
  labelled_rule g86 g8 g87 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg8) (by exact @boundg87) (by decide) (by decide)

def g88 : Edges 8 := [(0,1), (0,4), (1,3), (4,5), (6,0), (7,0)]

theorem boundg88 : Universal (edge g88) 9 :=
  combine_pieces g88 g53 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg53) (by exact @boundg2) (by decide) (by decide)

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g10 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg10) (by exact @boundg88) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 12 :=
  by_window ([g86p0, g86p2] : List (Rule (edge g86))).get 12 0 6 (by decide) (by decide)

def g84p4 : Rule (edge g84) :=
  labelled_rule g84 g10 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg86) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 14 :=
  by_window ([g84p0, g84p4] : List (Rule (edge g84))).get 14 0 7 (by decide) (by decide)

def g77p3 : Rule (edge g77) :=
  labelled_rule g77 g84 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg84) (by exact @boundg10) (by decide) (by decide)

def g89 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0), (9,0)]

def g90 : Edges 7 := [(0,4), (1,0), (1,2), (1,3), (5,6)]

theorem boundg90 : Universal (edge g90) 7 :=
  combine_pieces g90 g81 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg81) (by exact @boundg9) (by decide) (by decide)

def g89p0 : Rule (edge g89) :=
  labelled_rule g89 g8 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg8) (by exact @boundg90) (by decide) (by decide)

def g89p2 : Rule (edge g89) :=
  labelled_rule g89 g10 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg83) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 14 :=
  by_window ([g89p0, g89p2] : List (Rule (edge g89))).get 14 0 7 (by decide) (by decide)

def g77p5 : Rule (edge g77) :=
  labelled_rule g77 g10 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg89) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 15 :=
  ScoreSeed.by_scores ([g77p0, g77p1, g77p2, g77p3, g77p5] : List (Rule (edge g77))).get 15 5 7 (by decide) middle17

theorem boundg76 : Universal (edge g76) 15 :=
  combine_pieces g76 g77 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg77) (by exact @boundg7) (by decide) (by decide)

def g74p8 : Rule (edge g74) :=
  labelled_rule g74 g2 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 15 (by exact @boundg2) (by exact @boundg76) (by decide) (by decide)

def g91 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,0)]

noncomputable def middle18grade : Fin 15 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g91) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g91) middle18grade 22 8 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,0,false,0), (12,6,true,0), (14,0,false,0), (4,2,false,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g91) (edge g2) middle18grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g92 : Edges 12 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

def g93 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1)]

def g94 : Edges 5 := [(0,4)]

theorem boundg94 : Universal (edge g94) 5 :=
  combine_pieces g94 g9 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg7) (by decide) (by decide)

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g2 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg94) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 11 :=
  by_window ([g93p1] : List (Rule (edge g93))).get 11 1 5 (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 12 :=
  combine_pieces g92 g93 g20 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 5 (by exact @boundg93) (by exact @boundg20) (by decide) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g8 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 12 (by exact @boundg8) (by exact @boundg92) (by decide) (by decide)

def g95 : Edges 13 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,0)]

theorem boundg95 : Universal (edge g95) 14 :=
  combine_pieces g95 g3 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg3) (by exact @boundg30) (by decide) (by decide)

def g91p1 : Rule (edge g91) :=
  labelled_rule g91 g95 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg95) (by exact @boundg2) (by decide) (by decide)

def g96 : Edges 13 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,0)]

theorem boundg96 : Universal (edge g96) 17 :=
  combine_pieces g96 g51 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg51) (by exact @boundg2) (by decide) (by decide)

def g91p2 : Rule (edge g91) :=
  labelled_rule g91 g2 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 17 (by exact @boundg2) (by exact @boundg96) (by decide) (by decide)

def g97 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,0)]

noncomputable def middle19grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g97) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g97) middle19grade 20 7 10 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (12,0,false,0), (11,5,true,0), (3,2,false,0), (13,0,false,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g97) (edge g2) middle19grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g98 : Edges 11 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg98 : Universal (edge g98) 11 :=
  combine_pieces g98 g93 g32 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg93) (by exact @boundg32) (by decide) (by decide)

def g97p0 : Rule (edge g97) :=
  labelled_rule g97 g8 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 11 (by exact @boundg8) (by exact @boundg98) (by decide) (by decide)

def g99 : Edges 12 := [(0,1), (1,4), (2,1), (3,2), (5,6), (5,7), (5,8), (9,5), (10,0), (11,0)]

def g100 : Edges 7 := [(0,1), (1,4), (2,1), (3,2), (5,0), (6,0)]

def g100p0 : Rule (edge g100) :=
  labelled_rule g100 g8 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg32) (by decide) (by decide)

def g100p2 : Rule (edge g100) :=
  labelled_rule g100 g2 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 6 (by exact @boundg2) (by exact @boundg6) (by decide) (by decide)

def g101 : Edges 6 := [(0,1), (1,3), (2,1), (4,0), (5,0)]

def g101p0 : Rule (edge g101) :=
  labelled_rule g101 g8 g23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg8) (by exact @boundg23) (by decide) (by decide)

def g101p4 : Rule (edge g101) :=
  labelled_rule g101 g10 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg34) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 7 :=
  by_window ([g101p0, g101p4] : List (Rule (edge g101))).get 7 0 3 (by decide) (by decide)

def g100p3 : Rule (edge g100) :=
  labelled_rule g100 g10 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg101) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 8 :=
  by_window ([g100p0, g100p2, g100p3] : List (Rule (edge g100))).get 8 0 4 (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 13 :=
  combine_pieces g99 g4 g100 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg4) (by exact @boundg100) (by decide) (by decide)

def g97p5 : Rule (edge g97) :=
  labelled_rule g97 g99 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11]).get
    13 1 (by exact @boundg99) (by exact @boundg2) (by decide) (by decide)

def g97p2 : Rule (edge g97) :=
  labelled_rule g97 g2 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 17 (by exact @boundg2) (by exact @boundg51) (by decide) (by decide)

def g102 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,0)]

noncomputable def middle20grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g102) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g102) middle20grade 19 7 10 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,0,false,0), (10,4,true,0), (12,0,false,0), (3,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g102) (edge g2) middle20grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g103 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,8), (9,0), (10,0)]

def g104 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0), (7,0)]

def g105 : Edges 5 := [(0,2), (1,0), (3,4)]

theorem boundg105 : Universal (edge g105) 5 :=
  combine_pieces g105 g23 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    3 2 (by exact @boundg23) (by exact @boundg9) (by decide) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g8 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg105) (by decide) (by decide)

def g106 : Edges 7 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0)]

noncomputable def middle21grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g106) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g106) middle21grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,true,0), (6,0,false,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g106) (edge g2) middle21grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g106p0 : Rule (edge g106) :=
  labelled_rule g106 g2 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg2) (by exact @boundg105) (by decide) (by decide)

def g107 : Edges 5 := [(0,2), (2,3), (4,0)]

theorem boundg107 : Universal (edge g107) 5 :=
  combine_pieces g107 g11 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg11) (by exact @boundg2) (by decide) (by decide)

def g106p1 : Rule (edge g106) :=
  labelled_rule g106 g107 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg107) (by exact @boundg2) (by decide) (by decide)

def g106p2 : Rule (edge g106) :=
  labelled_rule g106 g10 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg55) (by decide) (by decide)

def g108 : Edges 6 := [(0,1), (0,3), (2,1), (3,4), (5,0)]

noncomputable def middle22grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g108) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g108) middle22grade 7 3 3 {0}
    [(1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g108) (edge g2) middle22grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g109 : Edges 4 := [(1,0), (2,3)]

theorem boundg109 : Universal (edge g109) 4 :=
  combine_pieces g109 g14 g9 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg14) (by exact @boundg9) (by decide) (by decide)

def g108p0 : Rule (edge g108) :=
  labelled_rule g108 g2 g109 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg109) (by decide) (by decide)

def g108p1 : Rule (edge g108) :=
  labelled_rule g108 g107 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg107) (by exact @boundg10) (by decide) (by decide)

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g10 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg56) (by decide) (by decide)

def g110 : Edges 4 := [(0,1), (2,1), (3,0)]

def g110p0 : Rule (edge g110) :=
  labelled_rule g110 g2 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg2) (by exact @boundg14) (by decide) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g10 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2)]).get
    0 3 (by exact @boundg10) (by exact @boundg30) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 4 :=
  by_window ([g110p0, g110p2] : List (Rule (edge g110))).get 4 0 2 (by decide) (by decide)

def g108p3 : Rule (edge g108) :=
  labelled_rule g108 g110 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg110) (by exact @boundg2) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 7 :=
  ScoreSeed.by_scores ([g108p0, g108p1, g108p2, g108p3] : List (Rule (edge g108))).get 7 3 3 (by decide) middle22

def g106p3 : Rule (edge g106) :=
  labelled_rule g106 g108 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg108) (by exact @boundg10) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 8 :=
  ScoreSeed.by_scores ([g106p0, g106p1, g106p2, g106p3] : List (Rule (edge g106))).get 8 3 4 (by decide) middle21

def g104p6 : Rule (edge g104) :=
  labelled_rule g104 g10 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg106) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 10 :=
  by_window ([g104p0, g104p6] : List (Rule (edge g104))).get 10 0 5 (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 11 :=
  combine_pieces g103 g104 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg104) (by exact @boundg7) (by decide) (by decide)

def g102p5 : Rule (edge g102) :=
  labelled_rule g102 g2 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg103) (by decide) (by decide)

def g111 : Edges 11 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (8,4), (9,0), (10,0)]

theorem boundg111 : Universal (edge g111) 12 :=
  combine_pieces g111 g4 g101 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg4) (by exact @boundg101) (by decide) (by decide)

def g102p4 : Rule (edge g102) :=
  labelled_rule g102 g111 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg111) (by exact @boundg2) (by decide) (by decide)

def g102p2 : Rule (edge g102) :=
  labelled_rule g102 g10 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg51) (by decide) (by decide)

def g112 : Edges 12 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,0)]

noncomputable def middle23grade : Fin 12 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g112) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g112) middle23grade 17 7 9 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,false,0), (10,0,false,0), (11,0,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g112) (edge g2) middle23grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113 : Edges 10 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0), (9,0)]

def g114 : Edges 5 := [(0,1), (2,1), (3,0), (4,0)]

theorem boundg114 : Universal (edge g114) 5 :=
  PortSmall.certified g114 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([1, 3, 2, 0, 4]).get, ([2, 4, 3, 0, 1]).get, ([3, 4, 1, 0, 2]).get, ([4, 1, 0, 2, 3]).get, ([0, 4, 1, 2, 3]).get, ([3, 0, 4, 1, 2]).get, ([0, 1, 3, 2, 4]).get, ([2, 3, 1, 0, 4]).get] (by decide) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 10 :=
  combine_pieces g113 g4 g114 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg114) (by decide) (by decide)

def g112p3 : Rule (edge g112) :=
  labelled_rule g112 g113 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg113) (by exact @boundg2) (by decide) (by decide)

def g115 : Edges 10 := [(0,1), (0,3), (2,1), (3,7), (8,0), (9,0)]

def g116 : Edges 7 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0)]

def g116p0 : Rule (edge g116) :=
  labelled_rule g116 g8 g109 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg109) (by decide) (by decide)

def g116p2 : Rule (edge g116) :=
  labelled_rule g116 g10 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg61) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 9 :=
  by_window ([g116p0, g116p2] : List (Rule (edge g116))).get 9 0 4 (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 10 :=
  combine_pieces g115 g116 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg116) (by exact @boundg7) (by decide) (by decide)

def g112p4 : Rule (edge g112) :=
  labelled_rule g112 g2 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg115) (by decide) (by decide)

def g117 : Edges 11 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0), (10,0)]

theorem boundg117 : Universal (edge g117) 14 :=
  combine_pieces g117 g3 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg3) (by exact @boundg2) (by decide) (by decide)

def g112p1 : Rule (edge g112) :=
  labelled_rule g112 g117 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg117) (by exact @boundg10) (by decide) (by decide)

def g112p2 : Rule (edge g112) :=
  labelled_rule g112 g10 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg59) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 17 :=
  ScoreSeed.by_scores ([g112p3, g112p4, g112p1, g112p2] : List (Rule (edge g112))).get 17 7 9 (by decide) middle23

def g102p3 : Rule (edge g102) :=
  labelled_rule g102 g112 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg112) (by exact @boundg10) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 19 :=
  ScoreSeed.by_scores ([g102p5, g102p4, g102p2, g102p3] : List (Rule (edge g102))).get 19 7 10 (by decide) middle20

def g97p3 : Rule (edge g97) :=
  labelled_rule g97 g10 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg10) (by exact @boundg102) (by decide) (by decide)

def g118 : Edges 13 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,0)]

noncomputable def middle24grade : Fin 13 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g118) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g118) middle24grade 19 7 10 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (11,0,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (3,2,false,0), (12,0,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g118) (edge g2) middle24grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g119 : Edges 11 := [(0,1), (0,4), (2,1), (3,2), (4,8), (9,0), (10,0)]

def g120 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0)]

def g121 : Edges 5 := [(1,0), (2,1), (3,4)]

def g122 : Edges 3 := [(1,0), (2,1)]

theorem boundg122 : Universal (edge g122) 3 :=
  linear g122 ([2, 1, 0]).get (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 5 :=
  combine_pieces g121 g122 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    3 2 (by exact @boundg122) (by exact @boundg9) (by decide) (by decide)

def g120p0 : Rule (edge g120) :=
  labelled_rule g120 g8 g121 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg121) (by decide) (by decide)

def g120p2 : Rule (edge g120) :=
  labelled_rule g120 g2 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @boundg2) (by exact @boundg61) (by decide) (by decide)

def g120p3 : Rule (edge g120) :=
  labelled_rule g120 g10 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg10) (by exact @boundg116) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 10 :=
  by_window ([g120p0, g120p2, g120p3] : List (Rule (edge g120))).get 10 0 5 (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 11 :=
  combine_pieces g119 g120 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg120) (by exact @boundg7) (by decide) (by decide)

def g118p5 : Rule (edge g118) :=
  labelled_rule g118 g2 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg119) (by decide) (by decide)

def g123 : Edges 11 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,4), (9,0), (10,0)]

def g124 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (5,0)]

def g124p0 : Rule (edge g124) :=
  labelled_rule g124 g8 g122 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg8) (by exact @boundg122) (by decide) (by decide)

def g124p3 : Rule (edge g124) :=
  labelled_rule g124 g10 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg114) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 7 :=
  by_window ([g124p0, g124p3] : List (Rule (edge g124))).get 7 0 3 (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 12 :=
  combine_pieces g123 g4 g124 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg4) (by exact @boundg124) (by decide) (by decide)

def g118p4 : Rule (edge g118) :=
  labelled_rule g118 g123 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg123) (by exact @boundg2) (by decide) (by decide)

def g125 : Edges 12 := [(0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,0)]

theorem boundg125 : Universal (edge g125) 14 :=
  combine_pieces g125 g3 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg3) (by exact @boundg14) (by decide) (by decide)

def g118p1 : Rule (edge g118) :=
  labelled_rule g118 g125 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg125) (by exact @boundg10) (by decide) (by decide)

def g118p3 : Rule (edge g118) :=
  labelled_rule g118 g10 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg112) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 19 :=
  ScoreSeed.by_scores ([g118p5, g118p4, g118p1, g118p3] : List (Rule (edge g118))).get 19 7 10 (by decide) middle24

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
