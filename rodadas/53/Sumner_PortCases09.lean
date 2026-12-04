import Sumner_PortCases08

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g509 : Edges 15 := [(0,13), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,9), (10,8), (11,8), (12,8), (14,0)]

def g510 : Edges 10 := [(0,8), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (9,0)]

noncomputable def middle97grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle97 : PortOrder.Middle (edge g510) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g510) middle97grade 15 6 7 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,true,0), (8,0,true,0), (9,0,false,0), (7,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g510) (edge g37) middle97grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g510p1 : Rule (edge g510) :=
  labelled_rule g510 g37 g300 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg37) (by exact @boundg300) (by decide) (by decide)

def g511 : Edges 9 := [(0,7), (1,0), (6,1), (8,0)]

theorem boundg511 : Universal (edge g511) 9 :=
  combine_pieces g511 g495 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg495) (by exact @boundg2) (by decide) (by decide)

def g510p2 : Rule (edge g510) :=
  labelled_rule g510 g511 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg511) (by exact @boundg1) (by decide) (by decide)

def g512 : Edges 9 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (8,0)]

noncomputable def middle98grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle98 : PortOrder.Middle (edge g512) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g512) middle98grade 13 5 6 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (7,0,true,0), (8,0,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g512) (edge g37) middle98grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g513 : Edges 7 := [(0,5), (2,1), (3,1), (4,1), (6,0)]

theorem boundg513 : Universal (edge g513) 7 :=
  combine_pieces g513 g120 g49 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    6 3 (by exact @boundg120) (by exact @boundg49) (by decide) (by decide)

def g512p1 : Rule (edge g512) :=
  labelled_rule g512 g37 g513 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg37) (by exact @boundg513) (by decide) (by decide)

def g514 : Edges 8 := [(0,6), (1,0), (5,1), (7,0)]

theorem boundg514 : Universal (edge g514) 8 :=
  combine_pieces g514 g495 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg495) (by exact @boundg25) (by decide) (by decide)

def g512p2 : Rule (edge g512) :=
  labelled_rule g512 g514 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg514) (by exact @boundg1) (by decide) (by decide)

def g515 : Edges 8 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,1), (7,0)]

noncomputable def middle99grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle99 : PortOrder.Middle (edge g515) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g515) middle99grade 11 4 5 {0}
    [(6,0,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (7,0,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g515) (edge g37) middle99grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g515p1 : Rule (edge g515) :=
  labelled_rule g515 g37 g377 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg37) (by exact @boundg377) (by decide) (by decide)

def g516 : Edges 7 := [(0,5), (1,0), (4,1), (6,0)]

theorem boundg516 : Universal (edge g516) 7 :=
  combine_pieces g516 g495 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg495) (by exact @boundg9) (by decide) (by decide)

def g515p2 : Rule (edge g515) :=
  labelled_rule g515 g516 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg516) (by exact @boundg1) (by decide) (by decide)

def g517 : Edges 7 := [(0,5), (1,0), (1,2), (3,2), (4,1), (6,0)]

noncomputable def middle100grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle100 : PortOrder.Middle (edge g517) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g517) middle100grade 9 4 4 {0}
    [(5,0,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (6,0,false,0), (4,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g517) (edge g37) middle100grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g518 : Edges 5 := [(0,1), (2,1), (3,0)]

theorem boundg518 : Universal (edge g518) 5 :=
  combine_pieces g518 g153 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg153) (by exact @boundg37) (by decide) (by decide)

def g517p0 : Rule (edge g517) :=
  labelled_rule g517 g518 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg518) (by exact @boundg37) (by decide) (by decide)

def g517p1 : Rule (edge g517) :=
  labelled_rule g517 g37 g310 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg37) (by exact @boundg310) (by decide) (by decide)

def g519 : Edges 6 := [(0,4), (1,0), (3,1), (5,0)]

theorem boundg519 : Universal (edge g519) 6 :=
  combine_pieces g519 g495 g37 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg495) (by exact @boundg37) (by decide) (by decide)

def g517p2 : Rule (edge g517) :=
  labelled_rule g517 g519 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg519) (by exact @boundg1) (by decide) (by decide)

def g520 : Edges 6 := [(0,4), (1,0), (1,2), (3,1), (5,0)]

noncomputable def middle101grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle101 : PortOrder.Middle (edge g520) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g520) middle101grade 7 3 3 {0}
    [(4,0,true,0), (1,0,false,0), (2,1,true,0), (5,0,false,0), (3,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g520) (edge g37) middle101grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g521 : Edges 4 := [(0,1), (2,0)]

theorem boundg521 : Universal (edge g521) 4 :=
  combine_pieces g521 g49 g37 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg49) (by exact @boundg37) (by decide) (by decide)

def g520p0 : Rule (edge g520) :=
  labelled_rule g520 g521 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg521) (by exact @boundg37) (by decide) (by decide)

def g520p1 : Rule (edge g520) :=
  labelled_rule g520 g37 g313 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg37) (by exact @boundg313) (by decide) (by decide)

def g520p2 : Rule (edge g520) :=
  labelled_rule g520 g495 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg495) (by exact @boundg1) (by decide) (by decide)

def g522 : Edges 5 := [(0,3), (1,0), (1,2), (4,0)]

theorem boundg522 : Universal (edge g522) 5 :=
  PortSmall.certified g522 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 3, 4, 2, 0]).get, ([3, 0, 1, 4, 2]).get, ([0, 3, 4, 1, 2]).get, ([1, 0, 2, 3, 4]).get, ([2, 1, 4, 3, 0]).get] (by decide) (by decide) (by decide)

def g520p3 : Rule (edge g520) :=
  labelled_rule g520 g1 g522 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg522) (by decide) (by decide)

theorem boundg520 : Universal (edge g520) 7 :=
  ScoreSeed.by_scores ([g520p0, g520p1, g520p2, g520p3] : List (Rule (edge g520))).get 7 3 3 (by decide) middle101

def g517p3 : Rule (edge g517) :=
  labelled_rule g517 g1 g520 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg520) (by decide) (by decide)

theorem boundg517 : Universal (edge g517) 9 :=
  ScoreSeed.by_scores ([g517p0, g517p1, g517p2, g517p3] : List (Rule (edge g517))).get 9 4 4 (by decide) middle100

def g515p3 : Rule (edge g515) :=
  labelled_rule g515 g1 g517 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg517) (by decide) (by decide)

theorem boundg515 : Universal (edge g515) 11 :=
  ScoreSeed.by_scores ([g515p1, g515p2, g515p3] : List (Rule (edge g515))).get 11 4 5 (by decide) middle99

def g512p3 : Rule (edge g512) :=
  labelled_rule g512 g1 g515 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg515) (by decide) (by decide)

theorem boundg512 : Universal (edge g512) 13 :=
  ScoreSeed.by_scores ([g512p1, g512p2, g512p3] : List (Rule (edge g512))).get 13 5 6 (by decide) middle98

def g510p3 : Rule (edge g510) :=
  labelled_rule g510 g1 g512 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg1) (by exact @boundg512) (by decide) (by decide)

theorem boundg510 : Universal (edge g510) 15 :=
  ScoreSeed.by_scores ([g510p1, g510p2, g510p3] : List (Rule (edge g510))).get 15 6 7 (by decide) middle97

theorem boundg509 : Universal (edge g509) 17 :=
  combine_pieces g509 g510 g118 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    15 7 (by exact @boundg510) (by exact @boundg118) (by decide) (by decide)

def g503p8 : Rule (edge g503) :=
  labelled_rule g503 g1 g509 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg509) (by decide) (by decide)

def g523 : Edges 15 := [(0,13), (1,0), (6,1), (7,0), (7,8), (8,9), (10,8), (11,8), (12,8), (14,0)]

def g524 : Edges 11 := [(0,9), (1,0), (2,1), (3,0), (3,4), (4,5), (6,4), (7,4), (8,4), (10,0)]

noncomputable def middle102grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle102 : PortOrder.Middle (edge g524) 17 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g524) middle102grade 17 8 9 {4}
    [(3,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (0,3,true,0), (1,0,false,0), (10,0,false,0), (2,1,false,0), (5,4,true,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g524) (edge g37) middle102grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g525 : Edges 9 := [(1,0), (2,3), (3,4), (5,3), (6,3), (7,3)]

theorem boundg525 : Universal (edge g525) 9 :=
  combine_pieces g525 g505 g353 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    9 3 (by exact @boundg505) (by exact @boundg353) (by decide) (by decide)

def g524p0 : Rule (edge g524) :=
  labelled_rule g524 g525 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg525) (by exact @boundg37) (by decide) (by decide)

def g526 : Edges 10 := [(0,8), (1,0), (2,1), (3,4), (5,3), (6,3), (7,3), (9,0)]

theorem boundg526 : Universal (edge g526) 10 :=
  combine_pieces g526 g118 g495 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg118) (by exact @boundg495) (by decide) (by decide)

def g524p3 : Rule (edge g524) :=
  labelled_rule g524 g1 g526 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg526) (by decide) (by decide)

def g527 : Edges 10 := [(0,8), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (9,0)]

def g528 : Edges 8 := [(1,0), (2,3), (4,3), (5,3), (6,3)]

def g529 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g529p1 : Rule (edge g529) :=
  labelled_rule g529 g2 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg2) (by exact @boundg1) (by decide) (by decide)

theorem boundg529 : Universal (edge g529) 8 :=
  by_window ([g529p1] : List (Rule (edge g529))).get 8 4 0 (by decide) (by decide)

theorem boundg528 : Universal (edge g528) 8 :=
  combine_pieces g528 g529 g353 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    8 3 (by exact @boundg529) (by exact @boundg353) (by decide) (by decide)

def g527p0 : Rule (edge g527) :=
  labelled_rule g527 g528 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg528) (by exact @boundg37) (by decide) (by decide)

def g530 : Edges 9 := [(0,7), (1,0), (2,1), (3,0), (8,0)]

theorem boundg530 : Universal (edge g530) 9 :=
  combine_pieces g530 g497 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    8 3 (by exact @boundg497) (by exact @boundg25) (by decide) (by decide)

def g527p4 : Rule (edge g527) :=
  labelled_rule g527 g530 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg530) (by exact @boundg1) (by decide) (by decide)

theorem boundg527 : Universal (edge g527) 16 :=
  by_window ([g527p0, g527p4] : List (Rule (edge g527))).get 16 8 0 (by decide) (by decide)

def g524p5 : Rule (edge g524) :=
  labelled_rule g524 g527 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 0 (by exact @boundg527) (by exact @boundg1) (by decide) (by decide)

theorem boundg524 : Universal (edge g524) 17 :=
  ScoreSeed.by_scores ([g524p0, g524p3, g524p5] : List (Rule (edge g524))).get 17 8 9 (by decide) middle102

theorem boundg523 : Universal (edge g523) 17 :=
  combine_pieces g523 g524 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 4 (by exact @boundg524) (by exact @boundg2) (by decide) (by decide)

def g503p2 : Rule (edge g503) :=
  labelled_rule g503 g523 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg523) (by exact @boundg1) (by decide) (by decide)

theorem case028388367 : Universal (edge g503) 30 :=
  PortOrder.by_crossing ([g503p0, g503p8, g503p2] : List (Rule (edge g503))).get ([a17] : List (PortOrder.Rule (edge g503))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles028388367 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 7 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def record028388367 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g291 g504 g37) p)) ((PortOrder.four 1 8 9 1) p)) : PortOrder.Rule (edge g503) :=
  PortOrder.labelled g503 (PortOrder.four 1 5 7 1) (PortOrder.four 1 8 9 1) (PortOrder.four 13 8 14 14) (PortOrder.forests g37 g291 g504 g37) body roles028388367 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g503.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g291 g504 g37) p)) (roles028388367 e.1) (roles028388367 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028388367 : PortOrder.Entry where
  id := "c16-028388367"
  tree := g503
  left := 1
  right := 0
  size := (PortOrder.four 1 5 7 1)
  budget := (PortOrder.four 1 8 9 1)
  pieces := (PortOrder.forests g37 g291 g504 g37)
  marked := fun body => PortOrder.on_balanced_arc (record028388367 body) 1 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 13 8 14 14) p ≤ 14; decide)
  universal := by exact @case028388367

def g531 : Edges 16 := [(0,14), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,0), (8,9), (10,9), (11,9), (12,9), (13,9), (15,0)]

def g532 : Edges 9 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (8,0)]

def g533 : Edges 9 := [(0,1), (0,8), (2,1), (2,3), (2,4), (2,5), (2,6), (7,0)]

noncomputable def middle103grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle103 : PortOrder.Middle (edge g533) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g533) middle103grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (6,2,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g533) (edge g37) middle103grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g532p1 : Rule (edge g532) :=
  labelled_rule g532 g1 g300 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg300) (by decide) (by decide)

def g534 : Edges 8 := [(0,6), (1,0), (7,0)]

def g535 : Edges 4 := [(0,2), (1,0), (3,0)]

def g535p0 : Rule (edge g535) :=
  labelled_rule g535 g9 g37 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg37) (by decide) (by decide)

theorem boundg535 : Universal (edge g535) 5 :=
  by_window ([g535p0] : List (Rule (edge g535))).get 5 2 1 (by decide) (by decide)

theorem boundg534 : Universal (edge g534) 8 :=
  combine_pieces g534 g535 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3]).get
    5 4 (by exact @boundg535) (by exact @boundg2) (by decide) (by decide)

def g532p2 : Rule (edge g532) :=
  labelled_rule g532 g534 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg534) (by exact @boundg1) (by decide) (by decide)

theorem boundg532 : Universal (edge g532) 14 :=
  ScoreSeed.by_scores ([g532p1, g532p2] : List (Rule (edge g532))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g532) (E:=edge g533) (by decide) middle103 (by decide))

noncomputable def a18roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 9 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 9)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

noncomputable def a18 : PortOrder.Rule (edge g531) :=
  PortOrder.labelled g531 (PortOrder.four 1 9 4 0) (PortOrder.four 1 14 4 0) (PortOrder.four 10 14 14 0)
    (PortOrder.forests g37 g532 g2 g1) (PortOrder.four_bounds g37 g532 g2 g1 (by exact @boundg37) (by exact @boundg532) (by exact @boundg2) (by exact @boundg1))
    a18roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g531.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g532 g2 g1) p)) (a18roles e.1) (a18roles e.2)))=true by decide) e he))
    [(false,true), (false,false), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked028388368 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 1=x ∧ f 2=y ∧ ∀ u v,edge g531 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a18 1 2 rfl rfl (by decide) R ht x y xy dx dy

def g536 : Edges 15 := [(0,13), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (9,8), (10,8), (11,8), (12,8), (14,0)]

theorem boundg536 : Universal (edge g536) 18 :=
  combine_pieces g536 g510 g291 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    15 8 (by exact @boundg510) (by exact @boundg291) (by decide) (by decide)

def g531p8 : Rule (edge g531) :=
  labelled_rule g531 g1 g536 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg1) (by exact @boundg536) (by decide) (by decide)

theorem case028388368 : Universal (edge g531) 30 :=
  PortOrder.by_crossing ([g531p8] : List (Rule (edge g531))).get ([a18] : List (PortOrder.Rule (edge g531))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles028388368 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 9 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 9)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

noncomputable def record028388368 (body : ∀ p,Universal (edge ((PortOrder.forests g37 g532 g2 g1) p)) ((PortOrder.four 1 11 4 0) p)) : PortOrder.Rule (edge g531) :=
  PortOrder.labelled g531 (PortOrder.four 1 9 4 0) (PortOrder.four 1 11 4 0) (PortOrder.four 1 12 14 0) (PortOrder.forests g37 g532 g2 g1) body roles028388368 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g531.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g37 g532 g2 g1) p)) (roles028388368 e.1) (roles028388368 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry028388368 : PortOrder.Entry where
  id := "c16-028388368"
  tree := g531
  left := 1
  right := 2
  size := (PortOrder.four 1 9 4 0)
  budget := (PortOrder.four 1 11 4 0)
  pieces := (PortOrder.forests g37 g532 g2 g1)
  marked := fun body => PortOrder.on_balanced_arc (record028388368 body) 1 2 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 1 12 14 0) p ≤ 14; decide)
  universal := by exact @case028388368

def g537 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (10,9), (11,9), (12,0), (12,13), (14,13), (15,13)]

def g538 : Edges 16 := [(0,1), (0,8), (0,12), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]

noncomputable def middle104grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0]).get

theorem middle104 : PortOrder.Middle (edge g538) 30 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g538) middle104grade 30 11 16 {9}
    [(8,9,true,0), (0,8,false,0), (1,0,true,0), (12,0,true,0), (2,1,false,0), (13,12,false,0), (3,2,true,0), (7,2,true,0), (14,13,true,0), (15,13,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g538) (edge g37) middle104grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g539 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (9,8), (10,8), (11,12), (13,12), (14,12)]

def g540 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1)]

def g541 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5)]

def g542 : Edges 6 := [(0,1), (5,1)]

def g543 : Edges 3 := [(0,1), (2,1)]

def g543p0 : Rule (edge g543) :=
  labelled_rule g543 g1 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg1) (by exact @boundg7) (by decide) (by decide)

theorem boundg543 : Universal (edge g543) 4 :=
  by_window ([g543p0] : List (Rule (edge g543))).get 4 0 2 (by decide) (by decide)

theorem boundg542 : Universal (edge g542) 6 :=
  combine_pieces g542 g543 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    4 3 (by exact @boundg543) (by exact @boundg25) (by decide) (by decide)

def g540p2 : Rule (edge g540) :=
  labelled_rule g540 g1 g542 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg542) (by decide) (by decide)

theorem boundg540 : Universal (edge g540) 12 :=
  by_window ([g540p2] : List (Rule (edge g540))).get 12 0 6 (by decide) (by decide)

theorem boundg541 : Universal (edge g541) 10 :=
  combine_pieces g541 g22 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 6 (by exact @boundg22) (by exact @boundg22) (by decide) (by decide)

theorem boundg539 : Universal (edge g539) 17 :=
  combine_pieces g539 g540 g541 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 10 (by exact @boundg540) (by exact @boundg541) (by decide) (by decide)

def g537p0 : Rule (edge g537) :=
  labelled_rule g537 g539 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg539) (by exact @boundg1) (by decide) (by decide)

def g544 : Edges 15 := [(2,1), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,12)]

def g545 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6)]

def g546 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,0)]

def g547 : Edges 9 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8)]

noncomputable def middle105grade : Fin 9 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle105 : PortOrder.Middle (edge g547) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g547) middle105grade 16 7 9 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (5,0,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g547) (edge g37) middle105grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g548 : Edges 8 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,5)]

def g549 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

def g550 : Edges 4 := [(2,1), (3,1)]

theorem boundg550 : Universal (edge g550) 4 :=
  combine_pieces g550 g14 g37 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg14) (by exact @boundg37) (by decide) (by decide)

def g549p1 : Rule (edge g549) :=
  labelled_rule g549 g1 g550 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg550) (by decide) (by decide)

theorem boundg549 : Universal (edge g549) 8 :=
  by_window ([g549p1] : List (Rule (edge g549))).get 8 0 4 (by decide) (by decide)

theorem boundg548 : Universal (edge g548) 9 :=
  combine_pieces g548 g549 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg549) (by exact @boundg14) (by decide) (by decide)

def g545p1 : Rule (edge g545) :=
  labelled_rule g545 g1 g548 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg1) (by exact @boundg548) (by decide) (by decide)

def g545p0 : Rule (edge g545) :=
  labelled_rule g545 g541 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg541) (by exact @boundg1) (by decide) (by decide)

theorem boundg545 : Universal (edge g545) 16 :=
  ScoreSeed.by_scores ([g545p1, g545p0] : List (Rule (edge g545))).get 16 6 8 (by decide) (PortOrder.turn_middle (D:=edge g545) (E:=edge g547) (by decide) middle105 (by decide))

def g551 : Edges 5 := [(4,0)]

theorem boundg551 : Universal (edge g551) 5 :=
  combine_pieces g551 g7 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg7) (by exact @boundg25) (by decide) (by decide)

def g546p1 : Rule (edge g546) :=
  labelled_rule g546 g1 g551 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg551) (by decide) (by decide)

theorem boundg546 : Universal (edge g546) 10 :=
  by_window ([g546p1] : List (Rule (edge g546))).get 10 0 5 (by decide) (by decide)

theorem boundg544 : Universal (edge g544) 19 :=
  combine_pieces g544 g545 g546 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 10 (by exact @boundg545) (by exact @boundg546) (by decide) (by decide)

def g537p1 : Rule (edge g537) :=
  labelled_rule g537 g1 g544 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg1) (by exact @boundg544) (by decide) (by decide)

theorem case117865175 : Universal (edge g537) 30 :=
  ScoreSeed.by_scores ([g537p0, g537p1] : List (Rule (edge g537))).get 30 13 18 (by decide) (PortOrder.turn_middle (D:=edge g537) (E:=edge g538) (by decide) middle104 (by decide))

def g552 : Edges 11 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (9,8), (10,8)]

noncomputable def roles117865175 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def record117865175 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g25 g552 g1) p)) ((PortOrder.four 0 3 12 0) p)) : PortOrder.Rule (edge g537) :=
  PortOrder.labelled g537 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0) (PortOrder.forests g1 g25 g552 g1) body roles117865175 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g537.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g25 g552 g1) p)) (roles117865175 e.1) (roles117865175 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry117865175 : PortOrder.Entry where
  id := "c16-117865175"
  tree := g537
  left := 3
  right := 2
  size := (PortOrder.four 0 3 11 0)
  budget := (PortOrder.four 0 3 12 0)
  pieces := (PortOrder.forests g1 g25 g552 g1)
  marked := fun body => PortOrder.on_balanced_arc (record117865175 body) 3 2 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 12 0) p ≤ 14; decide)
  universal := by exact @case117865175

def g553 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (11,15), (13,12), (14,12)]

def g554 : Edges 4 := [(1,0), (2,0)]

def g555 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,7), (9,7)]

theorem boundg554 : Universal (edge g554) 4 :=
  combine_pieces g554 g14 g37 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg14) (by exact @boundg37) (by decide) (by decide)

def g556 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g556p2 : Rule (edge g556) :=
  labelled_rule g556 g1 g395 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg395) (by decide) (by decide)

theorem boundg556 : Universal (edge g556) 8 :=
  by_window ([g556p2] : List (Rule (edge g556))).get 8 0 4 (by decide) (by decide)

theorem boundg555 : Universal (edge g555) 13 :=
  combine_pieces g555 g556 g549 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg556) (by exact @boundg549) (by decide) (by decide)

noncomputable def a19roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a19 : PortOrder.Rule (edge g553) :=
  PortOrder.labelled g553 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g554 g555 g1) (PortOrder.four_bounds g1 g554 g555 g1 (by exact @boundg1) (by exact @boundg554) (by exact @boundg555) (by exact @boundg1))
    a19roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g553.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g555 g1) p)) (a19roles e.1) (a19roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked124415525 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g553 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a19 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case124415525 : Universal (edge g553) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g553))).get ([a19] : List (PortOrder.Rule (edge g553))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles124415525 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record124415525 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g554 g555 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g553) :=
  PortOrder.labelled g553 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g554 g555 g1) body roles124415525 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g553.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g555 g1) p)) (roles124415525 e.1) (roles124415525 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry124415525 : PortOrder.Entry where
  id := "c16-124415525"
  tree := g553
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g554 g555 g1)
  marked := fun body => PortOrder.on_balanced_arc (record124415525 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case124415525

def g557 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (11,15), (13,12), (14,12)]

def g558 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9)]

def g559 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

def g560 : Edges 4 := [(1,0), (2,1), (2,3)]

def g560p1 : Rule (edge g560) :=
  labelled_rule g560 g44 g37 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1]).get
    2 1 (by exact @boundg44) (by exact @boundg37) (by decide) (by decide)

def g560p3 : Rule (edge g560) :=
  labelled_rule g560 g193 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ())]).get
    3 0 (by exact @boundg193) (by exact @boundg1) (by decide) (by decide)

theorem boundg560 : Universal (edge g560) 4 :=
  by_window ([g560p1, g560p3] : List (Rule (edge g560))).get 4 2 0 (by decide) (by decide)

def g559p3 : Rule (edge g559) :=
  labelled_rule g559 g560 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3]).get
    4 0 (by exact @boundg560) (by exact @boundg1) (by decide) (by decide)

noncomputable def a20roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 0 1) p)) :=
  ([.inr ⟨(true,true),(0 : Fin 1)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a20 : PortOrder.Rule (edge g559) :=
  PortOrder.labelled g559 (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 3)
    (PortOrder.forests g1 g9 g1 g37) (PortOrder.four_bounds g1 g9 g1 g37 (by exact @boundg1) (by exact @boundg9) (by exact @boundg1) (by exact @boundg37))
    a20roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g559.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g1 g37) p)) (a20roles e.1) (a20roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg559 : Universal (edge g559) 7 :=
  PortOrder.by_crossing ([g559p3] : List (Rule (edge g559))).get ([a20] : List (PortOrder.Rule (edge g559))).get 7 3 (by decide) (by decide) (by decide)

theorem boundg558 : Universal (edge g558) 12 :=
  combine_pieces g558 g556 g559 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg556) (by exact @boundg559) (by decide) (by decide)

noncomputable def a21roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a21 : PortOrder.Rule (edge g557) :=
  PortOrder.labelled g557 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g554 g558 g1) (PortOrder.four_bounds g1 g554 g558 g1 (by exact @boundg1) (by exact @boundg554) (by exact @boundg558) (by exact @boundg1))
    a21roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g557.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g558 g1) p)) (a21roles e.1) (a21roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked124415537 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g557 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a21 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case124415537 : Universal (edge g557) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g557))).get ([a21] : List (PortOrder.Rule (edge g557))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles124415537 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record124415537 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g554 g558 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g557) :=
  PortOrder.labelled g557 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g554 g558 g1) body roles124415537 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g557.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g558 g1) p)) (roles124415537 e.1) (roles124415537 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry124415537 : PortOrder.Entry where
  id := "c16-124415537"
  tree := g557
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g554 g558 g1)
  marked := fun body => PortOrder.on_balanced_arc (record124415537 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case124415537

def g561 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (11,15), (13,12), (14,12)]

def g562 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

def g563 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

def g563p2 : Rule (edge g563) :=
  labelled_rule g563 g9 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1]).get
    2 2 (by exact @boundg9) (by exact @boundg7) (by decide) (by decide)

def g564 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg564 : Universal (edge g564) 4 :=
  linear g564 ([3, 2, 1, 0]).get (by decide) (by decide)

def g563p3 : Rule (edge g563) :=
  labelled_rule g563 g1 g564 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg564) (by decide) (by decide)

theorem boundg563 : Universal (edge g563) 6 :=
  by_window ([g563p2, g563p3] : List (Rule (edge g563))).get 6 0 2 (by decide) (by decide)

theorem boundg562 : Universal (edge g562) 11 :=
  combine_pieces g562 g556 g563 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg556) (by exact @boundg563) (by decide) (by decide)

noncomputable def a22roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a22 : PortOrder.Rule (edge g561) :=
  PortOrder.labelled g561 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g1 g554 g562 g1) (PortOrder.four_bounds g1 g554 g562 g1 (by exact @boundg1) (by exact @boundg554) (by exact @boundg562) (by exact @boundg1))
    a22roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g561.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g562 g1) p)) (a22roles e.1) (a22roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked124415561 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g561 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a22 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case124415561 : Universal (edge g561) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g561))).get ([a22] : List (PortOrder.Rule (edge g561))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles124415561 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record124415561 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g554 g562 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g561) :=
  PortOrder.labelled g561 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g554 g562 g1) body roles124415561 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g561.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g554 g562 g1) p)) (roles124415561 e.1) (roles124415561 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry124415561 : PortOrder.Entry where
  id := "c16-124415561"
  tree := g561
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g554 g562 g1)
  marked := fun body => PortOrder.on_balanced_arc (record124415561 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case124415561

def g565 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12)]

def g566 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6), (7,8), (9,6)]

theorem boundg566 : Universal (edge g566) 13 :=
  combine_pieces g566 g549 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg549) (by exact @boundg33) (by decide) (by decide)

noncomputable def a23roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a23 : PortOrder.Rule (edge g565) :=
  PortOrder.labelled g565 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g8 g566 g1) (PortOrder.four_bounds g1 g8 g566 g1 (by exact @boundg1) (by exact @boundg8) (by exact @boundg566) (by exact @boundg1))
    a23roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g565.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g566 g1) p)) (a23roles e.1) (a23roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked125393888 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g565 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a23 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case125393888 : Universal (edge g565) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g565))).get ([a23] : List (PortOrder.Rule (edge g565))).get 30 15 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
