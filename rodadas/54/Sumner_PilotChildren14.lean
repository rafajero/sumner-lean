import Sumner_PilotChildren13

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g507 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0), (10,2)]

noncomputable def middle129grade : Fin 11 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle129 : PortOrder.Middle (edge g507) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g507) middle129grade 15 6 8 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,0,false,0), (6,1,true,0), (10,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g507) (edge g2) middle129grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g508 : Edges 9 := [(0,5), (1,2), (1,3), (1,4), (5,6), (7,0), (8,1)]

theorem boundg508 : Universal (edge g508) 9 :=
  combine_pieces g508 g4 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inl 4]).get
    7 4 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

def g507p1 : Rule (edge g507) :=
  labelled_rule g507 g508 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg508) (by exact @boundg2) (by decide) (by decide)

def g507p2 : Rule (edge g507) :=
  labelled_rule g507 g2 g480 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg2) (by exact @boundg480) (by decide) (by decide)

def g509 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0), (9,2)]

noncomputable def middle130grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle130 : PortOrder.Middle (edge g509) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g509) middle130grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (5,1,true,0), (6,0,true,0), (7,6,true,0), (8,0,false,0), (9,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g509) (edge g2) middle130grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g510 : Edges 8 := [(0,4), (1,0), (1,2), (1,3), (5,6), (7,1)]

theorem boundg510 : Universal (edge g510) 8 :=
  combine_pieces g510 g490 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    8 2 (by exact @boundg490) (by exact @boundg9) (by decide) (by decide)

def g509p0 : Rule (edge g509) :=
  labelled_rule g509 g2 g510 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg510) (by decide) (by decide)

def g511 : Edges 8 := [(0,4), (1,2), (1,3), (4,5), (6,0), (7,1)]

theorem boundg511 : Universal (edge g511) 8 :=
  combine_pieces g511 g18 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inl 3]).get
    5 4 (by exact @boundg18) (by exact @boundg11) (by decide) (by decide)

def g509p1 : Rule (edge g509) :=
  labelled_rule g509 g511 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg511) (by exact @boundg2) (by decide) (by decide)

def g512 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0), (8,2)]

noncomputable def middle131grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle131 : PortOrder.Middle (edge g512) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g512) middle131grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (7,0,false,0), (3,2,true,0), (6,5,true,0), (8,2,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g512) (edge g2) middle131grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g513 : Edges 7 := [(0,3), (1,0), (1,2), (4,5), (6,1)]

theorem boundg513 : Universal (edge g513) 7 :=
  combine_pieces g513 g505 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg505) (by exact @boundg9) (by decide) (by decide)

def g512p0 : Rule (edge g512) :=
  labelled_rule g512 g2 g513 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg513) (by decide) (by decide)

def g514 : Edges 7 := [(0,3), (1,2), (3,4), (5,0), (6,1)]

theorem boundg514 : Universal (edge g514) 7 :=
  combine_pieces g514 g11 g30 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inr 2]).get
    4 3 (by exact @boundg11) (by exact @boundg30) (by decide) (by decide)

def g512p1 : Rule (edge g512) :=
  labelled_rule g512 g514 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg514) (by exact @boundg2) (by decide) (by decide)

def g515 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0), (7,2)]

noncomputable def middle132grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle132 : PortOrder.Middle (edge g515) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g515) middle132grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (7,2,false,0), (5,4,true,0), (6,0,false,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g515) (edge g2) middle132grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g516 : Edges 6 := [(0,2), (1,0), (3,4), (5,1)]

def g517 : Edges 4 := [(0,2), (1,0), (3,1)]

theorem boundg517 : Universal (edge g517) 4 :=
  linear g517 ([2, 1, 3, 0]).get (by decide) (by decide)

theorem boundg516 : Universal (edge g516) 6 :=
  combine_pieces g516 g517 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    4 2 (by exact @boundg517) (by exact @boundg9) (by decide) (by decide)

def g515p0 : Rule (edge g515) :=
  labelled_rule g515 g2 g516 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg516) (by decide) (by decide)

def g518 : Edges 6 := [(0,2), (2,3), (4,0), (5,1)]

theorem boundg518 : Universal (edge g518) 6 :=
  combine_pieces g518 g11 g14 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    4 2 (by exact @boundg11) (by exact @boundg14) (by decide) (by decide)

def g515p1 : Rule (edge g515) :=
  labelled_rule g515 g518 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg518) (by exact @boundg2) (by decide) (by decide)

def g519 : Edges 7 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,2)]

noncomputable def middle133grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle133 : PortOrder.Middle (edge g519) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g519) middle133grade 9 4 4 {0}
    [(1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (6,2,false,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g519) (edge g2) middle133grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g520 : Edges 5 := [(1,0), (2,3), (4,1)]

theorem boundg520 : Universal (edge g520) 5 :=
  combine_pieces g520 g122 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    3 2 (by exact @boundg122) (by exact @boundg9) (by decide) (by decide)

def g519p0 : Rule (edge g519) :=
  labelled_rule g519 g2 g520 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg520) (by decide) (by decide)

def g519p1 : Rule (edge g519) :=
  labelled_rule g519 g518 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg518) (by exact @boundg10) (by decide) (by decide)

def g521 : Edges 5 := [(0,1), (2,1), (3,0), (4,2)]

theorem boundg521 : Universal (edge g521) 5 :=
  PortSmall.certified g521 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([1, 4, 3, 0, 2]).get, ([0, 1, 4, 2, 3]).get, ([0, 1, 4, 3, 2]).get, ([2, 4, 3, 1, 0]).get] (by decide) (by decide) (by decide)

def g519p3 : Rule (edge g519) :=
  labelled_rule g519 g521 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg521) (by exact @boundg2) (by decide) (by decide)

def g522 : Edges 6 := [(0,1), (0,3), (2,1), (3,4), (5,2)]

def g522p0 : Rule (edge g522) :=
  labelled_rule g522 g10 g520 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg520) (by decide) (by decide)

def g522p2 : Rule (edge g522) :=
  labelled_rule g522 g2 g497 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg497) (by decide) (by decide)

theorem boundg522 : Universal (edge g522) 8 :=
  by_window ([g522p0, g522p2] : List (Rule (edge g522))).get 8 0 4 (by decide) (by decide)

def g519p5 : Rule (edge g519) :=
  labelled_rule g519 g10 g522 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 8 (by exact @boundg10) (by exact @boundg522) (by decide) (by decide)

theorem boundg519 : Universal (edge g519) 9 :=
  ScoreSeed.by_scores ([g519p0, g519p1, g519p3, g519p5] : List (Rule (edge g519))).get 9 4 4 (by decide) middle133

def g515p3 : Rule (edge g515) :=
  labelled_rule g515 g519 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg519) (by exact @boundg10) (by decide) (by decide)

def g523 : Edges 7 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,2)]

noncomputable def middle134grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle134 : PortOrder.Middle (edge g523) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g523) middle134grade 9 4 4 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (6,2,false,0), (5,4,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g523) (edge g2) middle134grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g523p0 : Rule (edge g523) :=
  labelled_rule g523 g10 g516 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg516) (by decide) (by decide)

def g524 : Edges 5 := [(0,2), (2,3), (4,1)]

theorem boundg524 : Universal (edge g524) 5 :=
  combine_pieces g524 g181 g14 ([.inl 0, .inr 0, .inl 1, .inl 2, .inr 1]).get
    3 2 (by exact @boundg181) (by exact @boundg14) (by decide) (by decide)

def g523p1 : Rule (edge g523) :=
  labelled_rule g523 g524 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg524) (by exact @boundg2) (by decide) (by decide)

def g523p2 : Rule (edge g523) :=
  labelled_rule g523 g2 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg2) (by exact @boundg57) (by decide) (by decide)

def g523p3 : Rule (edge g523) :=
  labelled_rule g523 g522 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg522) (by exact @boundg10) (by decide) (by decide)

theorem boundg523 : Universal (edge g523) 9 :=
  ScoreSeed.by_scores ([g523p0, g523p1, g523p2, g523p3] : List (Rule (edge g523))).get 9 4 4 (by decide) middle134

def g515p6 : Rule (edge g515) :=
  labelled_rule g515 g10 g523 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 9 (by exact @boundg10) (by exact @boundg523) (by decide) (by decide)

theorem boundg515 : Universal (edge g515) 10 :=
  ScoreSeed.by_scores ([g515p0, g515p1, g515p3, g515p6] : List (Rule (edge g515))).get 10 4 5 (by decide) middle132

def g512p3 : Rule (edge g512) :=
  labelled_rule g512 g515 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg515) (by exact @boundg10) (by decide) (by decide)

def g525 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,2)]

noncomputable def middle135grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle135 : PortOrder.Middle (edge g525) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g525) middle135grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,true,0), (7,2,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g525) (edge g2) middle135grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g525p0 : Rule (edge g525) :=
  labelled_rule g525 g10 g513 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg513) (by decide) (by decide)

def g526 : Edges 6 := [(0,3), (1,2), (3,4), (5,1)]

theorem boundg526 : Universal (edge g526) 6 :=
  combine_pieces g526 g181 g30 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inr 2]).get
    3 3 (by exact @boundg181) (by exact @boundg30) (by decide) (by decide)

def g525p1 : Rule (edge g525) :=
  labelled_rule g525 g526 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg526) (by exact @boundg2) (by decide) (by decide)

def g525p2 : Rule (edge g525) :=
  labelled_rule g525 g2 g506 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg2) (by exact @boundg506) (by decide) (by decide)

def g525p3 : Rule (edge g525) :=
  labelled_rule g525 g523 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg523) (by exact @boundg10) (by decide) (by decide)

theorem boundg525 : Universal (edge g525) 10 :=
  ScoreSeed.by_scores ([g525p0, g525p1, g525p2, g525p3] : List (Rule (edge g525))).get 10 4 5 (by decide) middle135

def g512p7 : Rule (edge g512) :=
  labelled_rule g512 g10 g525 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg525) (by decide) (by decide)

theorem boundg512 : Universal (edge g512) 12 :=
  ScoreSeed.by_scores ([g512p0, g512p1, g512p3, g512p7] : List (Rule (edge g512))).get 12 5 6 (by decide) middle131

def g509p3 : Rule (edge g509) :=
  labelled_rule g509 g512 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg512) (by exact @boundg10) (by decide) (by decide)

def g527 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,2)]

noncomputable def middle136grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle136 : PortOrder.Middle (edge g527) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g527) middle136grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,true,0), (5,1,true,0), (8,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g527) (edge g2) middle136grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g527p0 : Rule (edge g527) :=
  labelled_rule g527 g10 g510 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg510) (by decide) (by decide)

def g528 : Edges 7 := [(0,4), (1,2), (1,3), (4,5), (6,1)]

theorem boundg528 : Universal (edge g528) 7 :=
  combine_pieces g528 g18 g181 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inl 3]).get
    5 3 (by exact @boundg18) (by exact @boundg181) (by decide) (by decide)

def g527p1 : Rule (edge g527) :=
  labelled_rule g527 g528 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg528) (by exact @boundg2) (by decide) (by decide)

def g527p2 : Rule (edge g527) :=
  labelled_rule g527 g2 g500 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg500) (by decide) (by decide)

def g527p3 : Rule (edge g527) :=
  labelled_rule g527 g525 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg525) (by exact @boundg10) (by decide) (by decide)

theorem boundg527 : Universal (edge g527) 12 :=
  ScoreSeed.by_scores ([g527p0, g527p1, g527p2, g527p3] : List (Rule (edge g527))).get 12 5 6 (by decide) middle136

def g509p8 : Rule (edge g509) :=
  labelled_rule g509 g10 g527 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg527) (by decide) (by decide)

theorem boundg509 : Universal (edge g509) 14 :=
  ScoreSeed.by_scores ([g509p0, g509p1, g509p3, g509p8] : List (Rule (edge g509))).get 14 6 7 (by decide) middle130

def g507p3 : Rule (edge g507) :=
  labelled_rule g507 g509 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg509) (by exact @boundg10) (by decide) (by decide)

def g529 : Edges 10 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,2)]

noncomputable def middle137grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle137 : PortOrder.Middle (edge g529) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g529) middle137grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (6,1,true,0), (9,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g529) (edge g2) middle137grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g530 : Edges 8 := [(0,5), (1,2), (1,3), (1,4), (5,6), (7,1)]

theorem boundg530 : Universal (edge g530) 8 :=
  combine_pieces g530 g4 g181 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inl 4]).get
    7 3 (by exact @boundg4) (by exact @boundg181) (by decide) (by decide)

def g529p1 : Rule (edge g529) :=
  labelled_rule g529 g530 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg530) (by exact @boundg2) (by decide) (by decide)

def g531 : Edges 8 := [(0,1), (0,6), (1,5), (6,7)]

theorem boundg531 : Universal (edge g531) 8 :=
  combine_pieces g531 g57 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg57) (by exact @boundg7) (by decide) (by decide)

def g529p2 : Rule (edge g529) :=
  labelled_rule g529 g2 g531 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg531) (by decide) (by decide)

def g532 : Edges 9 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,7), (8,1)]

def g533 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,1)]

def g533p1 : Rule (edge g533) :=
  labelled_rule g533 g2 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg2) (by exact @boundg94) (by decide) (by decide)

theorem boundg533 : Universal (edge g533) 11 :=
  by_window ([g533p1] : List (Rule (edge g533))).get 11 1 5 (by decide) (by decide)

theorem boundg532 : Universal (edge g532) 11 :=
  combine_pieces g532 g533 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    11 2 (by exact @boundg533) (by exact @boundg9) (by decide) (by decide)

def g529p0 : Rule (edge g529) :=
  labelled_rule g529 g10 g532 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg10) (by exact @boundg532) (by decide) (by decide)

def g529p3 : Rule (edge g529) :=
  labelled_rule g529 g527 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg527) (by exact @boundg10) (by decide) (by decide)

theorem boundg529 : Universal (edge g529) 14 :=
  ScoreSeed.by_scores ([g529p1, g529p2, g529p0, g529p3] : List (Rule (edge g529))).get 14 6 7 (by decide) middle137

def g507p9 : Rule (edge g507) :=
  labelled_rule g507 g10 g529 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg529) (by decide) (by decide)

theorem boundg507 : Universal (edge g507) 15 :=
  ScoreSeed.by_scores ([g507p1, g507p2, g507p3, g507p9] : List (Rule (edge g507))).get 15 6 8 (by decide) middle129

def g477p6 : Rule (edge g477) :=
  labelled_rule g477 g10 g507 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg10) (by exact @boundg507) (by decide) (by decide)

theorem boundg477 : Universal (edge g477) 16 :=
  ScoreSeed.by_scores ([g477p1, g477p2, g477p0, g477p3, g477p6] : List (Rule (edge g477))).get 16 6 8 (by decide) middle125

theorem boundg476 : Universal (edge g476) 16 :=
  combine_pieces g476 g477 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg477) (by exact @boundg7) (by decide) (by decide)

def g475p9 : Rule (edge g475) :=
  labelled_rule g475 g2 g476 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 16 (by exact @boundg2) (by exact @boundg476) (by decide) (by decide)

def g534 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,2)]

noncomputable def middle138grade : Fin 16 → ℕ := ([0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle138 : PortOrder.Middle (edge g534) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g534) middle138grade 26 10 14 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,1,true,0), (13,7,true,0), (14,0,false,0), (15,2,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g534) (edge g2) middle138grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g535 : Edges 14 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g536 : Edges 11 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle139grade : Fin 11 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle139 : PortOrder.Middle (edge g536) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g536) middle139grade 15 6 8 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (10,0,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g536) (edge g2) middle139grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g537 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg537 : Universal (edge g537) 9 :=
  combine_pieces g537 g4 g11 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

def g536p3 : Rule (edge g536) :=
  labelled_rule g536 g537 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg537) (by exact @boundg2) (by decide) (by decide)

def g538 : Edges 9 := [(0,1), (0,3), (1,2), (3,7), (8,0)]

theorem boundg538 : Universal (edge g538) 9 :=
  combine_pieces g538 g55 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    7 3 (by exact @boundg55) (by exact @boundg7) (by decide) (by decide)

def g536p4 : Rule (edge g536) :=
  labelled_rule g536 g2 g538 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg538) (by decide) (by decide)

def g539 : Edges 10 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

noncomputable def middle140grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle140 : PortOrder.Middle (edge g539) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g539) middle140grade 14 6 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,2,true,0), (9,0,false,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g539) (edge g2) middle140grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g540 : Edges 8 := [(0,1), (2,3), (2,4), (2,5), (6,2), (7,0)]

theorem boundg540 : Universal (edge g540) 8 :=
  combine_pieces g540 g4 g30 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    7 3 (by exact @boundg4) (by exact @boundg30) (by decide) (by decide)

def g539p2 : Rule (edge g539) :=
  labelled_rule g539 g540 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg540) (by exact @boundg2) (by decide) (by decide)

def g541 : Edges 8 := [(0,1), (0,2), (2,6), (7,0)]

theorem boundg541 : Universal (edge g541) 8 :=
  combine_pieces g541 g56 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg56) (by exact @boundg7) (by decide) (by decide)

def g539p3 : Rule (edge g539) :=
  labelled_rule g539 g2 g541 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg541) (by decide) (by decide)

def g539p1 : Rule (edge g539) :=
  labelled_rule g539 g43 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg43) (by exact @boundg10) (by decide) (by decide)

def g542 : Edges 9 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0)]

noncomputable def middle141grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle141 : PortOrder.Middle (edge g542) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g542) middle141grade 13 6 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,0,false,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g542) (edge g2) middle141grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g543 : Edges 7 := [(0,1), (2,3), (2,4), (2,5), (6,0)]

theorem boundg543 : Universal (edge g543) 7 :=
  combine_pieces g543 g49 g30 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    6 3 (by exact @boundg49) (by exact @boundg30) (by decide) (by decide)

def g542p2 : Rule (edge g542) :=
  labelled_rule g542 g543 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg543) (by exact @boundg2) (by decide) (by decide)

def g542p3 : Rule (edge g542) :=
  labelled_rule g542 g10 g541 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg541) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
