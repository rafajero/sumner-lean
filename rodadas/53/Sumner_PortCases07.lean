import Sumner_PortCases06

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g384 : Edges 13 := [(0,1), (0,8), (1,7), (2,1), (3,2), (4,2), (5,2), (6,2), (11,0), (12,0)]

theorem boundg384 : Universal (edge g384) 15 :=
  combine_pieces g384 g293 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10]).get
    15 2 (by exact @boundg293) (by exact @boundg9) (by decide) (by decide)

def g378p9 : Rule (edge g378) :=
  labelled_rule g378 g9 g384 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inr (.inl 11), .inr (.inl 12)]).get
    2 15 (by exact @boundg9) (by exact @boundg384) (by decide) (by decide)

def g385 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (3,2), (4,2), (5,2), (8,7), (8,9), (8,10), (11,8), (12,8), (13,0), (14,0)]

noncomputable def middle70grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle70 : PortOrder.Middle (edge g385) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g385) middle70grade 24 9 13 {8}
    [(7,8,true,0), (11,8,false,0), (12,8,false,0), (0,7,false,0), (1,0,true,0), (13,0,false,0), (6,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (14,0,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g385) (edge g37) middle70grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g386 : Edges 12 := [(0,5), (1,0), (2,1), (3,1), (4,1), (7,6), (7,8), (7,9), (10,7), (11,7)]

theorem boundg386 : Universal (edge g386) 14 :=
  combine_pieces g386 g379 g119 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @boundg379) (by exact @boundg119) (by decide) (by decide)

def g385p0 : Rule (edge g385) :=
  labelled_rule g385 g9 g386 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 14 (by exact @boundg9) (by exact @boundg386) (by decide) (by decide)

def g387 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (9,6), (10,6), (11,0), (12,0)]

def g388 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (8,0)]

def g389 : Edges 6 := [(0,1), (4,0), (5,0)]

theorem boundg389 : Universal (edge g389) 6 :=
  combine_pieces g389 g241 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    5 2 (by exact @boundg241) (by exact @boundg9) (by decide) (by decide)

def g388p2 : Rule (edge g388) :=
  labelled_rule g388 g9 g389 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg9) (by exact @boundg389) (by decide) (by decide)

def g390 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,0), (7,0)]

noncomputable def middle71grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle71 : PortOrder.Middle (edge g390) 11 3 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g390) middle71grade 11 3 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (6,0,false,0), (7,0,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g390) (edge g37) middle71grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g390p2 : Rule (edge g390) :=
  labelled_rule g390 g37 g389 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg37) (by exact @boundg389) (by decide) (by decide)

def g391 : Edges 7 := [(1,2), (1,3), (4,1), (5,0), (6,0)]

theorem boundg391 : Universal (edge g391) 8 :=
  combine_pieces g391 g14 g56 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2]).get
    4 5 (by exact @boundg14) (by exact @boundg56) (by decide) (by decide)

def g390p1 : Rule (edge g390) :=
  labelled_rule g390 g391 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg391) (by exact @boundg1) (by decide) (by decide)

def g392 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,0)]

noncomputable def middle72grade : Fin 7 → ℕ := ([0, 0, 4, 0, 0, 0, 0]).get

theorem middle72 : PortOrder.Middle (edge g392) 9 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g392) middle72grade 9 3 4 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (6,0,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g392) (edge g37) middle72grade {2} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g392p1 : Rule (edge g392) :=
  labelled_rule g392 g55 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg55) (by exact @boundg1) (by decide) (by decide)

def g393 : Edges 5 := [(0,1), (4,0)]

theorem boundg393 : Universal (edge g393) 5 :=
  combine_pieces g393 g49 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    3 2 (by exact @boundg49) (by exact @boundg9) (by decide) (by decide)

def g392p2 : Rule (edge g392) :=
  labelled_rule g392 g37 g393 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg37) (by exact @boundg393) (by decide) (by decide)

def g394 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (5,2)]

def g395 : Edges 4 := [(0,1)]

theorem boundg395 : Universal (edge g395) 4 :=
  combine_pieces g395 g44 g9 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg44) (by exact @boundg9) (by decide) (by decide)

def g394p2 : Rule (edge g394) :=
  labelled_rule g394 g37 g395 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg395) (by decide) (by decide)

def g396 : Edges 5 := [(1,0), (1,2), (1,3), (4,1)]

def g396p1 : Rule (edge g396) :=
  labelled_rule g396 g37 g25 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 3 (by exact @boundg37) (by exact @boundg25) (by decide) (by decide)

theorem boundg396 : Universal (edge g396) 7 :=
  by_window ([g396p1] : List (Rule (edge g396))).get 7 1 3 (by decide) (by decide)

def g394p0 : Rule (edge g394) :=
  labelled_rule g394 g1 g396 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 7 (by exact @boundg1) (by exact @boundg396) (by decide) (by decide)

theorem boundg394 : Universal (edge g394) 8 :=
  by_window ([g394p2, g394p0] : List (Rule (edge g394))).get 8 0 4 (by decide) (by decide)

def g392p6 : Rule (edge g392) :=
  labelled_rule g392 g1 g394 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ())]).get
    0 8 (by exact @boundg1) (by exact @boundg394) (by decide) (by decide)

theorem boundg392 : Universal (edge g392) 9 :=
  ScoreSeed.by_scores ([g392p1, g392p2, g392p6] : List (Rule (edge g392))).get 9 3 4 (by decide) middle72

def g390p6 : Rule (edge g390) :=
  labelled_rule g390 g1 g392 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg392) (by decide) (by decide)

theorem boundg390 : Universal (edge g390) 11 :=
  ScoreSeed.by_scores ([g390p2, g390p1, g390p6] : List (Rule (edge g390))).get 11 3 5 (by decide) middle71

def g388p5 : Rule (edge g388) :=
  labelled_rule g388 g1 g390 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg390) (by decide) (by decide)

theorem boundg388 : Universal (edge g388) 13 :=
  by_window ([g388p2, g388p5] : List (Rule (edge g388))).get 13 0 6 (by decide) (by decide)

theorem boundg387 : Universal (edge g387) 15 :=
  combine_pieces g387 g388 g120 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @boundg388) (by exact @boundg120) (by decide) (by decide)

def g385p1 : Rule (edge g385) :=
  labelled_rule g385 g387 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg387) (by exact @boundg37) (by decide) (by decide)

def g397 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (3,2), (4,2), (7,6), (7,8), (7,9), (10,7), (11,7), (12,0), (13,0)]

def g398 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (5,1), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7)]

noncomputable def middle73grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle73 : PortOrder.Middle (edge g398) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g398) middle73grade 21 9 12 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (0,6,true,0), (12,0,true,0), (1,0,false,0), (2,1,true,0), (5,1,false,0), (3,2,true,0), (4,2,true,0), (13,0,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g398) (edge g37) middle73grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g399 : Edges 11 := [(0,4), (1,0), (2,1), (3,1), (6,5), (6,7), (6,8), (9,6), (10,6)]

theorem boundg399 : Universal (edge g399) 12 :=
  combine_pieces g399 g379 g245 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @boundg379) (by exact @boundg245) (by decide) (by decide)

def g397p0 : Rule (edge g397) :=
  labelled_rule g397 g9 g399 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg399) (by decide) (by decide)

def g400 : Edges 12 := [(0,4), (2,1), (3,1), (5,4), (5,6), (5,7), (8,5), (9,5), (10,0), (11,0)]

theorem boundg400 : Universal (edge g400) 13 :=
  combine_pieces g400 g388 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg388) (by exact @boundg14) (by decide) (by decide)

def g397p1 : Rule (edge g397) :=
  labelled_rule g397 g400 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg400) (by exact @boundg37) (by decide) (by decide)

def g401 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (6,5), (6,7), (6,8), (9,6), (10,6), (11,0), (12,0)]

def g402 : Edges 13 := [(0,11), (0,12), (1,0), (1,2), (2,3), (4,1), (5,0), (5,6), (6,9), (6,10), (7,6), (8,6)]

noncomputable def middle74grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle74 : PortOrder.Middle (edge g402) 18 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g402) middle74grade 18 8 12 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (0,5,true,0), (1,0,false,0), (2,1,true,0), (4,1,false,0), (11,0,true,0), (3,2,true,0), (12,0,true,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g402) (edge g37) middle74grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g403 : Edges 10 := [(0,3), (1,0), (2,1), (5,4), (5,6), (5,7), (8,5), (9,5)]

theorem boundg403 : Universal (edge g403) 10 :=
  combine_pieces g403 g379 g62 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg379) (by exact @boundg62) (by decide) (by decide)

def g401p0 : Rule (edge g401) :=
  labelled_rule g401 g9 g403 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg403) (by decide) (by decide)

def g404 : Edges 12 := [(0,1), (1,4), (2,1), (3,2), (5,6), (5,7), (8,5), (9,5), (10,0), (11,0)]

theorem boundg404 : Universal (edge g404) 13 :=
  combine_pieces g404 g90 g331 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg90) (by exact @boundg331) (by decide) (by decide)

def g401p5 : Rule (edge g401) :=
  labelled_rule g401 g404 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg404) (by exact @boundg1) (by decide) (by decide)

def g405 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (3,2), (6,5), (6,7), (6,8), (9,6), (10,6), (11,0)]

def g406 : Edges 12 := [(0,11), (1,0), (1,2), (2,3), (4,1), (5,0), (5,6), (6,9), (6,10), (7,6), (8,6)]

noncomputable def middle75grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]).get

theorem middle75 : PortOrder.Middle (edge g406) 16 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g406) middle75grade 16 7 10 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (0,5,true,0), (1,0,false,0), (2,1,true,0), (4,1,false,0), (3,2,true,0), (11,0,true,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g406) (edge g37) middle75grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 10 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g405p0 : Rule (edge g405) :=
  labelled_rule g405 g37 g403 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg37) (by exact @boundg403) (by decide) (by decide)

def g407 : Edges 10 := [(0,3), (2,1), (4,3), (4,5), (4,6), (7,4), (8,4), (9,0)]

def g408 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0)]

def g408p2 : Rule (edge g408) :=
  labelled_rule g408 g9 g393 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4)]).get
    2 5 (by exact @boundg9) (by exact @boundg393) (by decide) (by decide)

def g408p5 : Rule (edge g408) :=
  labelled_rule g408 g1 g392 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg392) (by decide) (by decide)

theorem boundg408 : Universal (edge g408) 11 :=
  by_window ([g408p2, g408p5] : List (Rule (edge g408))).get 11 0 5 (by decide) (by decide)

theorem boundg407 : Universal (edge g407) 11 :=
  combine_pieces g407 g408 g7 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg408) (by exact @boundg7) (by decide) (by decide)

def g405p1 : Rule (edge g405) :=
  labelled_rule g405 g407 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg407) (by exact @boundg37) (by decide) (by decide)

def g409 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (5,4), (5,6), (5,7), (8,5), (9,5), (10,0)]

noncomputable def middle76grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle76 : PortOrder.Middle (edge g409) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g409) middle76grade 15 5 7 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (1,0,true,0), (3,1,true,0), (8,5,false,0), (2,1,false,0), (10,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g409) (edge g37) middle76grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g410 : Edges 9 := [(0,2), (1,0), (4,3), (4,5), (4,6), (7,4), (8,4)]

theorem boundg410 : Universal (edge g410) 9 :=
  combine_pieces g410 g379 g68 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg379) (by exact @boundg68) (by decide) (by decide)

def g409p0 : Rule (edge g409) :=
  labelled_rule g409 g37 g410 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg410) (by decide) (by decide)

def g409p4 : Rule (edge g409) :=
  labelled_rule g409 g182 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg182) (by exact @boundg1) (by decide) (by decide)

def g411 : Edges 10 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,4), (8,4), (9,0)]

noncomputable def middle77grade : Fin 10 → ℕ := ([0, 0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle77 : PortOrder.Middle (edge g411) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g411) middle77grade 13 4 6 {4}
    [(3,4,true,0), (5,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (6,4,true,0), (7,4,false,0), (9,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g411) (edge g37) middle77grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g411p3 : Rule (edge g411) :=
  labelled_rule g411 g89 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg89) (by exact @boundg1) (by decide) (by decide)

def g412 : Edges 7 := [(0,1), (0,3), (1,2), (6,0)]

theorem boundg412 : Universal (edge g412) 7 :=
  combine_pieces g412 g296 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg296) (by exact @boundg9) (by decide) (by decide)

def g411p4 : Rule (edge g411) :=
  labelled_rule g411 g9 g412 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6)]).get
    2 7 (by exact @boundg9) (by exact @boundg412) (by decide) (by decide)

def g413 : Edges 8 := [(0,1), (3,2), (3,4), (3,5), (6,3), (7,3)]

theorem boundg413 : Universal (edge g413) 9 :=
  combine_pieces g413 g379 g44 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg379) (by exact @boundg44) (by decide) (by decide)

def g411p0 : Rule (edge g411) :=
  labelled_rule g411 g37 g413 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg413) (by decide) (by decide)

def g414 : Edges 9 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,4), (8,4)]

def g415 : Edges 6 := [(0,1), (0,3), (1,2)]

def g416 : Edges 4 := [(0,1), (0,3), (1,2)]

def g416p1 : Rule (edge g416) :=
  labelled_rule g416 g44 g37 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1]).get
    2 1 (by exact @boundg44) (by exact @boundg37) (by decide) (by decide)

def g416p3 : Rule (edge g416) :=
  labelled_rule g416 g108 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ())]).get
    3 0 (by exact @boundg108) (by exact @boundg1) (by decide) (by decide)

theorem boundg416 : Universal (edge g416) 4 :=
  by_window ([g416p1, g416p3] : List (Rule (edge g416))).get 4 2 0 (by decide) (by decide)

theorem boundg415 : Universal (edge g415) 6 :=
  combine_pieces g415 g416 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    4 2 (by exact @boundg416) (by exact @boundg9) (by decide) (by decide)

def g414p4 : Rule (edge g414) :=
  labelled_rule g414 g9 g415 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg415) (by decide) (by decide)

def g414p0 : Rule (edge g414) :=
  labelled_rule g414 g1 g413 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg1) (by exact @boundg413) (by decide) (by decide)

theorem boundg414 : Universal (edge g414) 12 :=
  by_window ([g414p4, g414p0] : List (Rule (edge g414))).get 12 0 6 (by decide) (by decide)

def g411p9 : Rule (edge g411) :=
  labelled_rule g411 g1 g414 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ())]).get
    0 12 (by exact @boundg1) (by exact @boundg414) (by decide) (by decide)

theorem boundg411 : Universal (edge g411) 13 :=
  ScoreSeed.by_scores ([g411p3, g411p4, g411p0, g411p9] : List (Rule (edge g411))).get 13 4 6 (by decide) middle77

def g409p2 : Rule (edge g409) :=
  labelled_rule g409 g1 g411 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg411) (by decide) (by decide)

def g417 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (7,0)]

theorem boundg417 : Universal (edge g417) 8 :=
  combine_pieces g417 g311 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    7 2 (by exact @boundg311) (by exact @boundg9) (by decide) (by decide)

def g409p5 : Rule (edge g409) :=
  labelled_rule g409 g9 g417 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 8 (by exact @boundg9) (by exact @boundg417) (by decide) (by decide)

theorem boundg409 : Universal (edge g409) 15 :=
  ScoreSeed.by_scores ([g409p0, g409p4, g409p2, g409p5] : List (Rule (edge g409))).get 15 5 7 (by decide) middle76

def g405p3 : Rule (edge g405) :=
  labelled_rule g405 g1 g409 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg1) (by exact @boundg409) (by decide) (by decide)

def g418 : Edges 11 := [(0,1), (0,4), (2,1), (3,2), (5,4), (5,6), (5,7), (8,5), (9,5), (10,0)]

noncomputable def middle78grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle78 : PortOrder.Middle (edge g418) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g418) middle78grade 15 5 7 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (1,0,true,0), (8,5,false,0), (2,1,false,0), (3,2,false,0), (10,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g418) (edge g37) middle78grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g419 : Edges 9 := [(1,0), (2,1), (4,3), (4,5), (4,6), (7,4), (8,4)]

theorem boundg419 : Universal (edge g419) 9 :=
  combine_pieces g419 g379 g193 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg379) (by exact @boundg193) (by decide) (by decide)

def g418p0 : Rule (edge g418) :=
  labelled_rule g418 g37 g419 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg419) (by decide) (by decide)

def g418p4 : Rule (edge g418) :=
  labelled_rule g418 g194 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg194) (by exact @boundg1) (by decide) (by decide)

def g420 : Edges 10 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (7,4), (8,4), (9,0)]

noncomputable def middle79grade : Fin 10 → ℕ := ([0, 0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle79 : PortOrder.Middle (edge g420) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g420) middle79grade 13 4 6 {4}
    [(3,4,true,0), (5,4,true,0), (0,3,false,0), (1,0,true,0), (6,4,true,0), (2,1,false,0), (7,4,false,0), (9,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g420) (edge g37) middle79grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g420p3 : Rule (edge g420) :=
  labelled_rule g420 g185 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg185) (by exact @boundg1) (by decide) (by decide)

def g421 : Edges 7 := [(0,1), (0,3), (2,1), (6,0)]

theorem boundg421 : Universal (edge g421) 7 :=
  combine_pieces g421 g314 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg314) (by exact @boundg9) (by decide) (by decide)

def g420p4 : Rule (edge g420) :=
  labelled_rule g420 g9 g421 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6)]).get
    2 7 (by exact @boundg9) (by exact @boundg421) (by decide) (by decide)

def g422 : Edges 8 := [(1,0), (3,2), (3,4), (3,5), (6,3), (7,3)]

theorem boundg422 : Universal (edge g422) 9 :=
  combine_pieces g422 g379 g7 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg379) (by exact @boundg7) (by decide) (by decide)

def g420p0 : Rule (edge g420) :=
  labelled_rule g420 g37 g422 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg422) (by decide) (by decide)

def g423 : Edges 9 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,3), (7,3), (8,0)]

def g424 : Edges 6 := [(0,1), (0,2), (5,0)]

theorem boundg424 : Universal (edge g424) 6 :=
  combine_pieces g424 g56 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    5 2 (by exact @boundg56) (by exact @boundg9) (by decide) (by decide)

def g423p3 : Rule (edge g423) :=
  labelled_rule g423 g9 g424 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5)]).get
    2 6 (by exact @boundg9) (by exact @boundg424) (by decide) (by decide)

def g425 : Edges 7 := [(2,1), (2,3), (2,4), (5,2), (6,2)]

theorem boundg425 : Universal (edge g425) 9 :=
  combine_pieces g425 g379 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 1 (by exact @boundg379) (by exact @boundg37) (by decide) (by decide)

def g423p0 : Rule (edge g423) :=
  labelled_rule g423 g37 g425 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 9 (by exact @boundg37) (by exact @boundg425) (by decide) (by decide)

def g426 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,3), (7,0)]

noncomputable def middle80grade : Fin 8 → ℕ := ([0, 0, 0, 5, 0, 0, 0, 0]).get

theorem middle80 : PortOrder.Middle (edge g426) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g426) middle80grade 11 4 5 {3}
    [(2,3,true,0), (4,3,true,0), (0,2,false,0), (1,0,true,0), (5,3,true,0), (6,3,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g426) (edge g37) middle80grade {3} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g426p2 : Rule (edge g426) :=
  labelled_rule g426 g103 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg103) (by exact @boundg1) (by decide) (by decide)

def g426p3 : Rule (edge g426) :=
  labelled_rule g426 g37 g424 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg37) (by exact @boundg424) (by decide) (by decide)

def g427 : Edges 7 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,0)]

noncomputable def middle81grade : Fin 7 → ℕ := ([5, 0, 0, 0, 0, 0, 0]).get

theorem middle81 : PortOrder.Middle (edge g427) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g427) middle81grade 10 4 5 {0}
    [(2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (1,0,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g427) (edge g37) middle81grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g427p2 : Rule (edge g427) :=
  labelled_rule g427 g105 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg105) (by exact @boundg1) (by decide) (by decide)

def g427p3 : Rule (edge g427) :=
  labelled_rule g427 g1 g424 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg424) (by decide) (by decide)

theorem boundg427 : Universal (edge g427) 10 :=
  ScoreSeed.by_scores ([g427p2, g427p3] : List (Rule (edge g427))).get 10 4 5 (by decide) middle81

def g426p6 : Rule (edge g426) :=
  labelled_rule g426 g1 g427 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 10 (by exact @boundg1) (by exact @boundg427) (by decide) (by decide)

theorem boundg426 : Universal (edge g426) 11 :=
  ScoreSeed.by_scores ([g426p2, g426p3, g426p6] : List (Rule (edge g426))).get 11 4 5 (by decide) middle80

def g423p6 : Rule (edge g423) :=
  labelled_rule g423 g1 g426 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg426) (by decide) (by decide)

theorem boundg423 : Universal (edge g423) 12 :=
  by_window ([g423p3, g423p0, g423p6] : List (Rule (edge g423))).get 12 0 6 (by decide) (by decide)

def g420p2 : Rule (edge g420) :=
  labelled_rule g420 g1 g423 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg423) (by decide) (by decide)

theorem boundg420 : Universal (edge g420) 13 :=
  ScoreSeed.by_scores ([g420p3, g420p4, g420p0, g420p2] : List (Rule (edge g420))).get 13 4 6 (by decide) middle79

def g418p3 : Rule (edge g418) :=
  labelled_rule g418 g1 g420 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg420) (by decide) (by decide)

def g428 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (7,0)]

theorem boundg428 : Universal (edge g428) 8 :=
  combine_pieces g428 g315 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    7 2 (by exact @boundg315) (by exact @boundg9) (by decide) (by decide)

def g418p5 : Rule (edge g418) :=
  labelled_rule g418 g9 g428 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 8 (by exact @boundg9) (by exact @boundg428) (by decide) (by decide)

theorem boundg418 : Universal (edge g418) 15 :=
  ScoreSeed.by_scores ([g418p0, g418p4, g418p3, g418p5] : List (Rule (edge g418))).get 15 5 7 (by decide) middle78

def g405p4 : Rule (edge g405) :=
  labelled_rule g405 g418 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg418) (by exact @boundg1) (by decide) (by decide)

def g429 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (3,2), (8,0)]

theorem boundg429 : Universal (edge g429) 9 :=
  combine_pieces g429 g309 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    8 2 (by exact @boundg309) (by exact @boundg9) (by decide) (by decide)

def g405p6 : Rule (edge g405) :=
  labelled_rule g405 g9 g429 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8)]).get
    2 9 (by exact @boundg9) (by exact @boundg429) (by decide) (by decide)

theorem boundg405 : Universal (edge g405) 16 :=
  ScoreSeed.by_scores ([g405p0, g405p1, g405p3, g405p4, g405p6] : List (Rule (edge g405))).get 16 5 8 (by decide) (PortOrder.turn_middle (D:=edge g405) (E:=edge g406) (by decide) middle75 (by decide))

def g401p11 : Rule (edge g401) :=
  labelled_rule g401 g1 g405 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11)]).get
    0 16 (by exact @boundg1) (by exact @boundg405) (by decide) (by decide)

theorem boundg401 : Universal (edge g401) 18 :=
  ScoreSeed.by_scores ([g401p0, g401p5, g401p11] : List (Rule (edge g401))).get 18 5 9 (by decide) (PortOrder.turn_middle (D:=edge g401) (E:=edge g402) (by decide) middle74 (by decide))

def g397p3 : Rule (edge g397) :=
  labelled_rule g397 g1 g401 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg1) (by exact @boundg401) (by decide) (by decide)

def g430 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,6), (11,0), (12,0)]

def g431 : Edges 13 := [(0,11), (0,12), (1,0), (1,2), (2,3), (2,4), (5,0), (5,6), (6,9), (6,10), (7,6), (8,6)]

noncomputable def middle82grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle82 : PortOrder.Middle (edge g431) 19 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g431) middle82grade 19 8 12 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (0,5,true,0), (11,0,true,0), (1,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (12,0,true,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g431) (edge g37) middle82grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g432 : Edges 10 := [(1,0), (2,1), (3,1), (5,4), (5,6), (5,7), (8,5), (9,5)]

theorem boundg432 : Universal (edge g432) 11 :=
  combine_pieces g432 g379 g252 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 5 (by exact @boundg379) (by exact @boundg252) (by decide) (by decide)

def g430p0 : Rule (edge g430) :=
  labelled_rule g430 g9 g432 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 11 (by exact @boundg9) (by exact @boundg432) (by decide) (by decide)

def g430p1 : Rule (edge g430) :=
  labelled_rule g430 g400 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg400) (by exact @boundg1) (by decide) (by decide)

def g433 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (5,4), (5,6), (5,7), (8,5), (9,5), (10,0), (11,0)]

noncomputable def middle83grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle83 : PortOrder.Middle (edge g433) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g433) middle83grade 17 5 8 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (1,0,true,0), (8,5,false,0), (10,0,false,0), (2,1,false,0), (3,2,false,0), (11,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g433) (edge g37) middle83grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g433p0 : Rule (edge g433) :=
  labelled_rule g433 g9 g419 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg419) (by decide) (by decide)

def g434 : Edges 11 := [(0,1), (2,1), (3,2), (4,5), (4,6), (7,4), (8,4), (9,0), (10,0)]

theorem boundg434 : Universal (edge g434) 12 :=
  combine_pieces g434 g90 g357 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg90) (by exact @boundg357) (by decide) (by decide)

def g433p4 : Rule (edge g433) :=
  labelled_rule g433 g434 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg434) (by exact @boundg1) (by decide) (by decide)

def g435 : Edges 11 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (7,4), (8,4), (9,0), (10,0)]

noncomputable def middle84grade : Fin 11 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle84 : PortOrder.Middle (edge g435) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g435) middle84grade 15 5 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (7,4,false,0), (2,1,false,0), (9,0,false,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g435) (edge g37) middle84grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g436 : Edges 10 := [(0,1), (2,1), (3,4), (3,5), (6,3), (7,3), (8,0), (9,0)]

theorem boundg436 : Universal (edge g436) 10 :=
  combine_pieces g436 g90 g358 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg90) (by exact @boundg358) (by decide) (by decide)

def g435p3 : Rule (edge g435) :=
  labelled_rule g435 g436 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg436) (by exact @boundg1) (by decide) (by decide)

def g437 : Edges 8 := [(0,1), (0,3), (2,1), (6,0), (7,0)]

theorem boundg437 : Universal (edge g437) 8 :=
  combine_pieces g437 g352 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    7 2 (by exact @boundg352) (by exact @boundg9) (by decide) (by decide)

def g435p4 : Rule (edge g435) :=
  labelled_rule g435 g9 g437 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg9) (by exact @boundg437) (by decide) (by decide)

def g438 : Edges 10 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (7,4), (8,0), (9,0)]

noncomputable def middle85grade : Fin 10 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle85 : PortOrder.Middle (edge g438) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g438) middle85grade 13 4 6 {0}
    [(3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (1,0,true,0), (2,1,false,0), (8,0,false,0), (9,0,false,0), (7,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g438) (edge g37) middle85grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g439 : Edges 7 := [(1,0), (3,2), (3,4), (3,5), (6,3)]

theorem boundg439 : Universal (edge g439) 7 :=
  combine_pieces g439 g396 g7 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @boundg396) (by exact @boundg7) (by decide) (by decide)

def g438p0 : Rule (edge g438) :=
  labelled_rule g438 g9 g439 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg439) (by decide) (by decide)

def g440 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (6,3), (7,0), (8,0)]

theorem boundg440 : Universal (edge g440) 9 :=
  combine_pieces g440 g56 g358 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    5 5 (by exact @boundg56) (by exact @boundg358) (by decide) (by decide)

def g438p3 : Rule (edge g438) :=
  labelled_rule g438 g440 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg440) (by exact @boundg1) (by decide) (by decide)

def g441 : Edges 9 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,3), (7,0), (8,0)]

noncomputable def middle86grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle86 : PortOrder.Middle (edge g441) 12 3 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g441) middle86grade 12 3 6 {3}
    [(2,3,true,0), (0,2,false,0), (1,0,true,0), (4,3,true,0), (5,3,true,0), (7,0,false,0), (8,0,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g441) (edge g37) middle86grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g442 : Edges 7 := [(0,1), (0,2), (5,0), (6,0)]

theorem boundg442 : Universal (edge g442) 7 :=
  combine_pieces g442 g90 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4]).get
    7 2 (by exact @boundg90) (by exact @boundg9) (by decide) (by decide)

def g441p3 : Rule (edge g441) :=
  labelled_rule g441 g37 g442 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg37) (by exact @boundg442) (by decide) (by decide)

def g443 : Edges 8 := [(0,1), (2,3), (2,4), (5,2), (6,0), (7,0)]

theorem boundg443 : Universal (edge g443) 9 :=
  combine_pieces g443 g241 g56 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3]).get
    5 5 (by exact @boundg241) (by exact @boundg56) (by decide) (by decide)

def g441p2 : Rule (edge g441) :=
  labelled_rule g441 g443 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg443) (by exact @boundg1) (by decide) (by decide)

def g444 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,0), (7,0)]

noncomputable def middle87grade : Fin 8 → ℕ := ([0, 0, 0, 5, 0, 0, 0, 0]).get

theorem middle87 : PortOrder.Middle (edge g444) 11 3 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g444) middle87grade 11 3 5 {3}
    [(2,3,true,0), (0,2,false,0), (1,0,true,0), (4,3,true,0), (5,3,true,0), (6,0,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g444) (edge g37) middle87grade {3} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g444p3 : Rule (edge g444) :=
  labelled_rule g444 g1 g442 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg442) (by decide) (by decide)

def g445 : Edges 7 := [(0,1), (2,3), (2,4), (5,0), (6,0)]

theorem boundg445 : Universal (edge g445) 8 :=
  combine_pieces g445 g241 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3]).get
    5 4 (by exact @boundg241) (by exact @boundg5) (by decide) (by decide)

def g444p2 : Rule (edge g444) :=
  labelled_rule g444 g445 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg445) (by exact @boundg1) (by decide) (by decide)

def g446 : Edges 5 := [(2,1), (2,3), (2,4)]

theorem boundg446 : Universal (edge g446) 6 :=
  combine_pieces g446 g29 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg29) (by exact @boundg37) (by decide) (by decide)

def g444p0 : Rule (edge g444) :=
  labelled_rule g444 g9 g446 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg446) (by decide) (by decide)

theorem boundg444 : Universal (edge g444) 11 :=
  ScoreSeed.by_scores ([g444p3, g444p2, g444p0] : List (Rule (edge g444))).get 11 3 5 (by decide) middle87

def g441p6 : Rule (edge g441) :=
  labelled_rule g441 g1 g444 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg444) (by decide) (by decide)

theorem boundg441 : Universal (edge g441) 12 :=
  ScoreSeed.by_scores ([g441p3, g441p2, g441p6] : List (Rule (edge g441))).get 12 3 6 (by decide) middle86

def g438p2 : Rule (edge g438) :=
  labelled_rule g438 g1 g441 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg441) (by decide) (by decide)

def g438p4 : Rule (edge g438) :=
  labelled_rule g438 g37 g437 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg37) (by exact @boundg437) (by decide) (by decide)

theorem boundg438 : Universal (edge g438) 13 :=
  ScoreSeed.by_scores ([g438p0, g438p3, g438p2, g438p4] : List (Rule (edge g438))).get 13 4 6 (by decide) middle85

def g435p7 : Rule (edge g435) :=
  labelled_rule g435 g1 g438 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg1) (by exact @boundg438) (by decide) (by decide)

theorem boundg435 : Universal (edge g435) 15 :=
  ScoreSeed.by_scores ([g435p3, g435p4, g435p7] : List (Rule (edge g435))).get 15 5 7 (by decide) middle84

def g433p3 : Rule (edge g433) :=
  labelled_rule g433 g1 g435 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg1) (by exact @boundg435) (by decide) (by decide)

theorem boundg433 : Universal (edge g433) 17 :=
  ScoreSeed.by_scores ([g433p0, g433p4, g433p3] : List (Rule (edge g433))).get 17 5 8 (by decide) middle83

def g430p3 : Rule (edge g430) :=
  labelled_rule g430 g1 g433 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg433) (by decide) (by decide)

theorem boundg430 : Universal (edge g430) 19 :=
  ScoreSeed.by_scores ([g430p0, g430p1, g430p3] : List (Rule (edge g430))).get 19 6 10 (by decide) (PortOrder.turn_middle (D:=edge g430) (E:=edge g431) (by decide) middle82 (by decide))

def g397p5 : Rule (edge g397) :=
  labelled_rule g397 g430 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg430) (by exact @boundg1) (by decide) (by decide)

theorem boundg397 : Universal (edge g397) 21 :=
  ScoreSeed.by_scores ([g397p0, g397p1, g397p3, g397p5] : List (Rule (edge g397))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge g397) (E:=edge g398) (by decide) middle73 (by decide))

def g385p3 : Rule (edge g385) :=
  labelled_rule g385 g1 g397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg1) (by exact @boundg397) (by decide) (by decide)

def g447 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (10,7), (11,7), (12,0), (13,0)]

def g448 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (7,10), (7,11), (8,7), (9,7)]

noncomputable def middle88grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle88 : PortOrder.Middle (edge g448) 21 9 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g448) middle88grade 21 9 14 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (0,6,true,0), (12,0,true,0), (1,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,0,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g448) (edge g37) middle88grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 14 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g449 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (9,0), (10,0)]

theorem boundg449 : Universal (edge g449) 12 :=
  combine_pieces g449 g371 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    12 2 (by exact @boundg371) (by exact @boundg9) (by decide) (by decide)

def g447p7 : Rule (edge g447) :=
  labelled_rule g447 g9 g449 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10)]).get
    2 12 (by exact @boundg9) (by exact @boundg449) (by decide) (by decide)

def g447p1 : Rule (edge g447) :=
  labelled_rule g447 g387 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg387) (by exact @boundg1) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
