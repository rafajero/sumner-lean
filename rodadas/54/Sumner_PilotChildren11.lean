import Sumner_PilotChildren10

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg394 : Universal (edge g394) 11 :=
  combine_pieces g394 g93 g32 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg32) (by decide) (by decide)

def g393p0 : Rule (edge g393) :=
  labelled_rule g393 g2 g394 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg394) (by decide) (by decide)

def g393p1 : Rule (edge g393) :=
  labelled_rule g393 g392 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0)]).get
    12 1 (by exact @boundg392) (by exact @boundg2) (by decide) (by decide)

def g395 : Edges 12 := [(0,1), (0,3), (1,11), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle99grade : Fin 12 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle99 : PortOrder.Middle (edge g395) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g395) middle99grade 17 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,0,false,0), (9,3,true,0), (11,1,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g395) (edge g2) middle99grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g396 : Edges 10 := [(0,1), (1,9), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg396 : Universal (edge g396) 10 :=
  combine_pieces g396 g4 g338 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg338) (by decide) (by decide)

def g395p3 : Rule (edge g395) :=
  labelled_rule g395 g396 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg396) (by exact @boundg2) (by decide) (by decide)

def g397 : Edges 10 := [(0,1), (0,3), (1,9), (2,1), (3,7), (8,0)]

theorem boundg397 : Universal (edge g397) 10 :=
  combine_pieces g397 g368 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg368) (by exact @boundg7) (by decide) (by decide)

def g395p4 : Rule (edge g395) :=
  labelled_rule g395 g2 g397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg397) (by decide) (by decide)

def g398 : Edges 11 := [(0,1), (0,2), (1,10), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

noncomputable def middle100grade : Fin 11 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle100 : PortOrder.Middle (edge g398) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g398) middle100grade 15 6 8 {2}
    [(0,2,false,0), (3,2,false,0), (1,0,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,1,true,0), (9,0,false,0), (8,2,true,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g398) (edge g2) middle100grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g399 : Edges 9 := [(0,1), (1,8), (2,3), (2,4), (2,5), (6,2), (7,0)]

theorem boundg399 : Universal (edge g399) 9 :=
  combine_pieces g399 g4 g341 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    7 4 (by exact @boundg4) (by exact @boundg341) (by decide) (by decide)

def g398p2 : Rule (edge g398) :=
  labelled_rule g398 g399 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg399) (by exact @boundg2) (by decide) (by decide)

def g400 : Edges 9 := [(0,1), (0,2), (1,8), (2,6), (7,0)]

theorem boundg400 : Universal (edge g400) 9 :=
  combine_pieces g400 g347 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg347) (by exact @boundg7) (by decide) (by decide)

def g398p3 : Rule (edge g398) :=
  labelled_rule g398 g2 g400 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg400) (by decide) (by decide)

def g401 : Edges 10 := [(0,1), (0,2), (1,9), (2,7), (3,2), (3,4), (3,5), (6,3), (8,0)]

noncomputable def middle101grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle101 : PortOrder.Middle (edge g401) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g401) middle101grade 14 6 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (7,2,true,0), (1,0,true,0), (9,1,true,0), (8,0,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g401) (edge g2) middle101grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g402 : Edges 8 := [(0,7), (1,6), (2,1), (2,3), (2,4), (5,2)]

theorem boundg402 : Universal (edge g402) 8 :=
  combine_pieces g402 g79 g9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1]).get
    8 2 (by exact @boundg79) (by exact @boundg9) (by decide) (by decide)

def g401p0 : Rule (edge g401) :=
  labelled_rule g401 g2 g402 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg402) (by decide) (by decide)

def g403 : Edges 8 := [(0,1), (1,7), (2,3), (2,4), (5,2), (6,0)]

theorem boundg403 : Universal (edge g403) 8 :=
  combine_pieces g403 g18 g341 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3]).get
    5 4 (by exact @boundg18) (by exact @boundg341) (by decide) (by decide)

def g401p2 : Rule (edge g401) :=
  labelled_rule g401 g403 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg403) (by exact @boundg2) (by decide) (by decide)

def g404 : Edges 9 := [(0,1), (0,2), (1,8), (2,6), (3,2), (3,4), (5,3), (7,0)]

noncomputable def middle102grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle102 : PortOrder.Middle (edge g404) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g404) middle102grade 12 5 6 {2}
    [(0,2,false,0), (3,2,false,0), (1,0,true,0), (7,0,false,0), (4,3,true,0), (8,1,true,0), (5,3,false,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g404) (edge g2) middle102grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g405 : Edges 7 := [(0,6), (1,5), (2,1), (2,3), (4,2)]

theorem boundg405 : Universal (edge g405) 7 :=
  combine_pieces g405 g9 g20 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg20) (by decide) (by decide)

def g404p0 : Rule (edge g404) :=
  labelled_rule g404 g2 g405 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg405) (by decide) (by decide)

def g406 : Edges 7 := [(0,1), (1,6), (2,3), (4,2), (5,0)]

theorem boundg406 : Universal (edge g406) 7 :=
  combine_pieces g406 g341 g30 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3]).get
    4 3 (by exact @boundg341) (by exact @boundg30) (by decide) (by decide)

def g404p2 : Rule (edge g404) :=
  labelled_rule g404 g406 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg406) (by exact @boundg2) (by decide) (by decide)

def g407 : Edges 8 := [(0,1), (0,2), (1,7), (2,5), (3,2), (4,3), (6,0)]

noncomputable def middle103grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle103 : PortOrder.Middle (edge g407) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g407) middle103grade 10 4 5 {2}
    [(0,2,false,0), (3,2,false,0), (1,0,true,0), (4,3,false,0), (7,1,true,0), (6,0,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g407) (edge g2) middle103grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g408 : Edges 6 := [(0,5), (1,4), (2,1), (3,2)]

theorem boundg408 : Universal (edge g408) 6 :=
  combine_pieces g408 g9 g32 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg32) (by decide) (by decide)

def g407p0 : Rule (edge g407) :=
  labelled_rule g407 g2 g408 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg408) (by decide) (by decide)

def g409 : Edges 6 := [(0,1), (1,5), (3,2), (4,0)]

theorem boundg409 : Universal (edge g409) 6 :=
  combine_pieces g409 g341 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg341) (by exact @boundg14) (by decide) (by decide)

def g407p2 : Rule (edge g407) :=
  labelled_rule g407 g409 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg409) (by exact @boundg2) (by decide) (by decide)

def g410 : Edges 7 := [(0,1), (0,2), (1,6), (2,4), (3,2), (5,0)]

noncomputable def middle104grade : Fin 7 → ℕ := ([0, 0, 4, 0, 0, 0, 0]).get

theorem middle104 : PortOrder.Middle (edge g410) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g410) middle104grade 8 3 4 {2}
    [(0,2,false,0), (3,2,false,0), (1,0,true,0), (6,1,true,0), (5,0,false,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g410) (edge g2) middle104grade {2} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g411 : Edges 5 := [(0,4), (1,3), (2,1)]

theorem boundg411 : Universal (edge g411) 5 :=
  combine_pieces g411 g9 g23 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg23) (by decide) (by decide)

def g410p0 : Rule (edge g410) :=
  labelled_rule g410 g2 g411 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg411) (by decide) (by decide)

def g410p1 : Rule (edge g410) :=
  labelled_rule g410 g34 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg34) (by exact @boundg2) (by decide) (by decide)

def g410p3 : Rule (edge g410) :=
  labelled_rule g410 g10 g347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg347) (by decide) (by decide)

def g412 : Edges 6 := [(0,1), (0,2), (1,5), (3,2), (4,0)]

noncomputable def middle105grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle105 : PortOrder.Middle (edge g412) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g412) middle105grade 7 3 3 {0}
    [(1,0,true,0), (2,0,true,0), (3,2,false,0), (5,1,true,0), (4,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g412) (edge g2) middle105grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g413 : Edges 4 := [(0,3), (2,1)]

theorem boundg413 : Universal (edge g413) 4 :=
  combine_pieces g413 g9 g14 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg9) (by exact @boundg14) (by decide) (by decide)

def g412p0 : Rule (edge g412) :=
  labelled_rule g412 g2 g413 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg413) (by decide) (by decide)

def g412p1 : Rule (edge g412) :=
  labelled_rule g412 g110 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg110) (by exact @boundg2) (by decide) (by decide)

def g412p2 : Rule (edge g412) :=
  labelled_rule g412 g340 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg340) (by exact @boundg10) (by decide) (by decide)

def g412p3 : Rule (edge g412) :=
  labelled_rule g412 g10 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg349) (by decide) (by decide)

theorem boundg412 : Universal (edge g412) 7 :=
  ScoreSeed.by_scores ([g412p0, g412p1, g412p2, g412p3] : List (Rule (edge g412))).get 7 3 3 (by decide) middle105

def g410p4 : Rule (edge g410) :=
  labelled_rule g410 g412 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    7 0 (by exact @boundg412) (by exact @boundg10) (by decide) (by decide)

theorem boundg410 : Universal (edge g410) 8 :=
  ScoreSeed.by_scores ([g410p0, g410p1, g410p3, g410p4] : List (Rule (edge g410))).get 8 3 4 (by decide) middle104

def g407p4 : Rule (edge g407) :=
  labelled_rule g407 g10 g410 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg410) (by decide) (by decide)

def g414 : Edges 7 := [(0,1), (0,2), (1,6), (3,2), (4,3), (5,0)]

noncomputable def middle106grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle106 : PortOrder.Middle (edge g414) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g414) middle106grade 9 4 4 {0}
    [(1,0,true,0), (2,0,true,0), (6,1,true,0), (3,2,false,0), (4,3,false,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g414) (edge g2) middle106grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g415 : Edges 5 := [(0,4), (2,1), (3,2)]

theorem boundg415 : Universal (edge g415) 5 :=
  combine_pieces g415 g9 g122 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg122) (by decide) (by decide)

def g414p0 : Rule (edge g414) :=
  labelled_rule g414 g2 g415 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg415) (by decide) (by decide)

def g414p1 : Rule (edge g414) :=
  labelled_rule g414 g35 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

def g414p2 : Rule (edge g414) :=
  labelled_rule g414 g409 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg409) (by exact @boundg10) (by decide) (by decide)

def g414p4 : Rule (edge g414) :=
  labelled_rule g414 g10 g412 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg412) (by decide) (by decide)

theorem boundg414 : Universal (edge g414) 9 :=
  ScoreSeed.by_scores ([g414p0, g414p1, g414p2, g414p4] : List (Rule (edge g414))).get 9 4 4 (by decide) middle106

def g407p5 : Rule (edge g407) :=
  labelled_rule g407 g414 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    9 0 (by exact @boundg414) (by exact @boundg10) (by decide) (by decide)

theorem boundg407 : Universal (edge g407) 10 :=
  ScoreSeed.by_scores ([g407p0, g407p2, g407p4, g407p5] : List (Rule (edge g407))).get 10 4 5 (by decide) middle103

def g404p4 : Rule (edge g404) :=
  labelled_rule g404 g407 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg407) (by exact @boundg10) (by decide) (by decide)

def g416 : Edges 8 := [(0,1), (0,2), (1,7), (2,5), (3,2), (3,4), (6,0)]

noncomputable def middle107grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle107 : PortOrder.Middle (edge g416) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g416) middle107grade 10 4 5 {2}
    [(0,2,false,0), (3,2,false,0), (1,0,true,0), (4,3,true,0), (7,1,true,0), (6,0,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g416) (edge g2) middle107grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g417 : Edges 6 := [(0,5), (1,4), (2,1), (2,3)]

theorem boundg417 : Universal (edge g417) 6 :=
  combine_pieces g417 g9 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg22) (by decide) (by decide)

def g416p0 : Rule (edge g416) :=
  labelled_rule g416 g2 g417 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg417) (by decide) (by decide)

def g418 : Edges 6 := [(0,1), (1,5), (2,3), (4,0)]

theorem boundg418 : Universal (edge g418) 6 :=
  combine_pieces g418 g341 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg341) (by exact @boundg9) (by decide) (by decide)

def g416p2 : Rule (edge g416) :=
  labelled_rule g416 g418 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg418) (by exact @boundg2) (by decide) (by decide)

def g419 : Edges 7 := [(0,1), (0,2), (1,6), (2,4), (5,0)]

theorem boundg419 : Universal (edge g419) 7 :=
  combine_pieces g419 g347 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg347) (by exact @boundg2) (by decide) (by decide)

def g416p3 : Rule (edge g416) :=
  labelled_rule g416 g10 g419 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg419) (by decide) (by decide)

def g416p4 : Rule (edge g416) :=
  labelled_rule g416 g410 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg410) (by exact @boundg10) (by decide) (by decide)

theorem boundg416 : Universal (edge g416) 10 :=
  ScoreSeed.by_scores ([g416p0, g416p2, g416p3, g416p4] : List (Rule (edge g416))).get 10 4 5 (by decide) middle107

def g404p5 : Rule (edge g404) :=
  labelled_rule g404 g10 g416 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg416) (by decide) (by decide)

theorem boundg404 : Universal (edge g404) 12 :=
  ScoreSeed.by_scores ([g404p0, g404p2, g404p4, g404p5] : List (Rule (edge g404))).get 12 5 6 (by decide) middle102

def g401p4 : Rule (edge g401) :=
  labelled_rule g401 g404 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg404) (by exact @boundg10) (by decide) (by decide)

def g420 : Edges 9 := [(0,1), (0,2), (1,8), (2,6), (3,2), (3,4), (3,5), (7,0)]

noncomputable def middle108grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle108 : PortOrder.Middle (edge g420) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g420) middle108grade 12 5 6 {2}
    [(0,2,false,0), (3,2,false,0), (1,0,true,0), (4,3,true,0), (5,3,true,0), (8,1,true,0), (7,0,false,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g420) (edge g2) middle108grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g421 : Edges 7 := [(0,6), (1,5), (2,1), (2,3), (2,4)]

theorem boundg421 : Universal (edge g421) 7 :=
  combine_pieces g421 g81 g9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1]).get
    7 2 (by exact @boundg81) (by exact @boundg9) (by decide) (by decide)

def g420p0 : Rule (edge g420) :=
  labelled_rule g420 g2 g421 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg421) (by decide) (by decide)

def g422 : Edges 7 := [(0,1), (1,6), (2,3), (2,4), (5,0)]

theorem boundg422 : Universal (edge g422) 7 :=
  combine_pieces g422 g42 g341 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2, .inr 3]).get
    4 4 (by exact @boundg42) (by exact @boundg341) (by decide) (by decide)

def g420p2 : Rule (edge g420) :=
  labelled_rule g420 g422 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg422) (by exact @boundg2) (by decide) (by decide)

def g423 : Edges 8 := [(0,1), (0,2), (1,7), (2,5), (6,0)]

theorem boundg423 : Universal (edge g423) 8 :=
  combine_pieces g423 g347 g8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg347) (by exact @boundg8) (by decide) (by decide)

def g420p3 : Rule (edge g420) :=
  labelled_rule g420 g10 g423 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg423) (by decide) (by decide)

def g420p4 : Rule (edge g420) :=
  labelled_rule g420 g416 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg416) (by exact @boundg10) (by decide) (by decide)

theorem boundg420 : Universal (edge g420) 12 :=
  ScoreSeed.by_scores ([g420p0, g420p2, g420p3, g420p4] : List (Rule (edge g420))).get 12 5 6 (by decide) middle108

def g401p6 : Rule (edge g401) :=
  labelled_rule g401 g10 g420 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg420) (by decide) (by decide)

theorem boundg401 : Universal (edge g401) 14 :=
  ScoreSeed.by_scores ([g401p0, g401p2, g401p4, g401p6] : List (Rule (edge g401))).get 14 6 7 (by decide) middle101

def g398p4 : Rule (edge g398) :=
  labelled_rule g398 g401 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg401) (by exact @boundg10) (by decide) (by decide)

def g424 : Edges 10 := [(0,1), (0,2), (1,9), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0)]

def g425 : Edges 10 := [(0,8), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2), (9,1)]

noncomputable def middle109grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle109 : PortOrder.Middle (edge g425) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g425) middle109grade 14 5 7 {0}
    [(1,0,false,0), (2,0,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,1,false,0), (7,2,false,0), (8,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g425) (edge g2) middle109grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g426 : Edges 8 := [(0,1), (1,7), (2,3), (2,4), (2,5), (6,0)]

theorem boundg426 : Universal (edge g426) 8 :=
  combine_pieces g426 g49 g341 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3]).get
    6 4 (by exact @boundg49) (by exact @boundg341) (by decide) (by decide)

def g424p2 : Rule (edge g424) :=
  labelled_rule g424 g426 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg426) (by exact @boundg2) (by decide) (by decide)

def g424p3 : Rule (edge g424) :=
  labelled_rule g424 g10 g400 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg400) (by decide) (by decide)

def g424p4 : Rule (edge g424) :=
  labelled_rule g424 g420 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg420) (by exact @boundg10) (by decide) (by decide)

theorem boundg424 : Universal (edge g424) 14 :=
  ScoreSeed.by_scores ([g424p2, g424p3, g424p4] : List (Rule (edge g424))).get 14 6 8 (by decide) (PortOrder.turn_middle (D:=edge g424) (E:=edge g425) (by decide) middle109 (by decide))

def g398p7 : Rule (edge g398) :=
  labelled_rule g398 g10 g424 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg424) (by decide) (by decide)

theorem boundg398 : Universal (edge g398) 15 :=
  ScoreSeed.by_scores ([g398p2, g398p3, g398p4, g398p7] : List (Rule (edge g398))).get 15 6 8 (by decide) middle100

def g395p2 : Rule (edge g395) :=
  labelled_rule g395 g10 g398 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg10) (by exact @boundg398) (by decide) (by decide)

def g427 : Edges 11 := [(0,1), (0,3), (1,10), (2,1), (3,8), (4,3), (4,5), (4,6), (7,4), (9,0)]

noncomputable def middle110grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle110 : PortOrder.Middle (edge g427) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g427) middle110grade 16 7 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (8,3,true,0), (1,0,true,0), (10,1,true,0), (2,1,false,0), (9,0,false,0), (7,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g427) (edge g2) middle110grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g428 : Edges 9 := [(0,8), (1,0), (2,7), (3,2), (3,4), (3,5), (6,3)]

theorem boundg428 : Universal (edge g428) 9 :=
  combine_pieces g428 g79 g23 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    8 3 (by exact @boundg79) (by exact @boundg23) (by decide) (by decide)

def g427p0 : Rule (edge g427) :=
  labelled_rule g427 g2 g428 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg428) (by decide) (by decide)

def g429 : Edges 9 := [(0,1), (1,8), (2,1), (3,4), (3,5), (6,3), (7,0)]

theorem boundg429 : Universal (edge g429) 9 :=
  combine_pieces g429 g18 g338 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    5 5 (by exact @boundg18) (by exact @boundg338) (by decide) (by decide)

def g427p3 : Rule (edge g427) :=
  labelled_rule g427 g429 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg429) (by exact @boundg2) (by decide) (by decide)

def g427p2 : Rule (edge g427) :=
  labelled_rule g427 g10 g401 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg401) (by decide) (by decide)

def g430 : Edges 10 := [(0,1), (0,3), (1,9), (2,1), (3,7), (4,3), (4,5), (6,4), (8,0)]

noncomputable def middle111grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle111 : PortOrder.Middle (edge g430) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g430) middle111grade 14 6 7 {1}
    [(0,1,false,0), (2,1,false,0), (3,0,true,0), (8,0,false,0), (4,3,false,0), (5,4,true,0), (7,3,true,0), (6,4,false,0), (9,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g430) (edge g2) middle111grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g431 : Edges 8 := [(0,7), (1,0), (2,6), (3,2), (3,4), (5,3)]

theorem boundg431 : Universal (edge g431) 8 :=
  combine_pieces g431 g23 g20 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2]).get
    3 5 (by exact @boundg23) (by exact @boundg20) (by decide) (by decide)

def g430p0 : Rule (edge g430) :=
  labelled_rule g430 g2 g431 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg431) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
