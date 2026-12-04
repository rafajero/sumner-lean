import Sumner_PilotChildren11

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g432 : Edges 8 := [(0,2), (2,6), (3,2), (3,4), (5,3), (7,0)]

theorem boundg432 : Universal (edge g432) 8 :=
  combine_pieces g432 g28 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg28) (by exact @boundg2) (by decide) (by decide)

def g430p1 : Rule (edge g430) :=
  labelled_rule g430 g432 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0)]).get
    8 1 (by exact @boundg432) (by exact @boundg2) (by decide) (by decide)

def g430p2 : Rule (edge g430) :=
  labelled_rule g430 g10 g404 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg404) (by decide) (by decide)

def g433 : Edges 9 := [(0,1), (0,3), (1,8), (2,1), (3,6), (4,3), (5,4), (7,0)]

noncomputable def middle112grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle112 : PortOrder.Middle (edge g433) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g433) middle112grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (3,0,true,0), (7,0,false,0), (4,3,false,0), (5,4,false,0), (6,3,true,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g433) (edge g2) middle112grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g434 : Edges 7 := [(0,6), (1,0), (2,5), (3,2), (4,3)]

theorem boundg434 : Universal (edge g434) 7 :=
  combine_pieces g434 g23 g32 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2]).get
    3 4 (by exact @boundg23) (by exact @boundg32) (by decide) (by decide)

def g433p0 : Rule (edge g433) :=
  labelled_rule g433 g2 g434 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg434) (by decide) (by decide)

def g435 : Edges 7 := [(0,2), (2,5), (3,2), (4,3), (6,0)]

theorem boundg435 : Universal (edge g435) 7 :=
  combine_pieces g435 g31 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg31) (by exact @boundg2) (by decide) (by decide)

def g433p1 : Rule (edge g433) :=
  labelled_rule g433 g435 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0)]).get
    7 1 (by exact @boundg435) (by exact @boundg2) (by decide) (by decide)

def g433p2 : Rule (edge g433) :=
  labelled_rule g433 g10 g407 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg407) (by decide) (by decide)

def g436 : Edges 8 := [(0,1), (0,3), (1,7), (2,1), (4,3), (5,4), (6,0)]

noncomputable def middle113grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle113 : PortOrder.Middle (edge g436) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g436) middle113grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (3,0,true,0), (4,3,false,0), (5,4,false,0), (6,0,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g436) (edge g2) middle113grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g437 : Edges 6 := [(0,5), (1,0), (3,2), (4,3)]

theorem boundg437 : Universal (edge g437) 6 :=
  combine_pieces g437 g23 g122 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    3 3 (by exact @boundg23) (by exact @boundg122) (by decide) (by decide)

def g436p0 : Rule (edge g436) :=
  labelled_rule g436 g2 g437 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg437) (by decide) (by decide)

def g438 : Edges 6 := [(0,2), (3,2), (4,3), (5,0)]

theorem boundg438 : Universal (edge g438) 6 :=
  combine_pieces g438 g35 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

def g436p1 : Rule (edge g436) :=
  labelled_rule g436 g438 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    6 1 (by exact @boundg438) (by exact @boundg2) (by decide) (by decide)

def g436p2 : Rule (edge g436) :=
  labelled_rule g436 g10 g414 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg10) (by exact @boundg414) (by decide) (by decide)

def g439 : Edges 7 := [(0,1), (1,6), (2,1), (4,3), (5,0)]

theorem boundg439 : Universal (edge g439) 7 :=
  combine_pieces g439 g338 g14 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4]).get
    5 2 (by exact @boundg338) (by exact @boundg14) (by decide) (by decide)

def g436p3 : Rule (edge g436) :=
  labelled_rule g436 g439 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg439) (by exact @boundg10) (by decide) (by decide)

theorem boundg436 : Universal (edge g436) 10 :=
  ScoreSeed.by_scores ([g436p0, g436p1, g436p2, g436p3] : List (Rule (edge g436))).get 10 4 5 (by decide) middle113

def g433p6 : Rule (edge g433) :=
  labelled_rule g433 g436 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7]).get
    10 0 (by exact @boundg436) (by exact @boundg10) (by decide) (by decide)

theorem boundg433 : Universal (edge g433) 12 :=
  ScoreSeed.by_scores ([g433p0, g433p1, g433p2, g433p6] : List (Rule (edge g433))).get 12 5 6 (by decide) middle112

def g430p5 : Rule (edge g430) :=
  labelled_rule g430 g433 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg433) (by exact @boundg10) (by decide) (by decide)

theorem boundg430 : Universal (edge g430) 14 :=
  ScoreSeed.by_scores ([g430p0, g430p1, g430p2, g430p5] : List (Rule (edge g430))).get 14 6 7 (by decide) middle111

def g427p5 : Rule (edge g427) :=
  labelled_rule g427 g430 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg430) (by exact @boundg10) (by decide) (by decide)

theorem boundg427 : Universal (edge g427) 16 :=
  ScoreSeed.by_scores ([g427p0, g427p3, g427p2, g427p5] : List (Rule (edge g427))).get 16 7 8 (by decide) middle110

def g395p5 : Rule (edge g395) :=
  labelled_rule g395 g427 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg427) (by exact @boundg10) (by decide) (by decide)

theorem boundg395 : Universal (edge g395) 17 :=
  ScoreSeed.by_scores ([g395p3, g395p4, g395p2, g395p5] : List (Rule (edge g395))).get 17 7 9 (by decide) middle99

def g393p3 : Rule (edge g393) :=
  labelled_rule g393 g10 g395 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg395) (by decide) (by decide)

def g440 : Edges 12 := [(0,1), (0,4), (1,11), (2,1), (3,2), (4,9), (5,4), (5,6), (5,7), (8,5), (10,0)]

noncomputable def middle114grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle114 : PortOrder.Middle (edge g440) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g440) middle114grade 18 8 9 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (9,4,true,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (3,2,false,0), (11,1,true,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g440) (edge g2) middle114grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g441 : Edges 10 := [(0,9), (1,0), (2,1), (3,8), (4,3), (4,5), (4,6), (7,4)]

theorem boundg441 : Universal (edge g441) 10 :=
  combine_pieces g441 g79 g32 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3]).get
    8 4 (by exact @boundg79) (by exact @boundg32) (by decide) (by decide)

def g440p0 : Rule (edge g440) :=
  labelled_rule g440 g2 g441 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg441) (by decide) (by decide)

def g442 : Edges 10 := [(0,3), (2,1), (3,8), (4,3), (4,5), (4,6), (7,4), (9,0)]

theorem boundg442 : Universal (edge g442) 10 :=
  combine_pieces g442 g25 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg25) (by exact @boundg14) (by decide) (by decide)

def g440p1 : Rule (edge g440) :=
  labelled_rule g440 g442 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg442) (by exact @boundg2) (by decide) (by decide)

def g440p3 : Rule (edge g440) :=
  labelled_rule g440 g10 g427 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg427) (by decide) (by decide)

def g443 : Edges 11 := [(0,1), (0,4), (1,10), (2,1), (3,2), (4,8), (5,4), (5,6), (7,5), (9,0)]

noncomputable def middle115grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle115 : PortOrder.Middle (edge g443) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g443) middle115grade 16 7 8 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (9,0,false,0), (3,2,false,0), (5,4,false,0), (6,5,true,0), (8,4,true,0), (7,5,false,0), (10,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g443) (edge g2) middle115grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g444 : Edges 9 := [(0,8), (1,0), (2,1), (3,7), (4,3), (4,5), (6,4)]

theorem boundg444 : Universal (edge g444) 9 :=
  combine_pieces g444 g32 g20 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3]).get
    4 5 (by exact @boundg32) (by exact @boundg20) (by decide) (by decide)

def g443p0 : Rule (edge g443) :=
  labelled_rule g443 g2 g444 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg444) (by decide) (by decide)

def g445 : Edges 9 := [(0,3), (2,1), (3,7), (4,3), (4,5), (6,4), (8,0)]

theorem boundg445 : Universal (edge g445) 9 :=
  combine_pieces g445 g28 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg28) (by exact @boundg14) (by decide) (by decide)

def g443p1 : Rule (edge g443) :=
  labelled_rule g443 g445 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0)]).get
    9 1 (by exact @boundg445) (by exact @boundg2) (by decide) (by decide)

def g443p3 : Rule (edge g443) :=
  labelled_rule g443 g10 g430 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg430) (by decide) (by decide)

def g446 : Edges 10 := [(0,1), (0,4), (1,9), (2,1), (3,2), (4,7), (5,4), (6,5), (8,0)]

noncomputable def middle116grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle116 : PortOrder.Middle (edge g446) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g446) middle116grade 14 6 7 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (8,0,false,0), (3,2,false,0), (5,4,false,0), (6,5,false,0), (7,4,true,0), (9,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g446) (edge g2) middle116grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g447 : Edges 8 := [(0,7), (1,0), (2,1), (3,6), (4,3), (5,4)]

theorem boundg447 : Universal (edge g447) 8 :=
  combine_pieces g447 g32 g32 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3]).get
    4 4 (by exact @boundg32) (by exact @boundg32) (by decide) (by decide)

def g446p0 : Rule (edge g446) :=
  labelled_rule g446 g2 g447 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg447) (by decide) (by decide)

def g448 : Edges 8 := [(0,3), (2,1), (3,6), (4,3), (5,4), (7,0)]

theorem boundg448 : Universal (edge g448) 8 :=
  combine_pieces g448 g31 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg31) (by exact @boundg14) (by decide) (by decide)

def g446p1 : Rule (edge g446) :=
  labelled_rule g446 g448 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0)]).get
    8 1 (by exact @boundg448) (by exact @boundg2) (by decide) (by decide)

def g446p3 : Rule (edge g446) :=
  labelled_rule g446 g10 g433 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg433) (by decide) (by decide)

def g449 : Edges 9 := [(0,1), (0,4), (1,8), (2,1), (3,2), (5,4), (6,5), (7,0)]

noncomputable def middle117grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle117 : PortOrder.Middle (edge g449) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g449) middle117grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (3,2,false,0), (5,4,false,0), (6,5,false,0), (7,0,false,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g449) (edge g2) middle117grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g450 : Edges 7 := [(0,6), (1,0), (2,1), (4,3), (5,4)]

theorem boundg450 : Universal (edge g450) 7 :=
  combine_pieces g450 g32 g122 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    4 3 (by exact @boundg32) (by exact @boundg122) (by decide) (by decide)

def g449p0 : Rule (edge g449) :=
  labelled_rule g449 g2 g450 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg450) (by decide) (by decide)

def g451 : Edges 7 := [(0,3), (2,1), (4,3), (5,4), (6,0)]

theorem boundg451 : Universal (edge g451) 7 :=
  combine_pieces g451 g35 g14 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg35) (by exact @boundg14) (by decide) (by decide)

def g449p1 : Rule (edge g449) :=
  labelled_rule g449 g451 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0)]).get
    7 1 (by exact @boundg451) (by exact @boundg2) (by decide) (by decide)

def g449p3 : Rule (edge g449) :=
  labelled_rule g449 g10 g436 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg436) (by decide) (by decide)

def g452 : Edges 8 := [(0,1), (1,7), (2,1), (3,2), (5,4), (6,0)]

theorem boundg452 : Universal (edge g452) 8 :=
  combine_pieces g452 g337 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    7 2 (by exact @boundg337) (by exact @boundg14) (by decide) (by decide)

def g449p4 : Rule (edge g449) :=
  labelled_rule g449 g452 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg452) (by exact @boundg10) (by decide) (by decide)

theorem boundg449 : Universal (edge g449) 12 :=
  ScoreSeed.by_scores ([g449p0, g449p1, g449p3, g449p4] : List (Rule (edge g449))).get 12 5 6 (by decide) middle117

def g446p7 : Rule (edge g446) :=
  labelled_rule g446 g449 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8]).get
    12 0 (by exact @boundg449) (by exact @boundg10) (by decide) (by decide)

theorem boundg446 : Universal (edge g446) 14 :=
  ScoreSeed.by_scores ([g446p0, g446p1, g446p3, g446p7] : List (Rule (edge g446))).get 14 6 7 (by decide) middle116

def g443p6 : Rule (edge g443) :=
  labelled_rule g443 g446 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg446) (by exact @boundg10) (by decide) (by decide)

theorem boundg443 : Universal (edge g443) 16 :=
  ScoreSeed.by_scores ([g443p0, g443p1, g443p3, g443p6] : List (Rule (edge g443))).get 16 7 8 (by decide) middle115

def g440p6 : Rule (edge g440) :=
  labelled_rule g440 g443 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg443) (by exact @boundg10) (by decide) (by decide)

theorem boundg440 : Universal (edge g440) 18 :=
  ScoreSeed.by_scores ([g440p0, g440p1, g440p3, g440p6] : List (Rule (edge g440))).get 18 8 9 (by decide) middle114

def g393p6 : Rule (edge g393) :=
  labelled_rule g393 g440 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg440) (by exact @boundg10) (by decide) (by decide)

theorem boundg393 : Universal (edge g393) 19 :=
  ScoreSeed.by_scores ([g393p0, g393p1, g393p3, g393p6] : List (Rule (edge g393))).get 19 7 10 (by decide) middle98

def g390p4 : Rule (edge g390) :=
  labelled_rule g390 g393 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg393) (by exact @boundg10) (by decide) (by decide)

def g453 : Edges 13 := [(0,1), (0,4), (1,3), (1,12), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle118grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle118 : PortOrder.Middle (edge g453) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g453) middle118grade 19 7 10 {1}
    [(0,1,false,0), (3,1,true,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (10,4,true,0), (11,0,false,0), (12,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g453) (edge g2) middle118grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g454 : Edges 11 := [(0,1), (0,4), (1,3), (1,10), (2,1), (4,8), (9,0)]

theorem boundg454 : Universal (edge g454) 11 :=
  combine_pieces g454 g379 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg379) (by exact @boundg7) (by decide) (by decide)

def g453p5 : Rule (edge g453) :=
  labelled_rule g453 g2 g454 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg454) (by decide) (by decide)

def g455 : Edges 11 := [(0,1), (1,3), (1,10), (2,1), (4,5), (4,6), (4,7), (8,4), (9,0)]

def g456 : Edges 6 := [(0,1), (1,3), (1,5), (2,1), (4,0)]

def g457 : Edges 3 := [(2,0)]

theorem boundg457 : Universal (edge g457) 3 :=
  combine_pieces g457 g14 g2 ([.inl 0, .inr 0, .inl 1]).get
    2 1 (by exact @boundg14) (by exact @boundg2) (by decide) (by decide)

def g456p1 : Rule (edge g456) :=
  labelled_rule g456 g457 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg457) (by exact @boundg8) (by decide) (by decide)

def g456p3 : Rule (edge g456) :=
  labelled_rule g456 g338 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg338) (by exact @boundg10) (by decide) (by decide)

theorem boundg456 : Universal (edge g456) 7 :=
  by_window ([g456p1, g456p3] : List (Rule (edge g456))).get 7 3 0 (by decide) (by decide)

theorem boundg455 : Universal (edge g455) 12 :=
  combine_pieces g455 g4 g456 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg4) (by exact @boundg456) (by decide) (by decide)

def g453p4 : Rule (edge g453) :=
  labelled_rule g453 g455 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg455) (by exact @boundg2) (by decide) (by decide)

def g458 : Edges 12 := [(0,1), (0,3), (1,2), (1,11), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle119grade : Fin 12 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle119 : PortOrder.Middle (edge g458) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g458) middle119grade 18 7 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (11,1,true,0), (9,3,true,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g458) (edge g2) middle119grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g459 : Edges 10 := [(0,1), (0,3), (1,2), (1,9), (3,7), (8,0)]

theorem boundg459 : Universal (edge g459) 10 :=
  combine_pieces g459 g346 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg346) (by exact @boundg7) (by decide) (by decide)

def g458p4 : Rule (edge g458) :=
  labelled_rule g458 g2 g459 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg459) (by decide) (by decide)

def g460 : Edges 10 := [(0,1), (1,2), (1,9), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg460 : Universal (edge g460) 11 :=
  combine_pieces g460 g4 g351 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 6 (by exact @boundg4) (by exact @boundg351) (by decide) (by decide)

def g458p3 : Rule (edge g458) :=
  labelled_rule g458 g460 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    11 1 (by exact @boundg460) (by exact @boundg2) (by decide) (by decide)

def g458p2 : Rule (edge g458) :=
  labelled_rule g458 g398 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg398) (by exact @boundg10) (by decide) (by decide)

def g461 : Edges 11 := [(0,1), (0,3), (1,2), (1,10), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

noncomputable def middle120grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle120 : PortOrder.Middle (edge g461) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g461) middle120grade 17 7 9 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (10,1,true,0), (9,0,false,0), (8,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g461) (edge g2) middle120grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g461p4 : Rule (edge g461) :=
  labelled_rule g461 g10 g459 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg459) (by decide) (by decide)

def g462 : Edges 9 := [(0,1), (1,2), (1,8), (3,4), (3,5), (3,6), (7,0)]

theorem boundg462 : Universal (edge g462) 10 :=
  combine_pieces g462 g49 g351 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 6 (by exact @boundg49) (by exact @boundg351) (by decide) (by decide)

def g461p3 : Rule (edge g461) :=
  labelled_rule g461 g462 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    10 1 (by exact @boundg462) (by exact @boundg2) (by decide) (by decide)

def g461p2 : Rule (edge g461) :=
  labelled_rule g461 g424 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg424) (by exact @boundg10) (by decide) (by decide)

theorem boundg461 : Universal (edge g461) 17 :=
  ScoreSeed.by_scores ([g461p4, g461p3, g461p2] : List (Rule (edge g461))).get 17 7 9 (by decide) middle120

def g458p8 : Rule (edge g458) :=
  labelled_rule g458 g10 g461 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg10) (by exact @boundg461) (by decide) (by decide)

theorem boundg458 : Universal (edge g458) 18 :=
  ScoreSeed.by_scores ([g458p4, g458p3, g458p2, g458p8] : List (Rule (edge g458))).get 18 7 9 (by decide) middle119

def g453p2 : Rule (edge g453) :=
  labelled_rule g453 g10 g458 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg10) (by exact @boundg458) (by decide) (by decide)

def g453p3 : Rule (edge g453) :=
  labelled_rule g453 g395 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg395) (by exact @boundg10) (by decide) (by decide)

theorem boundg453 : Universal (edge g453) 19 :=
  ScoreSeed.by_scores ([g453p5, g453p4, g453p2, g453p3] : List (Rule (edge g453))).get 19 7 10 (by decide) middle118

def g390p3 : Rule (edge g390) :=
  labelled_rule g390 g10 g453 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg10) (by exact @boundg453) (by decide) (by decide)

theorem boundg390 : Universal (edge g390) 21 :=
  ScoreSeed.by_scores ([g390p6, g390p1, g390p4, g390p3] : List (Rule (edge g390))).get 21 9 11 (by decide) middle97

def g386p3 : Rule (edge g386) :=
  labelled_rule g386 g390 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg390) (by exact @boundg10) (by decide) (by decide)

def g463 : Edges 14 := [(0,1), (0,5), (1,4), (1,13), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle121grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle121 : PortOrder.Middle (edge g463) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g463) middle121grade 21 9 11 {1}
    [(0,1,false,0), (4,1,true,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (12,0,false,0), (11,5,true,0), (13,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g463) (edge g2) middle121grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g464 : Edges 12 := [(0,3), (0,11), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg464 : Universal (edge g464) 12 :=
  combine_pieces g464 g93 g360 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg360) (by decide) (by decide)

def g463p0 : Rule (edge g463) :=
  labelled_rule g463 g2 g464 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg464) (by decide) (by decide)

def g465 : Edges 11 := [(0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg465 : Universal (edge g465) 12 :=
  combine_pieces g465 g43 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg43) (by exact @boundg9) (by decide) (by decide)

def g463p1 : Rule (edge g463) :=
  labelled_rule g463 g465 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 1)]).get
    12 2 (by exact @boundg465) (by exact @boundg8) (by decide) (by decide)

def g463p3 : Rule (edge g463) :=
  labelled_rule g463 g453 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg453) (by exact @boundg10) (by decide) (by decide)

def g466 : Edges 13 := [(0,1), (0,4), (1,3), (1,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg466 : Universal (edge g466) 18 :=
  combine_pieces g466 g458 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @boundg458) (by exact @boundg2) (by decide) (by decide)

def g463p2 : Rule (edge g463) :=
  labelled_rule g463 g10 g466 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg10) (by exact @boundg466) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
