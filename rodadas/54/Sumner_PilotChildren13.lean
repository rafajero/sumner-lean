import Sumner_PilotChildren12

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg463 : Universal (edge g463) 21 :=
  ScoreSeed.by_scores ([g463p0, g463p1, g463p3, g463p2] : List (Rule (edge g463))).get 21 9 11 (by decide) middle121

def g386p4 : Rule (edge g386) :=
  labelled_rule g386 g10 g463 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg10) (by exact @boundg463) (by decide) (by decide)

theorem boundg386 : Universal (edge g386) 23 :=
  ScoreSeed.by_scores ([g386p1, g386p0, g386p3, g386p4] : List (Rule (edge g386))).get 23 11 13 (by decide) (PortOrder.turn_middle (D:=edge g386) (E:=edge g387) (by decide) middle96 (by decide))

def g382p3 : Rule (edge g382) :=
  labelled_rule g382 g386 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg386) (by exact @boundg10) (by decide) (by decide)

def g467 : Edges 15 := [(0,1), (0,6), (1,5), (1,14), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle122grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle122 : PortOrder.Middle (edge g467) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g467) middle122grade 24 11 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (13,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,1,true,0), (14,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g467) (edge g2) middle122grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g468 : Edges 12 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg468 : Universal (edge g468) 13 :=
  combine_pieces g468 g43 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg43) (by exact @boundg42) (by decide) (by decide)

def g467p1 : Rule (edge g467) :=
  labelled_rule g467 g468 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 1)]).get
    13 2 (by exact @boundg468) (by exact @boundg8) (by decide) (by decide)

def g469 : Edges 13 := [(0,1), (0,6), (1,5), (1,12), (2,1), (2,3), (2,4), (6,10), (11,0)]

theorem boundg469 : Universal (edge g469) 14 :=
  combine_pieces g469 g375 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg375) (by exact @boundg7) (by decide) (by decide)

def g467p7 : Rule (edge g467) :=
  labelled_rule g467 g2 g469 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg469) (by decide) (by decide)

def g467p3 : Rule (edge g467) :=
  labelled_rule g467 g463 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg463) (by exact @boundg10) (by decide) (by decide)

def g470 : Edges 14 := [(0,1), (0,5), (1,4), (1,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg470 : Universal (edge g470) 18 :=
  combine_pieces g470 g458 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg458) (by exact @boundg8) (by decide) (by decide)

def g467p2 : Rule (edge g467) :=
  labelled_rule g467 g10 g470 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg10) (by exact @boundg470) (by decide) (by decide)

theorem boundg467 : Universal (edge g467) 24 :=
  ScoreSeed.by_scores ([g467p1, g467p7, g467p3, g467p2] : List (Rule (edge g467))).get 24 11 13 (by decide) middle122

def g382p5 : Rule (edge g382) :=
  labelled_rule g382 g10 g467 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg10) (by exact @boundg467) (by decide) (by decide)

theorem boundg382 : Universal (edge g382) 25 :=
  ScoreSeed.by_scores ([g382p1, g382p8, g382p3, g382p5] : List (Rule (edge g382))).get 25 11 14 (by decide) (PortOrder.turn_middle (D:=edge g382) (E:=edge g383) (by decide) middle95 (by decide))

def g331p3 : Rule (edge g331) :=
  labelled_rule g331 g382 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg382) (by exact @boundg10) (by decide) (by decide)

def g471 : Edges 14 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

theorem boundg471 : Universal (edge g471) 16 :=
  combine_pieces g471 g43 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg43) (by exact @boundg4) (by decide) (by decide)

def g331p1 : Rule (edge g331) :=
  labelled_rule g331 g471 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inl 1)]).get
    16 2 (by exact @boundg471) (by exact @boundg8) (by decide) (by decide)

def g472 : Edges 8 := [(0,6), (0,7), (1,0), (1,2), (1,3), (1,4), (5,1)]

noncomputable def middle123grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle123 : PortOrder.Middle (edge g472) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g472) middle123grade 11 4 5 {0}
    [(1,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,0,true,0), (7,0,true,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g472) (edge g2) middle123grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g473 : Edges 6 := [(0,4), (0,5)]

theorem boundg473 : Universal (edge g473) 6 :=
  combine_pieces g473 g42 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 3 (by exact @boundg42) (by exact @boundg7) (by decide) (by decide)

def g472p1 : Rule (edge g472) :=
  labelled_rule g472 g2 g473 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg473) (by decide) (by decide)

def g472p0 : Rule (edge g472) :=
  labelled_rule g472 g4 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1)]).get
    7 2 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

def g472p2 : Rule (edge g472) :=
  labelled_rule g472 g355 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg355) (by exact @boundg10) (by decide) (by decide)

def g474 : Edges 7 := [(0,5), (0,6), (1,0), (1,2), (1,3), (1,4)]

noncomputable def middle124grade : Fin 7 → ℕ := ([5, 0, 0, 0, 0, 0, 0]).get

theorem middle124 : PortOrder.Middle (edge g474) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g474) middle124grade 10 4 5 {0}
    [(1,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,true,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g474) (edge g2) middle124grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g474p1 : Rule (edge g474) :=
  labelled_rule g474 g10 g473 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg473) (by decide) (by decide)

def g474p0 : Rule (edge g474) :=
  labelled_rule g474 g49 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    6 2 (by exact @boundg49) (by exact @boundg8) (by decide) (by decide)

def g474p2 : Rule (edge g474) :=
  labelled_rule g474 g359 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg359) (by exact @boundg10) (by decide) (by decide)

theorem boundg474 : Universal (edge g474) 10 :=
  ScoreSeed.by_scores ([g474p1, g474p0, g474p2] : List (Rule (edge g474))).get 10 4 5 (by decide) middle124

def g472p5 : Rule (edge g472) :=
  labelled_rule g472 g10 g474 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg10) (by exact @boundg474) (by decide) (by decide)

theorem boundg472 : Universal (edge g472) 11 :=
  ScoreSeed.by_scores ([g472p1, g472p0, g472p2, g472p5] : List (Rule (edge g472))).get 11 4 5 (by decide) middle123

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g331) :=
  PortOrder.labelled g331 (PortOrder.four 1 8 5 1) (PortOrder.four 1 11 7 1) (PortOrder.four 14 11 15 15)
    (PortOrder.forests g2 g472 g4 g2) (PortOrder.four_bounds g2 g472 g4 g2 (by exact @boundg2) (by exact @boundg472) (by exact @boundg4) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g331.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g472 g4 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case1Out : Universal (edge g331) 32 :=
  PortOrder.by_crossing ([g331p8, g331p9, g331p3, g331p1] : List (Rule (edge g331))).get ([a5] : List (PortOrder.Rule (edge g331))).get 32 16 (by decide) (by decide) (by decide)

def g475 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0), (16,2)]

def g476 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,12), (13,0), (14,2)]

def g477 : Edges 12 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,9), (10,0), (11,2)]

noncomputable def middle125grade : Fin 12 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle125 : PortOrder.Middle (edge g477) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g477) middle125grade 16 6 8 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,true,0), (7,1,true,0), (10,0,false,0), (6,2,false,0), (11,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g477) (edge g2) middle125grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g478 : Edges 10 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,7), (8,0), (9,1)]

def g479 : Edges 6 := [(0,1), (0,2), (0,3), (4,0), (5,0)]

def g479p0 : Rule (edge g479) :=
  labelled_rule g479 g8 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg8) (by exact @boundg7) (by decide) (by decide)

theorem boundg479 : Universal (edge g479) 9 :=
  by_window ([g479p0] : List (Rule (edge g479))).get 9 2 3 (by decide) (by decide)

theorem boundg478 : Universal (edge g478) 10 :=
  combine_pieces g478 g479 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inl 5]).get
    9 4 (by exact @boundg479) (by exact @boundg11) (by decide) (by decide)

def g477p1 : Rule (edge g477) :=
  labelled_rule g477 g478 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 1 (by exact @boundg478) (by exact @boundg2) (by decide) (by decide)

def g480 : Edges 9 := [(0,1), (0,6), (1,5), (6,7), (8,0)]

theorem boundg480 : Universal (edge g480) 9 :=
  combine_pieces g480 g55 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg55) (by exact @boundg7) (by decide) (by decide)

def g477p2 : Rule (edge g477) :=
  labelled_rule g477 g8 g480 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 1]).get
    2 9 (by exact @boundg8) (by exact @boundg480) (by decide) (by decide)

def g481 : Edges 10 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,8), (9,1)]

def g482 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,1)]

def g482p1 : Rule (edge g482) :=
  labelled_rule g482 g8 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg94) (by decide) (by decide)

theorem boundg482 : Universal (edge g482) 13 :=
  by_window ([g482p1] : List (Rule (edge g482))).get 13 2 5 (by decide) (by decide)

theorem boundg481 : Universal (edge g481) 13 :=
  combine_pieces g481 g482 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    13 2 (by exact @boundg482) (by exact @boundg9) (by decide) (by decide)

def g477p0 : Rule (edge g477) :=
  labelled_rule g477 g2 g481 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 13 (by exact @boundg2) (by exact @boundg481) (by decide) (by decide)

def g483 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,0), (10,2)]

def g484 : Edges 11 := [(0,9), (1,0), (1,2), (2,5), (2,10), (3,2), (4,2), (6,1), (7,0), (8,7)]

noncomputable def middle126grade : Fin 11 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle126 : PortOrder.Middle (edge g484) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g484) middle126grade 14 6 8 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,false,0), (6,1,false,0), (9,0,true,0), (5,2,true,0), (10,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g484) (edge g2) middle126grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g485 : Edges 9 := [(0,5), (1,2), (1,3), (4,1), (5,6), (7,0), (8,1)]

def g486 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def g486p0 : Rule (edge g486) :=
  labelled_rule g486 g8 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1]).get
    2 2 (by exact @boundg8) (by exact @boundg8) (by decide) (by decide)

theorem boundg486 : Universal (edge g486) 7 :=
  by_window ([g486p0] : List (Rule (edge g486))).get 7 2 2 (by decide) (by decide)

theorem boundg485 : Universal (edge g485) 9 :=
  combine_pieces g485 g486 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inl 4]).get
    7 4 (by exact @boundg486) (by exact @boundg11) (by decide) (by decide)

def g483p1 : Rule (edge g483) :=
  labelled_rule g483 g485 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg485) (by exact @boundg2) (by decide) (by decide)

def g487 : Edges 8 := [(0,1), (0,5), (1,4), (5,6), (7,0)]

theorem boundg487 : Universal (edge g487) 8 :=
  combine_pieces g487 g55 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg55) (by exact @boundg8) (by decide) (by decide)

def g483p2 : Rule (edge g483) :=
  labelled_rule g483 g8 g487 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1]).get
    2 8 (by exact @boundg8) (by exact @boundg487) (by decide) (by decide)

def g488 : Edges 9 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,7), (8,1)]

def g489 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,1)]

def g489p1 : Rule (edge g489) :=
  labelled_rule g489 g8 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg80) (by decide) (by decide)

def g490 : Edges 6 := [(0,4), (1,0), (1,2), (1,3), (5,1)]

def g490p1 : Rule (edge g490) :=
  labelled_rule g490 g2 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg80) (by decide) (by decide)

def g490p5 : Rule (edge g490) :=
  labelled_rule g490 g10 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 7 (by exact @boundg10) (by exact @boundg81) (by decide) (by decide)

theorem boundg490 : Universal (edge g490) 8 :=
  by_window ([g490p1, g490p5] : List (Rule (edge g490))).get 8 0 4 (by decide) (by decide)

def g489p4 : Rule (edge g489) :=
  labelled_rule g489 g10 g490 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg10) (by exact @boundg490) (by decide) (by decide)

theorem boundg489 : Universal (edge g489) 10 :=
  by_window ([g489p1, g489p4] : List (Rule (edge g489))).get 10 0 4 (by decide) (by decide)

theorem boundg488 : Universal (edge g488) 10 :=
  combine_pieces g488 g489 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    10 2 (by exact @boundg489) (by exact @boundg9) (by decide) (by decide)

def g483p0 : Rule (edge g483) :=
  labelled_rule g483 g2 g488 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 10 (by exact @boundg2) (by exact @boundg488) (by decide) (by decide)

def g491 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (5,2), (6,7), (8,0), (9,2)]

noncomputable def middle127grade : Fin 10 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle127 : PortOrder.Middle (edge g491) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g491) middle127grade 13 4 6 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,true,0), (4,2,true,0), (5,2,false,0), (8,0,false,0), (9,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g491) (edge g2) middle127grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g491p1 : Rule (edge g491) :=
  labelled_rule g491 g485 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg485) (by exact @boundg10) (by decide) (by decide)

def g492 : Edges 7 := [(0,1), (0,4), (4,5), (6,0)]

theorem boundg492 : Universal (edge g492) 7 :=
  combine_pieces g492 g56 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg56) (by exact @boundg8) (by decide) (by decide)

def g491p2 : Rule (edge g491) :=
  labelled_rule g491 g8 g492 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 1]).get
    2 7 (by exact @boundg8) (by exact @boundg492) (by decide) (by decide)

def g493 : Edges 8 := [(1,0), (1,2), (1,3), (4,1), (5,6), (7,1)]

def g494 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

def g494p1 : Rule (edge g494) :=
  labelled_rule g494 g8 g7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg8) (by exact @boundg7) (by decide) (by decide)

theorem boundg494 : Universal (edge g494) 9 :=
  by_window ([g494p1] : List (Rule (edge g494))).get 9 2 3 (by decide) (by decide)

theorem boundg493 : Universal (edge g493) 9 :=
  combine_pieces g493 g494 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    9 2 (by exact @boundg494) (by exact @boundg9) (by decide) (by decide)

def g491p0 : Rule (edge g491) :=
  labelled_rule g491 g2 g493 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 9 (by exact @boundg2) (by exact @boundg493) (by decide) (by decide)

def g495 : Edges 9 := [(0,1), (0,6), (2,1), (2,3), (2,4), (5,2), (6,7), (8,2)]

def g496 : Edges 6 := [(0,1), (0,4), (4,5)]

def g497 : Edges 4 := [(0,1), (0,2), (2,3)]

def g497p1 : Rule (edge g497) :=
  labelled_rule g497 g181 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2]).get
    3 0 (by exact @boundg181) (by exact @boundg10) (by decide) (by decide)

def g497p2 : Rule (edge g497) :=
  labelled_rule g497 g9 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0)]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

theorem boundg497 : Universal (edge g497) 4 :=
  by_window ([g497p1, g497p2] : List (Rule (edge g497))).get 4 2 0 (by decide) (by decide)

theorem boundg496 : Universal (edge g496) 6 :=
  combine_pieces g496 g497 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg497) (by exact @boundg8) (by decide) (by decide)

def g495p2 : Rule (edge g495) :=
  labelled_rule g495 g8 g496 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inl 1]).get
    2 6 (by exact @boundg8) (by exact @boundg496) (by decide) (by decide)

def g495p0 : Rule (edge g495) :=
  labelled_rule g495 g10 g493 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg10) (by exact @boundg493) (by decide) (by decide)

theorem boundg495 : Universal (edge g495) 12 :=
  by_window ([g495p2, g495p0] : List (Rule (edge g495))).get 12 0 6 (by decide) (by decide)

def g491p8 : Rule (edge g491) :=
  labelled_rule g491 g10 g495 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg495) (by decide) (by decide)

theorem boundg491 : Universal (edge g491) 13 :=
  ScoreSeed.by_scores ([g491p1, g491p2, g491p0, g491p8] : List (Rule (edge g491))).get 13 4 6 (by decide) middle127

def g483p6 : Rule (edge g483) :=
  labelled_rule g483 g491 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg491) (by exact @boundg10) (by decide) (by decide)

def g498 : Edges 10 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,2)]

noncomputable def middle128grade : Fin 10 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle128 : PortOrder.Middle (edge g498) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g498) middle128grade 13 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (6,1,true,0), (5,2,false,0), (9,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g498) (edge g2) middle128grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g499 : Edges 8 := [(0,5), (1,2), (1,3), (4,1), (5,6), (7,1)]

theorem boundg499 : Universal (edge g499) 8 :=
  combine_pieces g499 g486 g181 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inl 4]).get
    7 3 (by exact @boundg486) (by exact @boundg181) (by decide) (by decide)

def g498p1 : Rule (edge g498) :=
  labelled_rule g498 g499 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg499) (by exact @boundg2) (by decide) (by decide)

def g500 : Edges 7 := [(0,1), (0,5), (1,4), (5,6)]

theorem boundg500 : Universal (edge g500) 7 :=
  combine_pieces g500 g57 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg57) (by exact @boundg8) (by decide) (by decide)

def g498p2 : Rule (edge g498) :=
  labelled_rule g498 g8 g500 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 1]).get
    2 7 (by exact @boundg8) (by exact @boundg500) (by decide) (by decide)

def g498p0 : Rule (edge g498) :=
  labelled_rule g498 g10 g488 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg10) (by exact @boundg488) (by decide) (by decide)

def g501 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7), (8,2)]

def g502 : Edges 8 := [(0,4), (1,0), (1,2), (3,1), (5,6), (7,1)]

def g503 : Edges 6 := [(0,4), (1,0), (1,2), (3,1), (5,1)]

def g504 : Edges 3 := [(0,2)]

theorem boundg504 : Universal (edge g504) 3 :=
  combine_pieces g504 g9 g2 ([.inl 0, .inr 0, .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g503p1 : Rule (edge g503) :=
  labelled_rule g503 g8 g504 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg8) (by exact @boundg504) (by decide) (by decide)

def g505 : Edges 5 := [(0,3), (1,0), (1,2), (4,1)]

theorem boundg505 : Universal (edge g505) 5 :=
  PortSmall.certified g505 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 3, 4, 1, 2]).get, ([1, 0, 3, 2, 4]).get, ([0, 2, 3, 4, 1]).get, ([1, 3, 4, 2, 0]).get, ([3, 1, 2, 4, 0]).get] (by decide) (by decide) (by decide)

def g503p3 : Rule (edge g503) :=
  labelled_rule g503 g10 g505 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg505) (by decide) (by decide)

theorem boundg503 : Universal (edge g503) 7 :=
  by_window ([g503p1, g503p3] : List (Rule (edge g503))).get 7 0 3 (by decide) (by decide)

theorem boundg502 : Universal (edge g502) 8 :=
  combine_pieces g502 g503 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    7 2 (by exact @boundg503) (by exact @boundg9) (by decide) (by decide)

def g501p0 : Rule (edge g501) :=
  labelled_rule g501 g10 g502 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg502) (by decide) (by decide)

def g506 : Edges 6 := [(0,1), (0,4), (1,3), (4,5)]

theorem boundg506 : Universal (edge g506) 6 :=
  combine_pieces g506 g57 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg57) (by exact @boundg2) (by decide) (by decide)

def g501p2 : Rule (edge g501) :=
  labelled_rule g501 g8 g506 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1]).get
    2 6 (by exact @boundg8) (by exact @boundg506) (by decide) (by decide)

theorem boundg501 : Universal (edge g501) 12 :=
  by_window ([g501p0, g501p2] : List (Rule (edge g501))).get 12 0 6 (by decide) (by decide)

def g498p3 : Rule (edge g498) :=
  labelled_rule g498 g501 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg501) (by exact @boundg10) (by decide) (by decide)

theorem boundg498 : Universal (edge g498) 13 :=
  ScoreSeed.by_scores ([g498p1, g498p2, g498p0, g498p3] : List (Rule (edge g498))).get 13 5 6 (by decide) middle128

def g483p9 : Rule (edge g483) :=
  labelled_rule g483 g10 g498 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg10) (by exact @boundg498) (by decide) (by decide)

theorem boundg483 : Universal (edge g483) 14 :=
  ScoreSeed.by_scores ([g483p1, g483p2, g483p0, g483p6, g483p9] : List (Rule (edge g483))).get 14 5 7 (by decide) (PortOrder.turn_middle (D:=edge g483) (E:=edge g484) (by decide) middle126 (by decide))

def g477p3 : Rule (edge g477) :=
  labelled_rule g477 g483 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg483) (by exact @boundg10) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
