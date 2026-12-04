import Sumner_PortPilot

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0), (16,0)]

def g1 : Edges 15 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,0)]

def g2 : Edges 1 := []

def g3 : Edges 10 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0), (9,0)]

def g4 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

theorem boundg2 : Universal (edge g2) 1 :=
  linear g2 ([0]).get (by decide) (by decide)

noncomputable def middle0grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g3) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g3) middle0grade 14 5 7 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,0,false,0), (9,0,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g3) (edge g2) middle0grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g5 : Edges 8 := [(0,1), (1,5), (6,0), (7,0)]

def g6 : Edges 5 := [(0,1), (1,2), (3,0), (4,0)]

def g7 : Edges 3 := []

def g8 : Edges 2 := []

def g9 : Edges 2 := [(0,1)]

theorem boundg8 : Universal (edge g8) 2 :=
  linear g8 ([0, 1]).get (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 2 :=
  linear g9 ([0, 1]).get (by decide) (by decide)

def g6p0 : Rule (edge g6) :=
  labelled_rule g6 g8 g9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1]).get
    2 2 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g10 : Edges 0 := []

def g11 : Edges 4 := [(0,1), (1,2), (3,0)]

theorem boundg10 : Universal (edge g10) 0 :=
  linear g10 ([]).get (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 4 :=
  linear g11 ([1, 2, 3, 0]).get (by decide) (by decide)

def g6p3 : Rule (edge g6) :=
  labelled_rule g6 g10 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3)]).get
    0 4 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  by_window ([g6p0, g6p3] : List (Rule (edge g6))).get 6 0 2 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 3 :=
  linear g7 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g3p2 : Rule (edge g3) :=
  labelled_rule g3 g2 g5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg5) (by decide) (by decide)

def g12 : Edges 8 := [(1,2), (1,3), (1,4), (5,1), (6,0), (7,0)]

def g13 : Edges 3 := [(1,0), (2,0)]

def g4p0 : Rule (edge g4) :=
  labelled_rule g4 g2 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 3 (by exact @boundg2) (by exact @boundg7) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 7 :=
  by_window ([g4p0] : List (Rule (edge g4))).get 7 1 3 (by decide) (by decide)

def g14 : Edges 2 := [(1,0)]

theorem boundg14 : Universal (edge g14) 2 :=
  linear g14 ([1, 0]).get (by decide) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g10 g14 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1)]).get
    0 2 (by exact @boundg10) (by exact @boundg14) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 4 :=
  by_window ([g13p1] : List (Rule (edge g13))).get 4 0 2 (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 9 :=
  combine_pieces g12 g4 g13 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2]).get
    7 4 (by exact @boundg4) (by exact @boundg13) (by decide) (by decide)

def g3p1 : Rule (edge g3) :=
  labelled_rule g3 g12 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    9 1 (by exact @boundg12) (by exact @boundg2) (by decide) (by decide)

def g15 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0), (8,0)]

noncomputable def middle1grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g15) 12 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g15) middle1grade 12 4 6 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (7,0,false,0), (8,0,false,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g15) (edge g2) middle1grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g16 : Edges 7 := [(0,1), (1,4), (5,0), (6,0)]

theorem boundg16 : Universal (edge g16) 7 :=
  combine_pieces g16 g6 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    6 2 (by exact @boundg6) (by exact @boundg8) (by decide) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g2 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 7 := [(1,2), (1,3), (4,1), (5,0), (6,0)]

def g18 : Edges 4 := [(0,1), (0,2), (3,0)]

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g2 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg2) (by exact @boundg8) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 5 :=
  by_window ([g18p0] : List (Rule (edge g18))).get 5 1 2 (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 8 :=
  combine_pieces g17 g13 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2]).get
    4 5 (by exact @boundg13) (by exact @boundg18) (by decide) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g17 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg17) (by exact @boundg2) (by decide) (by decide)

def g19 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (4,2), (6,0), (7,0)]

def g20 : Edges 5 := [(0,4), (1,0), (1,2), (3,1)]

theorem boundg20 : Universal (edge g20) 5 :=
  PortSmall.certified g20 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 3, 4, 2, 1]).get, ([1, 0, 3, 4, 2]).get, ([0, 2, 3, 1, 4]).get, ([1, 3, 4, 0, 2]).get, ([3, 1, 2, 0, 4]).get] (by decide) (by decide) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g8 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg20) (by decide) (by decide)

def g21 : Edges 7 := [(0,1), (1,4), (2,1), (2,3), (5,0), (6,0)]

def g22 : Edges 4 := [(0,3), (1,0), (1,2)]

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g9 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0)]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g23 : Edges 3 := [(0,2), (1,0)]

theorem boundg23 : Universal (edge g23) 3 :=
  linear g23 ([1, 0, 2]).get (by decide) (by decide)

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g23 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2]).get
    3 0 (by exact @boundg23) (by exact @boundg10) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 4 :=
  by_window ([g22p0, g22p2] : List (Rule (edge g22))).get 4 2 0 (by decide) (by decide)

def g21p0 : Rule (edge g21) :=
  labelled_rule g21 g8 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg22) (by decide) (by decide)

def g24 : Edges 6 := [(0,1), (1,3), (4,0), (5,0)]

theorem boundg24 : Universal (edge g24) 6 :=
  combine_pieces g24 g6 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    6 1 (by exact @boundg6) (by exact @boundg2) (by decide) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g10 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg24) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 8 :=
  by_window ([g21p0, g21p2] : List (Rule (edge g21))).get 8 0 4 (by decide) (by decide)

def g19p4 : Rule (edge g19) :=
  labelled_rule g19 g10 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg21) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 10 :=
  by_window ([g19p0, g19p4] : List (Rule (edge g19))).get 10 0 5 (by decide) (by decide)

def g15p3 : Rule (edge g15) :=
  labelled_rule g15 g19 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg19) (by exact @boundg10) (by decide) (by decide)

def g25 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0)]

noncomputable def middle2grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g25) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g25) middle2grade 10 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g25) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g26 : Edges 6 := [(1,2), (1,3), (4,1), (5,0)]

theorem boundg26 : Universal (edge g26) 6 :=
  combine_pieces g26 g18 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    5 2 (by exact @boundg18) (by exact @boundg14) (by decide) (by decide)

def g25p1 : Rule (edge g25) :=
  labelled_rule g25 g26 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg26) (by exact @boundg2) (by decide) (by decide)

def g27 : Edges 6 := [(0,1), (1,4), (5,0)]

theorem boundg27 : Universal (edge g27) 6 :=
  combine_pieces g27 g11 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg11) (by exact @boundg8) (by decide) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g2 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg27) (by decide) (by decide)

def g28 : Edges 7 := [(0,1), (1,5), (2,1), (2,3), (4,2), (6,0)]

noncomputable def middle3grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g28) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g28) middle3grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (6,0,false,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g28) (edge g2) middle3grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g2 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg2) (by exact @boundg20) (by decide) (by decide)

def g29 : Edges 5 := [(1,2), (3,1), (4,0)]

def g30 : Edges 3 := [(0,1), (2,0)]

theorem boundg30 : Universal (edge g30) 3 :=
  linear g30 ([1, 2, 0]).get (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 5 :=
  combine_pieces g29 g14 g30 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg30) (by decide) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g29 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g31 : Edges 6 := [(0,1), (1,4), (2,1), (3,2), (5,0)]

noncomputable def middle4grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g31) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) middle4grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,false,0), (3,2,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g2) middle4grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g32 : Edges 4 := [(0,3), (1,0), (2,1)]

theorem boundg32 : Universal (edge g32) 4 :=
  linear g32 ([2, 1, 0, 3]).get (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g2 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg32) (by decide) (by decide)

def g33 : Edges 4 := [(2,1), (3,0)]

theorem boundg33 : Universal (edge g33) 4 :=
  combine_pieces g33 g14 g14 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg14) (by exact @boundg14) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g33 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg33) (by exact @boundg2) (by decide) (by decide)

def g34 : Edges 5 := [(0,1), (1,3), (2,1), (4,0)]

theorem boundg34 : Universal (edge g34) 5 :=
  PortSmall.certified g34 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([1, 3, 2, 4, 0]).get, ([0, 1, 3, 2, 4]).get, ([1, 2, 0, 4, 3]).get, ([0, 1, 3, 4, 2]).get, ([0, 4, 3, 1, 2]).get] (by decide) (by decide) (by decide)

def g31p3 : Rule (edge g31) :=
  labelled_rule g31 g10 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg34) (by decide) (by decide)

def g35 : Edges 5 := [(0,1), (2,1), (3,2), (4,0)]

theorem boundg35 : Universal (edge g35) 5 :=
  PortSmall.certified g35 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([1, 4, 3, 2, 0]).get, ([0, 1, 4, 2, 3]).get, ([2, 4, 3, 0, 1]).get] (by decide) (by decide) (by decide)

def g31p4 : Rule (edge g31) :=
  labelled_rule g31 g35 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg35) (by exact @boundg10) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 7 :=
  ScoreSeed.by_scores ([g31p0, g31p1, g31p3, g31p4] : List (Rule (edge g31))).get 7 3 3 (by decide) middle4

def g28p3 : Rule (edge g28) :=
  labelled_rule g28 g31 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg31) (by exact @boundg10) (by decide) (by decide)

def g36 : Edges 6 := [(0,1), (1,4), (2,1), (2,3), (5,0)]

noncomputable def middle5grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g36) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g36) middle5grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (5,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g36) (edge g2) middle5grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g2 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg22) (by decide) (by decide)

def g37 : Edges 4 := [(1,2), (3,0)]

theorem boundg37 : Universal (edge g37) 4 :=
  combine_pieces g37 g14 g9 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg14) (by exact @boundg9) (by decide) (by decide)

def g36p1 : Rule (edge g36) :=
  labelled_rule g36 g37 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

def g38 : Edges 5 := [(0,1), (1,3), (4,0)]

theorem boundg38 : Universal (edge g38) 5 :=
  combine_pieces g38 g11 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3]).get
    4 1 (by exact @boundg11) (by exact @boundg2) (by decide) (by decide)

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g10 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg38) (by decide) (by decide)

def g36p3 : Rule (edge g36) :=
  labelled_rule g36 g34 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg34) (by exact @boundg10) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 7 :=
  ScoreSeed.by_scores ([g36p0, g36p1, g36p2, g36p3] : List (Rule (edge g36))).get 7 3 3 (by decide) middle5

def g28p4 : Rule (edge g28) :=
  labelled_rule g28 g10 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg36) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 8 :=
  ScoreSeed.by_scores ([g28p0, g28p1, g28p3, g28p4] : List (Rule (edge g28))).get 8 3 4 (by decide) middle3

def g25p3 : Rule (edge g25) :=
  labelled_rule g25 g28 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg28) (by exact @boundg10) (by decide) (by decide)

def g39 : Edges 7 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0)]

def g40 : Edges 7 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,1)]

noncomputable def middle6grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g40) 9 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g40) middle6grade 9 3 4 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (6,0,true,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g40) (edge g2) middle6grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g41 : Edges 5 := [(1,2), (1,3), (4,0)]

def g42 : Edges 3 := [(0,1), (0,2)]

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g10 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg10) (by exact @boundg8) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 4 :=
  by_window ([g42p0] : List (Rule (edge g42))).get 4 0 2 (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 5 :=
  combine_pieces g41 g42 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1]).get
    4 2 (by exact @boundg42) (by exact @boundg14) (by decide) (by decide)

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g41 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg41) (by exact @boundg2) (by decide) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g10 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg27) (by decide) (by decide)

def g39p3 : Rule (edge g39) :=
  labelled_rule g39 g36 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg36) (by exact @boundg10) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 9 :=
  ScoreSeed.by_scores ([g39p1, g39p2, g39p3] : List (Rule (edge g39))).get 9 4 5 (by decide) (PortOrder.turn_middle (D:=edge g39) (E:=edge g40) (by decide) middle6 (by decide))

def g25p5 : Rule (edge g25) :=
  labelled_rule g25 g10 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg10) (by exact @boundg39) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 10 :=
  ScoreSeed.by_scores ([g25p1, g25p2, g25p3, g25p5] : List (Rule (edge g25))).get 10 4 5 (by decide) middle2

def g15p7 : Rule (edge g15) :=
  labelled_rule g15 g10 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg25) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  ScoreSeed.by_scores ([g15p2, g15p1, g15p3, g15p7] : List (Rule (edge g15))).get 12 4 6 (by decide) middle1

def g3p3 : Rule (edge g3) :=
  labelled_rule g3 g15 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg15) (by exact @boundg10) (by decide) (by decide)

def g43 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0)]

noncomputable def middle7grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g43) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g43) middle7grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g43) (edge g2) middle7grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g44 : Edges 7 := [(1,2), (1,3), (1,4), (5,1), (6,0)]

theorem boundg44 : Universal (edge g44) 7 :=
  combine_pieces g44 g4 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1]).get
    7 2 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g44 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg44) (by exact @boundg2) (by decide) (by decide)

def g45 : Edges 7 := [(0,1), (1,5), (6,0)]

theorem boundg45 : Universal (edge g45) 7 :=
  combine_pieces g45 g11 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3]).get
    4 3 (by exact @boundg11) (by exact @boundg7) (by decide) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g2 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg45) (by decide) (by decide)

def g43p3 : Rule (edge g43) :=
  labelled_rule g43 g25 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg25) (by exact @boundg10) (by decide) (by decide)

def g46 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
