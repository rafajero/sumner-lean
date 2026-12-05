import Sumner_PortGrowth
import Sumner_PortSmall

namespace SumnerLocal.ThreeArmBounds.Pivot.Round83Pivots
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,9), (0,10), (1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (8,14), (8,15), (11,0), (12,2), (13,6), (16,8)]

def g1 : Edges 1 := []

def g2 : Edges 15 := [(0,8), (0,9), (1,0), (2,3), (4,3), (5,4), (5,6), (6,7), (7,12), (7,13), (10,0), (11,5), (14,7)]

theorem boundg1 : Universal (edge g1) 1 :=
  linear g1 ([0]).get (by decide) (by decide)

def g3 : Edges 5 := [(0,2), (0,3), (1,0), (4,0)]

def g4 : Edges 10 := [(0,1), (2,1), (3,2), (3,4), (4,5), (5,7), (5,8), (6,3), (9,5)]

def g5 : Edges 2 := []

theorem boundg5 : Universal (edge g5) 2 :=
  linear g5 ([0, 1]).get (by decide) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g5 g5 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1]).get
    2 2 (by exact @boundg5) (by exact @boundg5) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 7 :=
  by_window ([g3p0] : List (Rule (edge g3))).get 7 2 2 (by decide) (by decide)

def g6 : Edges 7 := [(0,1), (2,1), (3,2), (3,4), (5,3)]

def g7 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (5,3)]

def g8 : Edges 3 := [(0,1), (2,0)]

def g9 : Edges 2 := [(0,1)]

theorem boundg8 : Universal (edge g8) 3 :=
  linear g8 ([1, 2, 0]).get (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 2 :=
  linear g9 ([0, 1]).get (by decide) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g8 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g10 : Edges 4 := [(0,1), (2,1)]

def g11 : Edges 3 := [(0,1), (2,1)]

def g12 : Edges 0 := []

def g13 : Edges 2 := [(1,0)]

theorem boundg12 : Universal (edge g12) 0 :=
  linear g12 ([]).get (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 2 :=
  linear g13 ([1, 0]).get (by decide) (by decide)

def g11p0 : Rule (edge g11) :=
  labelled_rule g11 g12 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 4 :=
  by_window ([g11p0] : List (Rule (edge g11))).get 4 0 2 (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  combine_pieces g10 g11 g1 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg11) (by exact @boundg1) (by decide) (by decide)

def g7p3 : Rule (edge g7) :=
  labelled_rule g7 g1 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg1) (by exact @boundg10) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 7 :=
  by_window ([g7p2, g7p3] : List (Rule (edge g7))).get 7 1 2 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 7 :=
  combine_pieces g6 g7 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg7) (by exact @boundg1) (by decide) (by decide)

def g4p5 : Rule (edge g4) :=
  labelled_rule g4 g6 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inr (.inl 0), .inr (.inl 1), .inl 6]).get
    7 2 (by exact @boundg6) (by exact @boundg5) (by decide) (by decide)

def g14 : Edges 9 := [(2,1), (2,3), (3,4), (4,6), (4,7), (5,2), (8,4)]

def g15 : Edges 8 := [(1,0), (1,2), (2,3), (3,5), (3,6), (4,1), (7,3)]

def g16 : Edges 5 := [(1,0), (1,2), (3,1)]

def g17 : Edges 4 := [(1,0), (1,2), (3,1)]

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g1 g5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg1) (by exact @boundg5) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 5 :=
  by_window ([g17p1] : List (Rule (edge g17))).get 5 1 2 (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 5 :=
  combine_pieces g16 g17 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg17) (by exact @boundg1) (by decide) (by decide)

def g15p3 : Rule (edge g15) :=
  labelled_rule g15 g16 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4]).get
    5 2 (by exact @boundg16) (by exact @boundg5) (by decide) (by decide)

def g18 : Edges 3 := [(1,0), (2,1)]

def g19 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg18 : Universal (edge g18) 3 :=
  linear g18 ([2, 1, 0]).get (by decide) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g1 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg1) (by exact @boundg5) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 5 :=
  by_window ([g19p0] : List (Rule (edge g19))).get 5 1 2 (by decide) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g18 g19 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 5 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 10 :=
  by_window ([g15p3, g15p2] : List (Rule (edge g15))).get 10 3 2 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  combine_pieces g14 g15 g1 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg15) (by exact @boundg1) (by decide) (by decide)

def g4p1 : Rule (edge g4) :=
  labelled_rule g4 g14 g12 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg14) (by exact @boundg12) (by decide) (by decide)

def g20 : Edges 5 := [(0,1), (2,1), (3,2), (4,3)]

theorem boundg20 : Universal (edge g20) 5 :=
  PortSmall.certified g20 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 3, 2]).get, ([0, 4, 3, 2, 1]).get, ([1, 2, 0, 4, 3]).get, ([3, 4, 1, 0, 2]).get] (by decide) (by decide) (by decide)

def g4p4 : Rule (edge g4) :=
  labelled_rule g4 g20 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    5 5 (by exact @boundg20) (by exact @boundg19) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  by_window ([g4p5, g4p1, g4p4] : List (Rule (edge g4))).get 12 5 0 (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 17 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    7 12 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g21 : Edges 7 := [(0,3), (0,4), (1,0), (2,1), (5,0), (6,2)]

def g22 : Edges 9 := [(1,0), (2,1), (2,3), (3,4), (4,6), (4,7), (5,2), (8,4)]

def g23 : Edges 4 := [(1,0), (3,1)]

theorem boundg23 : Universal (edge g23) 4 :=
  combine_pieces g23 g18 g1 ([.inl 0, .inl 1, .inr 0, .inl 2]).get
    3 1 (by exact @boundg18) (by exact @boundg1) (by decide) (by decide)

def g21p0 : Rule (edge g21) :=
  labelled_rule g21 g23 g5 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3]).get
    4 2 (by exact @boundg23) (by exact @boundg5) (by decide) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g13 g19 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg19) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 9 :=
  by_window ([g21p0, g21p1] : List (Rule (edge g21))).get 9 2 2 (by decide) (by decide)

def g24 : Edges 7 := [(1,0), (2,3), (3,4), (3,5), (6,3)]

def g25 : Edges 5 := [(0,1), (1,2), (1,3), (4,1)]

def g25p1 : Rule (edge g25) :=
  labelled_rule g25 g5 g5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1]).get
    2 2 (by exact @boundg5) (by exact @boundg5) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 7 :=
  by_window ([g25p1] : List (Rule (edge g25))).get 7 2 2 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 7 :=
  combine_pieces g24 g25 g13 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @boundg25) (by exact @boundg13) (by decide) (by decide)

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g1 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

def g26 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg26 : Universal (edge g26) 4 :=
  linear g26 ([3, 2, 1, 0]).get (by decide) (by decide)

def g22p3 : Rule (edge g22) :=
  labelled_rule g22 g26 g19 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 5 (by exact @boundg26) (by exact @boundg19) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 11 :=
  by_window ([g22p2, g22p3] : List (Rule (edge g22))).get 11 1 5 (by decide) (by decide)

def g0p3 : Rule (edge g0) :=
  labelled_rule g0 g21 g22 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    9 11 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

theorem bound26 : Universal (edge g0) 26 :=
  by_window ([g0p2, g0p3] : List (Rule (edge g0))).get 26 1 11 (by decide) (by decide)

def g27 : Edges 21 := [(0,9), (0,10), (1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (8,14), (8,15), (8,18), (8,20), (11,0), (12,2), (13,6), (16,8), (17,0), (19,0)]

def g28 : Edges 19 := [(0,8), (0,9), (1,0), (2,3), (4,3), (5,4), (5,6), (6,7), (7,12), (7,13), (7,16), (7,18), (10,0), (11,5), (14,7), (15,0), (17,0)]

def g29 : Edges 7 := [(0,2), (0,3), (1,0), (4,0), (5,0), (6,0)]

def g30 : Edges 12 := [(0,1), (2,1), (3,2), (3,4), (4,5), (5,7), (5,8), (5,10), (5,11), (6,3), (9,5)]

def g31 : Edges 4 := []

theorem boundg31 : Universal (edge g31) 4 :=
  linear g31 ([0, 1, 2, 3]).get (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g31 g5 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg31) (by exact @boundg5) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 11 :=
  by_window ([g29p0] : List (Rule (edge g29))).get 11 4 2 (by decide) (by decide)

def g30p5 : Rule (edge g30) :=
  labelled_rule g30 g6 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inr (.inl 0), .inr (.inl 1), .inl 6, .inr (.inl 2), .inr (.inl 3)]).get
    7 4 (by exact @boundg6) (by exact @boundg31) (by decide) (by decide)

def g32 : Edges 10 := [(0,1), (2,1), (3,4), (4,5), (4,6), (4,8), (4,9), (7,4)]

def g33 : Edges 7 := [(0,1), (1,2), (1,3), (1,5), (1,6), (4,1)]

def g33p1 : Rule (edge g33) :=
  labelled_rule g33 g5 g31 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg5) (by exact @boundg31) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 11 :=
  by_window ([g33p1] : List (Rule (edge g33))).get 11 2 4 (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 11 :=
  combine_pieces g32 g33 g11 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg33) (by exact @boundg11) (by decide) (by decide)

def g30p3 : Rule (edge g30) :=
  labelled_rule g30 g1 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 11 (by exact @boundg1) (by exact @boundg32) (by decide) (by decide)

def g34 : Edges 6 := [(0,1), (0,2), (0,4), (0,5), (3,0)]

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g1 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg1) (by exact @boundg31) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 9 :=
  by_window ([g34p0] : List (Rule (edge g34))).get 9 1 4 (by decide) (by decide)

def g30p4 : Rule (edge g30) :=
  labelled_rule g30 g20 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 9 (by exact @boundg20) (by exact @boundg34) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 16 :=
  by_window ([g30p5, g30p3, g30p4] : List (Rule (edge g30))).get 16 1 4 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 23 :=
  combine_pieces g28 g29 g30 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inr 10, .inl 6, .inr 11]).get
    11 16 (by exact @boundg29) (by exact @boundg30) (by decide) (by decide)

def g27p2 : Rule (edge g27) :=
  labelled_rule g27 g1 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    1 23 (by exact @boundg1) (by exact @boundg28) (by decide) (by decide)

def g35 : Edges 9 := [(0,1), (1,2), (2,4), (2,5), (2,7), (2,8), (3,0), (6,2)]

def g36 : Edges 11 := [(0,5), (0,6), (1,0), (2,1), (2,3), (3,4), (7,0), (8,2), (9,0), (10,0)]

def g37 : Edges 4 := [(0,1), (2,0)]

theorem boundg37 : Universal (edge g37) 4 :=
  combine_pieces g37 g8 g1 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg8) (by exact @boundg1) (by decide) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g37 g31 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg37) (by exact @boundg31) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g13 g34 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 9 (by exact @boundg13) (by exact @boundg34) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 13 :=
  by_window ([g35p2, g35p1] : List (Rule (edge g35))).get 13 2 4 (by decide) (by decide)

noncomputable def middle0grade : Fin 11 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g36) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g36) middle0grade 15 7 8 {0}
    [(1,0,false,0), (7,0,false,0), (9,0,false,0), (10,0,false,0), (2,1,false,0), (3,2,true,0), (8,2,false,0), (4,3,true,0), (5,0,true,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g36) (edge g1) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g38 : Edges 8 := [(1,0), (1,2), (2,3), (5,1)]

def g39 : Edges 5 := [(1,0), (1,2), (2,3), (4,1)]

def g40 : Edges 3 := []

theorem boundg39 : Universal (edge g39) 5 :=
  PortSmall.certified g39 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 4, 1]).get, ([1, 0, 2, 3, 4]).get, ([2, 1, 3, 4, 0]).get, ([1, 3, 0, 4, 2]).get, ([4, 3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 3 :=
  linear g40 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 8 :=
  combine_pieces g38 g39 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inr 1, .inr 2]).get
    5 3 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g38 g5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg38) (by exact @boundg5) (by decide) (by decide)

def g41 : Edges 9 := [(0,4), (0,5), (1,0), (2,3), (6,0), (7,0), (8,0)]

theorem boundg41 : Universal (edge g41) 11 :=
  combine_pieces g41 g29 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @boundg29) (by exact @boundg9) (by decide) (by decide)

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g1 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @boundg1) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 4 := [(0,1), (1,2), (3,0)]

def g43 : Edges 6 := [(0,1), (0,2), (3,0), (4,0), (5,0)]

theorem boundg42 : Universal (edge g42) 4 :=
  linear g42 ([1, 2, 3, 0]).get (by decide) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g40 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg40) (by exact @boundg5) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 9 :=
  by_window ([g43p0] : List (Rule (edge g43))).get 9 3 2 (by decide) (by decide)

def g36p1 : Rule (edge g36) :=
  labelled_rule g36 g42 g43 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inr (.inl 4), .inr (.inl 5)]).get
    4 9 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

def g44 : Edges 10 := [(0,5), (1,0), (2,1), (2,3), (3,4), (6,0), (7,2), (8,0), (9,0)]

noncomputable def middle1grade : Fin 10 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g44) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g44) middle1grade 13 5 6 {3}
    [(2,3,false,0), (1,2,true,0), (0,1,true,0), (6,0,false,0), (8,0,false,0), (9,0,false,0), (4,3,true,0), (7,2,false,0), (5,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g44) (edge g1) middle1grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g38 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg38) (by exact @boundg1) (by decide) (by decide)

def g45 : Edges 8 := [(0,4), (1,0), (2,3), (5,0), (6,0), (7,0)]

def g46 : Edges 6 := [(0,2), (1,0), (3,0), (4,0), (5,0)]

def g46p0 : Rule (edge g46) :=
  labelled_rule g46 g31 g1 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg31) (by exact @boundg1) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 9 :=
  by_window ([g46p0] : List (Rule (edge g46))).get 9 4 1 (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 9 :=
  combine_pieces g45 g46 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg46) (by exact @boundg9) (by decide) (by decide)

def g44p2 : Rule (edge g44) :=
  labelled_rule g44 g1 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @boundg1) (by exact @boundg45) (by decide) (by decide)

def g47 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g40 g1 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2]).get
    3 1 (by exact @boundg40) (by exact @boundg1) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 7 :=
  by_window ([g47p0] : List (Rule (edge g47))).get 7 3 1 (by decide) (by decide)

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g42 g47 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg42) (by exact @boundg47) (by decide) (by decide)

def g48 : Edges 9 := [(1,0), (2,1), (2,3), (3,4), (5,0), (6,2), (7,0), (8,0)]

def g49 : Edges 7 := [(1,0), (2,3), (4,0), (5,0), (6,0)]

def g50 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g50p0 : Rule (edge g50) :=
  labelled_rule g50 g31 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg31) (by exact @boundg12) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 8 :=
  by_window ([g50p0] : List (Rule (edge g50))).get 8 4 0 (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 8 :=
  combine_pieces g49 g50 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    8 2 (by exact @boundg50) (by exact @boundg9) (by decide) (by decide)

def g48p2 : Rule (edge g48) :=
  labelled_rule g48 g1 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg1) (by exact @boundg49) (by decide) (by decide)

def g51 : Edges 4 := [(1,0), (2,0), (3,0)]

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g40 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg40) (by exact @boundg12) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 6 :=
  by_window ([g51p0] : List (Rule (edge g51))).get 6 3 0 (by decide) (by decide)

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g42 g51 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 6 (by exact @boundg42) (by exact @boundg51) (by decide) (by decide)

def g52 : Edges 8 := [(1,0), (2,1), (2,3), (3,4), (5,2), (6,0), (7,0)]

def g53 : Edges 6 := [(1,0), (2,3), (4,0), (5,0)]

theorem boundg53 : Universal (edge g53) 6 :=
  combine_pieces g53 g51 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    6 2 (by exact @boundg51) (by exact @boundg9) (by decide) (by decide)

def g52p2 : Rule (edge g52) :=
  labelled_rule g52 g1 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg1) (by exact @boundg53) (by decide) (by decide)

def g54 : Edges 3 := [(1,0), (2,0)]

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g12 g13 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1)]).get
    0 2 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 4 :=
  by_window ([g54p1] : List (Rule (edge g54))).get 4 0 2 (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g42 g54 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @boundg42) (by exact @boundg54) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 10 :=
  by_window ([g52p2, g52p1] : List (Rule (edge g52))).get 10 1 4 (by decide) (by decide)

def g48p5 : Rule (edge g48) :=
  labelled_rule g48 g12 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg12) (by exact @boundg52) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 12 :=
  by_window ([g48p2, g48p1, g48p5] : List (Rule (edge g48))).get 12 0 6 (by decide) (by decide)

def g44p5 : Rule (edge g44) :=
  labelled_rule g44 g48 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg48) (by exact @boundg12) (by decide) (by decide)

def g55 : Edges 9 := [(0,5), (1,0), (2,1), (2,3), (3,4), (6,2), (7,0), (8,0)]

def g56 : Edges 7 := [(0,4), (1,0), (2,3), (5,0), (6,0)]

def g57 : Edges 5 := [(0,2), (1,0), (3,0), (4,0)]

def g57p0 : Rule (edge g57) :=
  labelled_rule g57 g40 g1 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1, .inl 2]).get
    3 1 (by exact @boundg40) (by exact @boundg1) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 7 :=
  by_window ([g57p0] : List (Rule (edge g57))).get 7 3 1 (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 7 :=
  combine_pieces g56 g57 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @boundg57) (by exact @boundg9) (by decide) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g1 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg1) (by exact @boundg56) (by decide) (by decide)

def g58 : Edges 4 := [(0,1), (2,0), (3,0)]

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g5 g1 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1]).get
    2 1 (by exact @boundg5) (by exact @boundg1) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 5 :=
  by_window ([g58p0] : List (Rule (edge g58))).get 5 2 1 (by decide) (by decide)

def g55p1 : Rule (edge g55) :=
  labelled_rule g55 g42 g58 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 5 (by exact @boundg42) (by exact @boundg58) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 11 :=
  by_window ([g55p2, g55p1] : List (Rule (edge g55))).get 11 1 5 (by decide) (by decide)

def g44p6 : Rule (edge g44) :=
  labelled_rule g44 g12 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg12) (by exact @boundg55) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 13 :=
  ScoreSeed.by_scores ([g44p0, g44p2, g44p1, g44p5, g44p6] : List (Rule (edge g44))).get 13 5 6 (by decide) middle1

def g36p5 : Rule (edge g36) :=
  labelled_rule g36 g44 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg44) (by exact @boundg12) (by decide) (by decide)

def g59 : Edges 10 := [(0,5), (0,6), (1,0), (2,1), (2,3), (3,4), (7,2), (8,0), (9,0)]

noncomputable def middle2grade : Fin 10 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g59) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) middle2grade 13 6 6 {0}
    [(5,0,true,0), (1,0,false,0), (8,0,false,0), (9,0,false,0), (2,1,false,0), (3,2,true,0), (4,3,true,0), (7,2,false,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g1) middle2grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g60 : Edges 7 := [(1,0), (1,2), (2,3), (4,1)]

theorem boundg60 : Universal (edge g60) 7 :=
  combine_pieces g60 g39 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg39) (by exact @boundg5) (by decide) (by decide)

def g59p0 : Rule (edge g59) :=
  labelled_rule g59 g60 g5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6]).get
    7 2 (by exact @boundg60) (by exact @boundg5) (by decide) (by decide)

def g61 : Edges 8 := [(0,4), (0,5), (1,0), (2,3), (6,0), (7,0)]

def g62 : Edges 6 := [(0,2), (0,3), (1,0), (4,0), (5,0)]

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g40 g5 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2]).get
    3 2 (by exact @boundg40) (by exact @boundg5) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 9 :=
  by_window ([g62p0] : List (Rule (edge g62))).get 9 3 2 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 9 :=
  combine_pieces g61 g62 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg62) (by exact @boundg9) (by decide) (by decide)

def g59p2 : Rule (edge g59) :=
  labelled_rule g59 g1 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @boundg1) (by exact @boundg61) (by decide) (by decide)

def g63 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def g63p0 : Rule (edge g63) :=
  labelled_rule g63 g5 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1]).get
    2 2 (by exact @boundg5) (by exact @boundg5) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 7 :=
  by_window ([g63p0] : List (Rule (edge g63))).get 7 2 2 (by decide) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g42 g63 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg42) (by exact @boundg63) (by decide) (by decide)

def g59p5 : Rule (edge g59) :=
  labelled_rule g59 g55 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg55) (by exact @boundg12) (by decide) (by decide)

def g64 : Edges 9 := [(0,5), (0,6), (1,0), (2,1), (2,3), (3,4), (7,0), (8,0)]

def g65 : Edges 6 := [(1,0), (1,2), (2,3)]

def g66 : Edges 4 := [(1,0), (1,2), (2,3)]

def g67 : Edges 3 := [(0,1), (1,2)]

theorem boundg67 : Universal (edge g67) 3 :=
  linear g67 ([0, 1, 2]).get (by decide) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g67 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg67) (by exact @boundg12) (by decide) (by decide)

def g66p2 : Rule (edge g66) :=
  labelled_rule g66 g13 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0)]).get
    2 1 (by exact @boundg13) (by exact @boundg1) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 4 :=
  by_window ([g66p0, g66p2] : List (Rule (edge g66))).get 4 2 0 (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 6 :=
  combine_pieces g65 g66 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    4 2 (by exact @boundg66) (by exact @boundg5) (by decide) (by decide)

def g64p0 : Rule (edge g64) :=
  labelled_rule g64 g65 g5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5]).get
    6 2 (by exact @boundg65) (by exact @boundg5) (by decide) (by decide)

def g68 : Edges 8 := [(0,5), (1,0), (2,1), (2,3), (3,4), (6,0), (7,0)]

def g68p2 : Rule (edge g68) :=
  labelled_rule g68 g12 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg12) (by exact @boundg56) (by decide) (by decide)

def g68p1 : Rule (edge g68) :=
  labelled_rule g68 g67 g58 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 5 (by exact @boundg67) (by exact @boundg58) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 10 :=
  by_window ([g68p2, g68p1] : List (Rule (edge g68))).get 10 0 5 (by decide) (by decide)

def g64p5 : Rule (edge g64) :=
  labelled_rule g64 g68 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg68) (by exact @boundg12) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 12 :=
  by_window ([g64p0, g64p5] : List (Rule (edge g64))).get 12 6 0 (by decide) (by decide)

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g12 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg12) (by exact @boundg64) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 13 :=
  ScoreSeed.by_scores ([g59p0, g59p2, g59p1, g59p5, g59p7] : List (Rule (edge g59))).get 13 6 6 (by decide) middle2

def g36p7 : Rule (edge g36) :=
  labelled_rule g36 g12 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg12) (by exact @boundg59) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 15 :=
  ScoreSeed.by_scores ([g36p0, g36p2, g36p1, g36p5, g36p7] : List (Rule (edge g36))).get 15 7 8 (by decide) middle0

def g27p5 : Rule (edge g27) :=
  labelled_rule g27 g35 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 9), .inl 7, .inr (.inl 10), .inl 8]).get
    13 15 (by exact @boundg35) (by exact @boundg36) (by decide) (by decide)

theorem bound36 : Universal (edge g27) 36 :=
  by_window ([g27p2, g27p5] : List (Rule (edge g27))).get 36 1 15 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.Round83Pivots
