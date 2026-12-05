import Sumner_Family83
import Sumner_PureLeafTransfer

namespace SumnerLocal.ThreeArmBounds.Pivot.Round84
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

private instance modelDec {n : ℕ} (F : Edges n) (b : Bool) : DecidableRel (LeafTransfer.Model (edge F) b) := by
  rintro (_|i) (_|j) <;> unfold LeafTransfer.Model <;> infer_instance

def g0 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (8,1), (9,5), (10,7)]

def g1 : Edges 5 := [(0,1), (1,2), (3,0), (4,2)]

def g2 : Edges 5 := [(1,0), (1,2), (2,3), (4,1)]

theorem boundg1 : Universal (edge g1) 5 :=
  PortSmall.certified g1 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([0, 1, 2, 3, 4]).get, ([3, 4, 2, 0, 1]).get] (by decide) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 5 :=
  PortSmall.certified g2 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 4, 1]).get, ([1, 0, 2, 3, 4]).get, ([2, 1, 3, 4, 0]).get, ([1, 3, 0, 4, 2]).get, ([4, 3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g0p4 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g3 : Edges 1 := []

def g4 : Edges 9 := [(1,2), (3,2), (4,3), (4,5), (5,6), (7,4), (8,6)]

theorem boundg3 : Universal (edge g3) 1 :=
  linear g3 ([0]).get (by decide) (by decide)

def g5 : Edges 8 := [(0,1), (2,1), (3,2), (3,4), (4,5), (6,3), (7,5)]

def g6 : Edges 7 := [(2,1), (2,3), (3,4), (5,2), (6,4)]

def g7 : Edges 0 := []

def g8 : Edges 6 := [(1,0), (1,2), (2,3), (4,1), (5,3)]

def g9 : Edges 4 := [(1,2), (3,2)]

def g10 : Edges 3 := [(0,1), (2,1)]

def g11 : Edges 2 := [(1,0)]

theorem boundg7 : Universal (edge g7) 0 :=
  linear g7 ([]).get (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 2 :=
  linear g11 ([1, 0]).get (by decide) (by decide)

def g10p0 : Rule (edge g10) :=
  labelled_rule g10 g7 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg7) (by exact @boundg11) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  by_window ([g10p0] : List (Rule (edge g10))).get 4 0 2 (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 4 :=
  combine_pieces g9 g10 g3 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg10) (by exact @boundg3) (by decide) (by decide)

def g8p1 : Rule (edge g8) :=
  labelled_rule g8 g3 g9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg3) (by exact @boundg9) (by decide) (by decide)

def g12 : Edges 3 := [(1,0), (2,1)]

theorem boundg12 : Universal (edge g12) 3 :=
  linear g12 ([2, 1, 0]).get (by decide) (by decide)

def g8p2 : Rule (edge g8) :=
  labelled_rule g8 g12 g11 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg12) (by exact @boundg11) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 7 :=
  by_window ([g8p1, g8p2] : List (Rule (edge g8))).get 7 1 2 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 7 :=
  combine_pieces g6 g8 g3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg8) (by exact @boundg3) (by decide) (by decide)

def g5p1 : Rule (edge g5) :=
  labelled_rule g5 g6 g7 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g13 : Edges 2 := [(0,1)]

theorem boundg13 : Universal (edge g13) 2 :=
  linear g13 ([0, 1]).get (by decide) (by decide)

def g5p2 : Rule (edge g5) :=
  labelled_rule g5 g1 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg1) (by exact @boundg13) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 10 :=
  by_window ([g5p1, g5p2] : List (Rule (edge g5))).get 10 5 0 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 10 :=
  combine_pieces g4 g5 g3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg5) (by exact @boundg3) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g14 : Edges 7 := [(1,0), (2,1), (2,3), (3,4), (5,2), (6,4)]

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g1 g3 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg1) (by exact @boundg3) (by decide) (by decide)

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g8 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg8) (by exact @boundg7) (by decide) (by decide)

def g15 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg15 : Universal (edge g15) 4 :=
  linear g15 ([3, 2, 1, 0]).get (by decide) (by decide)

def g14p3 : Rule (edge g14) :=
  labelled_rule g14 g15 g11 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg15) (by exact @boundg11) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  by_window ([g14p1, g14p0, g14p3] : List (Rule (edge g14))).get 8 4 0 (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g12 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg12) (by exact @boundg14) (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 13 :=
  by_window ([g0p4, g0p1, g0p2] : List (Rule (edge g0))).get 13 1 5 (by decide) (by decide)

def g16 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g17 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g18 : Edges 7 := [(1,2), (3,2), (4,3), (4,5), (6,4)]

def g19 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (5,3)]

def g20 : Edges 3 := [(0,1), (2,0)]

theorem boundg20 : Universal (edge g20) 3 :=
  linear g20 ([1, 2, 0]).get (by decide) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g20 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg20) (by exact @boundg13) (by decide) (by decide)

def g21 : Edges 4 := [(0,1), (2,1)]

theorem boundg21 : Universal (edge g21) 4 :=
  combine_pieces g21 g10 g3 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg10) (by exact @boundg3) (by decide) (by decide)

def g19p3 : Rule (edge g19) :=
  labelled_rule g19 g3 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg3) (by exact @boundg21) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 7 :=
  by_window ([g19p2, g19p3] : List (Rule (edge g19))).get 7 1 2 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 7 :=
  combine_pieces g18 g19 g3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg19) (by exact @boundg3) (by decide) (by decide)

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g3 g18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg3) (by exact @boundg18) (by decide) (by decide)

def g22 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg22 : Universal (edge g22) 5 :=
  PortSmall.certified g22 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 4, 2]).get, ([2, 1, 0, 3, 4]).get, ([2, 1, 3, 4, 0]).get, ([4, 3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g12 g22 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @boundg12) (by exact @boundg22) (by decide) (by decide)

def g23 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (7,5)]

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g7 g18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg7) (by exact @boundg18) (by decide) (by decide)

def g23p2 : Rule (edge g23) :=
  labelled_rule g23 g11 g22 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg11) (by exact @boundg22) (by decide) (by decide)

def g24 : Edges 4 := [(1,0), (1,2), (2,3)]

def g25 : Edges 3 := [(0,1), (1,2)]

theorem boundg25 : Universal (edge g25) 3 :=
  linear g25 ([0, 1, 2]).get (by decide) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g25 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg25) (by exact @boundg7) (by decide) (by decide)

def g24p2 : Rule (edge g24) :=
  labelled_rule g24 g11 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0)]).get
    2 1 (by exact @boundg11) (by exact @boundg3) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 4 :=
  by_window ([g24p0, g24p2] : List (Rule (edge g24))).get 4 2 0 (by decide) (by decide)

def g23p4 : Rule (edge g23) :=
  labelled_rule g23 g20 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg20) (by exact @boundg24) (by decide) (by decide)

def g26 : Edges 6 := [(1,0), (1,2), (2,3), (4,3)]

def g27 : Edges 5 := [(1,0), (1,2), (2,3), (4,3)]

theorem boundg27 : Universal (edge g27) 5 :=
  PortSmall.certified g27 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 4, 1]).get, ([1, 0, 2, 4, 3]).get, ([3, 2, 0, 1, 4]).get, ([0, 3, 4, 2, 1]).get, ([3, 0, 1, 2, 4]).get] (by decide) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 6 :=
  combine_pieces g26 g27 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg27) (by exact @boundg3) (by decide) (by decide)

def g23p5 : Rule (edge g23) :=
  labelled_rule g23 g3 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg3) (by exact @boundg26) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 8 :=
  by_window ([g23p1, g23p2, g23p4, g23p5] : List (Rule (edge g23))).get 8 0 4 (by decide) (by decide)

def g17p7 : Rule (edge g17) :=
  labelled_rule g17 g7 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 8 (by exact @boundg7) (by exact @boundg23) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 10 :=
  by_window ([g17p1, g17p2, g17p7] : List (Rule (edge g17))).get 10 0 5 (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 10 :=
  combine_pieces g16 g17 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    10 1 (by exact @boundg17) (by exact @boundg3) (by decide) (by decide)

def g28 : Edges 10 := [(0,1), (1,2), (3,2), (4,3), (4,5), (5,6), (7,0), (8,4), (9,6)]

def g29 : Edges 9 := [(0,1), (3,2), (3,4), (4,5), (6,0), (7,3), (8,5)]

theorem boundg29 : Universal (edge g29) 9 :=
  combine_pieces g29 g8 g20 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inl 4, .inl 5]).get
    7 3 (by exact @boundg8) (by exact @boundg20) (by decide) (by decide)

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g29 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg29) (by exact @boundg7) (by decide) (by decide)

def g30 : Edges 4 := [(0,1), (1,2), (3,0)]

theorem boundg30 : Universal (edge g30) 4 :=
  linear g30 ([1, 2, 3, 0]).get (by decide) (by decide)

def g28p3 : Rule (edge g28) :=
  labelled_rule g28 g1 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inl 3, .inl 4]).get
    5 4 (by exact @boundg1) (by exact @boundg30) (by decide) (by decide)

def g31 : Edges 7 := [(0,1), (1,2), (3,2), (4,3), (5,0), (6,4)]

def g32 : Edges 5 := [(0,1), (2,1), (3,2), (4,3)]

theorem boundg32 : Universal (edge g32) 5 :=
  PortSmall.certified g32 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 3, 2]).get, ([0, 4, 3, 2, 1]).get, ([1, 2, 0, 4, 3]).get, ([3, 4, 1, 0, 2]).get] (by decide) (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g3 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g11 g15 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg11) (by exact @boundg15) (by decide) (by decide)

def g33 : Edges 6 := [(0,1), (1,2), (3,2), (4,3), (5,4)]

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g7 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg7) (by exact @boundg32) (by decide) (by decide)

def g33p1 : Rule (edge g33) :=
  labelled_rule g33 g3 g15 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg3) (by exact @boundg15) (by decide) (by decide)

def g33p3 : Rule (edge g33) :=
  labelled_rule g33 g11 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg11) (by exact @boundg25) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 6 :=
  by_window ([g33p0, g33p1, g33p3] : List (Rule (edge g33))).get 6 0 3 (by decide) (by decide)

def g31p5 : Rule (edge g31) :=
  labelled_rule g31 g7 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg7) (by exact @boundg33) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 8 :=
  by_window ([g31p0, g31p1, g31p5] : List (Rule (edge g31))).get 8 0 4 (by decide) (by decide)

def g28p5 : Rule (edge g28) :=
  labelled_rule g28 g31 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inr (.inl 1)]).get
    8 2 (by exact @boundg31) (by exact @boundg11) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 12 :=
  by_window ([g28p2, g28p3, g28p5] : List (Rule (edge g28))).get 12 5 0 (by decide) (by decide)

def g34 : Edges 9 := [(0,1), (1,2), (3,2), (4,3), (4,5), (6,0), (7,4)]

def g35 : Edges 8 := [(0,1), (1,2), (3,2), (4,3), (4,5), (6,0), (7,4)]

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g11 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inr (.inl 4)]).get
    2 5 (by exact @boundg11) (by exact @boundg22) (by decide) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g3 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 7 (by exact @boundg3) (by exact @boundg19) (by decide) (by decide)

def g35p3 : Rule (edge g35) :=
  labelled_rule g35 g20 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inl 2]).get
    3 4 (by exact @boundg20) (by exact @boundg30) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 9 :=
  by_window ([g35p1, g35p0, g35p3] : List (Rule (edge g35))).get 9 1 4 (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 9 :=
  combine_pieces g34 g35 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    9 1 (by exact @boundg35) (by exact @boundg3) (by decide) (by decide)

def g36 : Edges 6 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg36 : Universal (edge g36) 6 :=
  combine_pieces g36 g22 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg22) (by exact @boundg3) (by decide) (by decide)

abbrev right0 (s : ℕ) := LeafTransfer.Add (edge g0) (7 : Fin 11) true (s+2)
def cut0 : LeafTransfer.Cut (edge g0) (7 : Fin 11) true (edge g16) :=
  ⟨⟨(([some 0, some 1, some 2, some 3, some 4, some 5, some 6, none, some 7, some 8, some 9]).get : Fin 11 → Option (Fin 10)),by decide⟩,rfl,by decide⟩

theorem right0_bound (s : ℕ) : Universal (right0 s) (max (2*s+17) (s+20)) := by
  intro V _ R ht size
  apply LeafTransfer.transfer cut0 (by exact @boundg0) (by exact @boundg16)
    {6, 7, 10} (by change ∀ i ∈ ({6, 7, 10} : Finset (Fin 11)), i=7 ∨ edge g0 i 7; decide) _ _ (by omega) _ R ht size
  rw [Fintype.card_fin]; have h : ({6, 7, 10} : Finset (Fin 11)).card=3 := by decide
  rw [h]; omega

abbrev right1 (s : ℕ) := LeafTransfer.Add (edge g28) (6 : Fin 10) true (s+2)
def cut1 : LeafTransfer.Cut (edge g28) (6 : Fin 10) true (edge g34) :=
  ⟨⟨(([some 0, some 1, some 2, some 3, some 4, some 5, none, some 6, some 7, some 8]).get : Fin 10 → Option (Fin 9)),by decide⟩,rfl,by decide⟩

theorem right1_bound (s : ℕ) : Universal (right1 s) (max (2*s+16) (s+18)) := by
  intro V _ R ht size
  apply LeafTransfer.transfer cut1 (by exact @boundg28) (by exact @boundg34)
    {5, 6, 9} (by change ∀ i ∈ ({5, 6, 9} : Finset (Fin 10)), i=6 ∨ edge g28 i 6; decide) _ _ (by omega) _ R ht size
  rw [Fintype.card_fin]; have h : ({5, 6, 9} : Finset (Fin 10)).card=3 := by decide
  rw [h]; omega

abbrev right3 (s : ℕ) := LeafTransfer.Add (edge g14) (4 : Fin 7) true (s+2)
def cut3 : LeafTransfer.Cut (edge g14) (4 : Fin 7) true (edge g36) :=
  ⟨⟨(([some 0, some 1, some 2, some 3, none, some 4, some 5]).get : Fin 7 → Option (Fin 6)),by decide⟩,rfl,by decide⟩

theorem right3_bound (s : ℕ) : Universal (right3 s) (max (2*s+12) (s+12)) := by
  intro V _ R ht size
  apply LeafTransfer.transfer cut3 (by exact @boundg14) (by exact @boundg36)
    {3, 4, 6} (by change ∀ i ∈ ({3, 4, 6} : Finset (Fin 7)), i=4 ∨ edge g14 i 4; decide) _ _ (by omega) _ R ht size
  rw [Fintype.card_fin]; have h : ({3, 4, 6} : Finset (Fin 7)).card=3 := by decide
  rw [h]; omega

def g37 : Edges 19 := [(0,9), (0,10), (1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (8,14), (8,15), (8,18), (11,0), (12,2), (13,6), (16,8), (17,0)]

def g38 : Edges 17 := [(0,8), (0,9), (1,0), (2,3), (4,3), (5,4), (5,6), (6,7), (7,12), (7,13), (7,16), (10,0), (11,5), (14,7), (15,0)]

def g39 : Edges 6 := [(0,2), (0,3), (1,0), (4,0), (5,0)]

def g40 : Edges 11 := [(0,1), (2,1), (3,2), (3,4), (4,5), (5,7), (5,8), (5,10), (6,3), (9,5)]

def g41 : Edges 3 := []

def g42 : Edges 2 := []

theorem boundg41 : Universal (edge g41) 3 :=
  linear g41 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 2 :=
  linear g42 ([0, 1]).get (by decide) (by decide)

def g39p0 : Rule (edge g39) :=
  labelled_rule g39 g41 g42 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2]).get
    3 2 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 9 :=
  by_window ([g39p0] : List (Rule (edge g39))).get 9 3 2 (by decide) (by decide)

def g43 : Edges 7 := [(0,1), (2,1), (3,2), (3,4), (5,3)]

theorem boundg43 : Universal (edge g43) 7 :=
  combine_pieces g43 g19 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg19) (by exact @boundg3) (by decide) (by decide)

def g40p5 : Rule (edge g40) :=
  labelled_rule g40 g43 g41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inr (.inl 0), .inr (.inl 1), .inl 6, .inr (.inl 2)]).get
    7 3 (by exact @boundg43) (by exact @boundg41) (by decide) (by decide)

def g44 : Edges 5 := [(0,1), (0,2), (0,4), (3,0)]

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g3 g41 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inr (.inl 2)]).get
    1 3 (by exact @boundg3) (by exact @boundg41) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 7 :=
  by_window ([g44p0] : List (Rule (edge g44))).get 7 1 3 (by decide) (by decide)

def g40p4 : Rule (edge g40) :=
  labelled_rule g40 g32 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 7 (by exact @boundg32) (by exact @boundg44) (by decide) (by decide)

def g45 : Edges 8 := [(0,1), (1,2), (2,4), (2,5), (2,7), (3,0), (6,2)]

def g46 : Edges 4 := [(0,1), (2,0)]

theorem boundg46 : Universal (edge g46) 4 :=
  combine_pieces g46 g20 g3 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg20) (by exact @boundg3) (by decide) (by decide)

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g46 g41 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inr (.inl 2)]).get
    4 3 (by exact @boundg46) (by exact @boundg41) (by decide) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g11 g44 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 7 (by exact @boundg11) (by exact @boundg44) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 11 :=
  by_window ([g45p2, g45p1] : List (Rule (edge g45))).get 11 2 3 (by decide) (by decide)

def g40p2 : Rule (edge g40) :=
  labelled_rule g40 g45 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg45) (by exact @boundg13) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 14 :=
  by_window ([g40p5, g40p4, g40p2] : List (Rule (edge g40))).get 14 5 2 (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 20 :=
  combine_pieces g38 g39 g40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inr 10]).get
    9 14 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g3 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 20 (by exact @boundg3) (by exact @boundg38) (by decide) (by decide)

def g47 : Edges 8 := [(0,3), (0,4), (1,0), (2,1), (5,0), (6,2), (7,0)]

def g48 : Edges 10 := [(1,0), (2,1), (2,3), (3,4), (4,6), (4,7), (4,9), (5,2), (8,4)]

def g49 : Edges 5 := [(1,0), (3,1)]

theorem boundg49 : Universal (edge g49) 5 :=
  combine_pieces g49 g12 g42 ([.inl 0, .inl 1, .inr 0, .inl 2, .inr 1]).get
    3 2 (by exact @boundg12) (by exact @boundg42) (by decide) (by decide)

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g49 g42 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg49) (by exact @boundg42) (by decide) (by decide)

def g50 : Edges 7 := [(0,3), (1,0), (2,1), (4,0), (5,2), (6,0)]

noncomputable def middle0grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g50) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g50) middle0grade 9 4 4 {0}
    [(1,0,false,0), (4,0,false,0), (6,0,false,0), (2,1,false,0), (5,2,false,0), (3,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g50) (edge g3) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50p0 : Rule (edge g50) :=
  labelled_rule g50 g49 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg49) (by exact @boundg3) (by decide) (by decide)

def g51 : Edges 4 := [(0,1), (2,0), (3,0)]

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g42 g3 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1]).get
    2 1 (by exact @boundg42) (by exact @boundg3) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 5 :=
  by_window ([g51p0] : List (Rule (edge g51))).get 5 2 1 (by decide) (by decide)

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g11 g51 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inl 1, .inr (.inl 3)]).get
    2 5 (by exact @boundg11) (by exact @boundg51) (by decide) (by decide)

def g52 : Edges 6 := [(0,3), (1,0), (2,1), (4,2), (5,0)]

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g11 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inl 1, .inr (.inl 2)]).get
    2 3 (by exact @boundg11) (by exact @boundg20) (by decide) (by decide)

def g53 : Edges 5 := [(0,3), (1,0), (2,1), (4,0)]

theorem boundg53 : Universal (edge g53) 5 :=
  PortSmall.certified g53 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 4, 3, 2, 0]).get, ([1, 3, 2, 4, 0]).get, ([3, 1, 0, 4, 2]).get] (by decide) (by decide) (by decide)

def g52p4 : Rule (edge g52) :=
  labelled_rule g52 g7 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg7) (by exact @boundg53) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 7 :=
  by_window ([g52p1, g52p4] : List (Rule (edge g52))).get 7 0 3 (by decide) (by decide)

def g50p4 : Rule (edge g50) :=
  labelled_rule g50 g7 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg7) (by exact @boundg52) (by decide) (by decide)

def g54 : Edges 6 := [(1,0), (2,1), (3,0), (4,2), (5,0)]

def g55 : Edges 5 := [(1,0), (2,1), (3,2), (4,0)]

theorem boundg55 : Universal (edge g55) 5 :=
  PortSmall.certified g55 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 4, 3, 2, 0]).get, ([4, 1, 0, 2, 3]).get, ([4, 3, 2, 0, 1]).get] (by decide) (by decide) (by decide)

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g7 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg7) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 3 := [(1,0), (2,0)]

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g7 g11 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1)]).get
    0 2 (by exact @boundg7) (by exact @boundg11) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 4 :=
  by_window ([g56p1] : List (Rule (edge g56))).get 4 0 2 (by decide) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g11 g56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inl 1, .inr (.inl 2)]).get
    2 4 (by exact @boundg11) (by exact @boundg56) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 8 :=
  by_window ([g54p3, g54p1] : List (Rule (edge g54))).get 8 0 4 (by decide) (by decide)

def g50p3 : Rule (edge g50) :=
  labelled_rule g50 g54 g7 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg54) (by exact @boundg7) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 9 :=
  ScoreSeed.by_scores ([g50p0, g50p1, g50p4, g50p3] : List (Rule (edge g50))).get 9 4 4 (by decide) middle0

def g47p3 : Rule (edge g47) :=
  labelled_rule g47 g50 g7 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg50) (by exact @boundg7) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 11 :=
  by_window ([g47p0, g47p3] : List (Rule (edge g47))).get 11 5 0 (by decide) (by decide)

def g48p4 : Rule (edge g48) :=
  labelled_rule g48 g36 g41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inr (.inl 2)]).get
    6 3 (by exact @boundg36) (by exact @boundg41) (by decide) (by decide)

def g48p3 : Rule (edge g48) :=
  labelled_rule g48 g15 g44 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg15) (by exact @boundg44) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 13 :=
  by_window ([g48p4, g48p3] : List (Rule (edge g48))).get 13 4 3 (by decide) (by decide)

def g37p3 : Rule (edge g37) :=
  labelled_rule g37 g47 g48 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 7, .inr (.inl 9)]).get
    11 13 (by exact @boundg47) (by exact @boundg48) (by decide) (by decide)

theorem one32 : Universal (edge g37) 32 :=
  by_window ([g37p2, g37p3] : List (Rule (edge g37))).get 32 1 13 (by decide) (by decide)

theorem labelledOne32 : Universal (Family83.tree 1) 32 := by
  intro V _ R ht n; obtain ⟨f,h⟩ := one32 R ht n
  exact ⟨f,fun i j a => h i j ((by decide : ∀ i j, Family83.tree 1 i j → edge g37 i j) i j a)⟩

def g57 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,13), (8,1), (9,5), (10,7)]

def g57p7 : Rule (edge g57) :=
  labelled_rule g57 g16 g41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    10 3 (by exact @boundg16) (by exact @boundg41) (by decide) (by decide)

def g58 : Edges 13 := [(1,0), (1,2), (4,3), (4,5), (5,6), (6,10), (6,11), (6,12), (7,1), (8,4), (9,6)]

def g59 : Edges 9 := [(1,0), (1,2), (2,3), (3,6), (3,7), (3,8), (4,1), (5,3)]

def g60 : Edges 4 := [(1,0), (1,2), (3,1)]

def g61 : Edges 5 := [(1,0), (1,2), (3,1)]

def g60p1 : Rule (edge g60) :=
  labelled_rule g60 g3 g42 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg3) (by exact @boundg42) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 5 :=
  by_window ([g60p1] : List (Rule (edge g60))).get 5 1 2 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 5 :=
  combine_pieces g61 g60 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg60) (by exact @boundg3) (by decide) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g61 g41 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 3 (by exact @boundg61) (by exact @boundg41) (by decide) (by decide)

def g62 : Edges 5 := [(0,2), (0,3), (0,4), (1,0)]

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g3 g41 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    1 3 (by exact @boundg3) (by exact @boundg41) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 7 :=
  by_window ([g62p0] : List (Rule (edge g62))).get 7 1 3 (by decide) (by decide)

def g59p2 : Rule (edge g59) :=
  labelled_rule g59 g12 g62 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg12) (by exact @boundg62) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 12 :=
  by_window ([g59p3, g59p2] : List (Rule (edge g59))).get 12 3 3 (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 14 :=
  combine_pieces g58 g59 g60 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 5 (by exact @boundg59) (by exact @boundg60) (by decide) (by decide)

def g57p3 : Rule (edge g57) :=
  labelled_rule g57 g58 g7 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg58) (by exact @boundg7) (by decide) (by decide)

def g63 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,4), (6,1), (7,5)]

def g64 : Edges 6 := [(1,2), (3,2), (4,3), (5,4)]

theorem boundg64 : Universal (edge g64) 6 :=
  combine_pieces g64 g3 g32 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    1 5 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g3 g64 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg3) (by exact @boundg64) (by decide) (by decide)

def g63p2 : Rule (edge g63) :=
  labelled_rule g63 g12 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inr (.inl 3)]).get
    3 4 (by exact @boundg12) (by exact @boundg15) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 9 :=
  by_window ([g63p1, g63p2] : List (Rule (edge g63))).get 9 1 4 (by decide) (by decide)

def g57p6 : Rule (edge g57) :=
  labelled_rule g57 g63 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    9 7 (by exact @boundg63) (by exact @boundg62) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 18 :=
  by_window ([g57p7, g57p3, g57p6] : List (Rule (edge g57))).get 18 9 0 (by decide) (by decide)

private instance addDec84 {n : ℕ} (F : Edges n) (p : Fin n) (b : Bool) (k : ℕ) : DecidableRel (LeafTransfer.Add (edge F) p b k) := by
  rintro (i|i) (j|j) <;> unfold LeafTransfer.Add <;> infer_instance

theorem smallRight0 : Universal (right0 0) 18 := by
  let label : Fin 11 ⊕ Fin (0+2) → Fin 14 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get ([11, 12]).get
  intro V _ R ht size; exact ForestBudget.transport (E:=edge g57) ⟨label,by decide⟩
    (by decide) (by exact @boundg57) R ht size

theorem smallRight1 : Universal (right0 1) 18 := by
  let label : Fin 11 ⊕ Fin (1+2) → Fin 14 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get ([11, 12, 13]).get
  intro V _ R ht size; exact ForestBudget.transport (E:=edge g57) ⟨label,by decide⟩
    (by decide) (by exact @boundg57) R ht size

end SumnerLocal.ThreeArmBounds.Pivot.Round84
