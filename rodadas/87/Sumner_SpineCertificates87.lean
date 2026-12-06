import Sumner_RootSlackLabels
import Sumner_Independent85
import Sumner_Family83

namespace SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 23 := [(0,1), (0,9), (0,10), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (8,14), (8,15), (8,20), (8,21), (8,22), (11,0), (12,2), (13,6), (16,8), (17,0), (18,0), (19,0)]

def g1 : Edges 4 := []

def g2 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,12), (7,13), (7,15), (7,16), (7,17), (10,1), (11,5), (14,7)]

theorem boundg1 : Universal (edge g1) 4 := @Round85.boundg50

def g3 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,10), (7,11), (7,13), (7,14), (7,15), (8,1), (9,5), (12,7)]

def g4 : Edges 2 := []

def g5 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g6 : Edges 5 := []

theorem boundg5 : Universal (edge g5) 10 := @Round84.boundg16

theorem boundg6 : Universal (edge g6) 5 :=
  linear g6 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g3p7 : Rule (edge g3) :=
  labelled_rule g3 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    10 5 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 15 := [(1,0), (1,2), (4,3), (4,5), (5,6), (6,9), (6,10), (6,12), (6,13), (6,14), (7,1), (8,4), (11,6)]

def g8 : Edges 0 := []

def g9 : Edges 11 := [(1,0), (1,2), (2,3), (3,5), (3,6), (3,8), (3,9), (3,10), (4,1), (7,3)]

def g10 : Edges 4 := [(1,0), (1,2), (3,1)]

def g11 : Edges 5 := [(1,0), (1,2), (3,1)]

theorem boundg11 : Universal (edge g11) 5 := @Round85.boundg33

def g9p3 : Rule (edge g9) :=
  labelled_rule g9 g11 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @boundg11) (by exact @boundg6) (by decide) (by decide)

def g12 : Edges 3 := [(1,0), (2,1)]

def g13 : Edges 7 := [(0,1), (0,2), (0,4), (0,5), (0,6), (3,0)]

theorem boundg12 : Universal (edge g12) 3 := @Round85.SmallPruned.boundg7

def g14 : Edges 1 := []

theorem boundg14 : Universal (edge g14) 1 := @Round85.SmallPruned.boundg1

def g13p0 : Rule (edge g13) :=
  labelled_rule g13 g14 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg14) (by exact @boundg6) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 11 :=
  by_window ([g13p0] : List (Rule (edge g13))).get 11 1 5 (by decide) (by decide)

def g9p2 : Rule (edge g9) :=
  labelled_rule g9 g12 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 11 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 16 :=
  by_window ([g9p3, g9p2] : List (Rule (edge g9))).get 16 3 5 (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 5 := @Round85.boundg34

theorem boundg7 : Universal (edge g7) 16 :=
  combine_pieces g7 g9 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 5 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 0 := @Round85.SmallPruned.boundg9

def g3p3 : Rule (edge g3) :=
  labelled_rule g3 g7 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 21 :=
  by_window ([g3p7, g3p3] : List (Rule (edge g3))).get 21 10 0 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 2 := @Round85.boundg35

theorem boundg2 : Universal (edge g2) 21 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    21 2 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 1, .inl 2, .inl 3, .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    4 21 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g15 : Edges 10 := [(0,1), (1,2), (2,4), (2,5), (2,7), (2,8), (2,9), (3,0), (6,2)]

def g16 : Edges 12 := [(0,1), (0,5), (0,6), (2,1), (2,3), (3,4), (7,0), (8,2), (9,0), (10,0), (11,0)]

def g17 : Edges 4 := [(0,1), (2,0)]

theorem boundg17 : Universal (edge g17) 4 := @Round84.boundg46

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g17 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg17) (by exact @boundg6) (by decide) (by decide)

def g18 : Edges 2 := [(1,0)]

theorem boundg18 : Universal (edge g18) 2 := @Round85.SmallPruned.boundg5

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g18 g13 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 11 (by exact @boundg18) (by exact @boundg13) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 15 :=
  by_window ([g15p2, g15p1] : List (Rule (edge g15))).get 15 2 5 (by decide) (by decide)

def g19 : Edges 7 := [(1,0), (1,2), (2,3), (6,1)]

def g20 : Edges 5 := [(1,0), (1,2), (2,3), (4,1)]

theorem boundg20 : Universal (edge g20) 5 := @Round84.boundg2

theorem boundg19 : Universal (edge g19) 7 :=
  combine_pieces g19 g20 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg20) (by exact @boundg4) (by decide) (by decide)

def g16p0 : Rule (edge g16) :=
  labelled_rule g16 g1 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg1) (by exact @boundg19) (by decide) (by decide)

def g21 : Edges 10 := [(0,1), (0,4), (0,5), (2,3), (6,0), (7,0), (8,0), (9,0)]

def g22 : Edges 8 := [(0,1), (0,2), (0,3), (4,0), (5,0), (6,0), (7,0)]

def g23 : Edges 2 := [(0,1)]

def g24 : Edges 3 := []

theorem boundg24 : Universal (edge g24) 3 := @Round85.boundg43

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g1 g24 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 13 :=
  by_window ([g22p0] : List (Rule (edge g22))).get 13 4 3 (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 2 := @Round84.SmallPruned.boundg7

theorem boundg21 : Universal (edge g21) 13 :=
  combine_pieces g21 g22 g23 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 2 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g14 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @boundg14) (by exact @boundg21) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 17 :=
  by_window ([g16p0, g16p2] : List (Rule (edge g16))).get 17 1 7 (by decide) (by decide)

def g0p5 : Rule (edge g0) :=
  labelled_rule g0 g15 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 7, .inl 8, .inl 9]).get
    15 17 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g25 : Edges 21 := [(0,1), (0,8), (0,9), (2,3), (4,3), (5,4), (5,6), (6,7), (7,12), (7,13), (7,18), (7,19), (7,20), (10,0), (11,5), (14,7), (15,0), (16,0), (17,0)]

def g26 : Edges 13 := [(0,1), (2,1), (3,2), (3,4), (4,5), (5,7), (5,8), (5,10), (5,11), (5,12), (6,3), (9,5)]

def g27 : Edges 7 := [(0,1), (2,1), (3,2), (3,4), (5,3)]

theorem boundg27 : Universal (edge g27) 7 := @Round84.boundg43

def g26p5 : Rule (edge g26) :=
  labelled_rule g26 g27 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inr (.inl 0), .inr (.inl 1), .inl 6, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    7 5 (by exact @boundg27) (by exact @boundg6) (by decide) (by decide)

def g28 : Edges 11 := [(0,1), (2,1), (3,4), (4,5), (4,6), (4,8), (4,9), (4,10), (7,4)]

def g29 : Edges 8 := [(0,1), (1,2), (1,3), (1,5), (1,6), (1,7), (4,1)]

def g30 : Edges 3 := [(0,1), (2,1)]

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g4 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg4) (by exact @boundg6) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 13 :=
  by_window ([g29p1] : List (Rule (edge g29))).get 13 2 5 (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 4 := @Round85.SmallPruned.boundg18

theorem boundg28 : Universal (edge g28) 13 :=
  combine_pieces g28 g29 g30 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @boundg29) (by exact @boundg30) (by decide) (by decide)

def g26p3 : Rule (edge g26) :=
  labelled_rule g26 g14 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg14) (by exact @boundg28) (by decide) (by decide)

def g31 : Edges 5 := [(0,1), (2,1), (3,2), (4,3)]

theorem boundg31 : Universal (edge g31) 5 := @Round84.boundg32

def g26p4 : Rule (edge g26) :=
  labelled_rule g26 g31 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 11 (by exact @boundg31) (by exact @boundg13) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 18 :=
  by_window ([g26p5, g26p3, g26p4] : List (Rule (edge g26))).get 18 1 5 (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 26 :=
  combine_pieces g25 g22 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inr 10, .inr 11, .inr 12]).get
    13 18 (by exact @boundg22) (by exact @boundg26) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g14 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    1 26 (by exact @boundg14) (by exact @boundg25) (by decide) (by decide)

theorem flip0_bound : Universal (edge g0) 36 :=
  by_window ([g0p0, g0p5, g0p2] : List (Rule (edge g0))).get 36 1 17 (by decide) (by decide)

def g32 : Edges 23 := [(0,9), (0,10), (1,0), (1,2), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (8,14), (8,15), (8,20), (8,21), (8,22), (11,0), (12,2), (13,6), (16,8), (17,0), (18,0), (19,0)]

def g33 : Edges 20 := [(0,1), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,17), (7,18), (7,19), (9,1), (10,5), (13,7)]

def g34 : Edges 16 := [(0,1), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,10), (7,11), (7,13), (7,14), (7,15), (8,1), (9,5), (12,7)]

def g35 : Edges 10 := [(0,1), (1,2), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g36 : Edges 9 := [(0,1), (1,2), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g37 : Edges 8 := [(0,1), (1,2), (3,2), (4,3), (4,5), (6,0), (7,4)]

theorem boundg37 : Universal (edge g37) 9 := @Round84.boundg35

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g8 g37 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg8) (by exact @boundg37) (by decide) (by decide)

def g38 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (5,3)]

theorem boundg38 : Universal (edge g38) 7 := @Round84.SmallPruned.boundg5

def g36p1 : Rule (edge g36) :=
  labelled_rule g36 g4 g38 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inr (.inl 5)]).get
    2 7 (by exact @boundg4) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg39 : Universal (edge g39) 5 := @Round85.SmallPruned.boundg21

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g30 g39 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inr (.inl 4)]).get
    4 5 (by exact @boundg30) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 3 := [(0,1), (2,0)]

def g41 : Edges 5 := [(0,1), (1,2), (2,3), (4,1)]

theorem boundg40 : Universal (edge g40) 3 := @Round85.SmallPruned.boundg4

def g42 : Edges 4 := [(0,1), (1,2), (3,0)]

theorem boundg42 : Universal (edge g42) 4 := @Round84.boundg30

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g8 g42 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg8) (by exact @boundg42) (by decide) (by decide)

def g41p1 : Rule (edge g41) :=
  labelled_rule g41 g4 g23 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1]).get
    2 2 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 6 :=
  by_window ([g41p0, g41p1] : List (Rule (edge g41))).get 6 0 2 (by decide) (by decide)

def g36p4 : Rule (edge g36) :=
  labelled_rule g36 g40 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inl 2]).get
    3 6 (by exact @boundg40) (by exact @boundg41) (by decide) (by decide)

def g43 : Edges 7 := [(0,1), (1,2), (2,3), (4,3), (6,1)]

def g44 : Edges 6 := [(0,1), (1,2), (2,3), (4,3), (5,1)]

def g45 : Edges 5 := [(0,1), (1,2), (3,2), (4,0)]

theorem boundg45 : Universal (edge g45) 5 :=
  PortSmall.certified g45 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([0, 1, 2, 4, 3]).get, ([3, 4, 2, 1, 0]).get] (by decide) (by decide) (by decide)

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g8 g45 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg8) (by exact @boundg45) (by decide) (by decide)

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g4 g30 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1]).get
    2 4 (by exact @boundg4) (by exact @boundg30) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 8 :=
  by_window ([g44p0, g44p1] : List (Rule (edge g44))).get 8 0 4 (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 8 :=
  combine_pieces g43 g44 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5]).get
    8 1 (by exact @boundg44) (by exact @boundg14) (by decide) (by decide)

def g36p5 : Rule (edge g36) :=
  labelled_rule g36 g14 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 8 (by exact @boundg14) (by exact @boundg43) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 10 :=
  by_window ([g36p0, g36p1, g36p2, g36p4, g36p5] : List (Rule (edge g36))).get 10 0 5 (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 10 :=
  combine_pieces g35 g36 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    10 1 (by exact @boundg36) (by exact @boundg14) (by decide) (by decide)

def g34p7 : Rule (edge g34) :=
  labelled_rule g34 g35 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    10 5 (by exact @boundg35) (by exact @boundg6) (by decide) (by decide)

def g46 : Edges 15 := [(0,1), (1,2), (4,3), (4,5), (5,6), (6,9), (6,10), (6,12), (6,13), (6,14), (7,1), (8,4), (11,6)]

def g47 : Edges 4 := [(0,1), (1,2), (3,1)]

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g4 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1]).get
    2 1 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 5 :=
  by_window ([g47p1] : List (Rule (edge g47))).get 5 2 1 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 16 :=
  combine_pieces g46 g9 g47 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 5 (by exact @boundg9) (by exact @boundg47) (by decide) (by decide)

def g34p3 : Rule (edge g34) :=
  labelled_rule g34 g46 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg46) (by exact @boundg8) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 21 :=
  by_window ([g34p7, g34p3] : List (Rule (edge g34))).get 21 10 0 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 21 :=
  combine_pieces g33 g34 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 1, .inr 2, .inr 3, .inl 13, .inl 14, .inl 15]).get
    21 4 (by exact @boundg34) (by exact @boundg1) (by decide) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g33 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    21 2 (by exact @boundg33) (by exact @boundg4) (by decide) (by decide)

def g48 : Edges 10 := [(0,3), (0,4), (1,0), (1,2), (5,0), (6,2), (7,0), (8,0), (9,0)]

def g49 : Edges 12 := [(1,0), (2,1), (2,3), (3,4), (4,6), (4,7), (4,9), (4,10), (4,11), (5,2), (8,4)]

def g50 : Edges 7 := [(0,1), (3,1)]

theorem boundg50 : Universal (edge g50) 7 :=
  combine_pieces g50 g30 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg30) (by exact @boundg1) (by decide) (by decide)

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g50 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 2 (by exact @boundg50) (by exact @boundg4) (by decide) (by decide)

def g51 : Edges 9 := [(0,2), (0,3), (1,0), (4,0), (6,0), (7,0), (8,0)]

def g52 : Edges 8 := [(0,2), (0,3), (1,0), (4,0), (5,0), (6,0), (7,0)]

def g52p0 : Rule (edge g52) :=
  labelled_rule g52 g6 g4 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg6) (by exact @boundg4) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 13 :=
  by_window ([g52p0] : List (Rule (edge g52))).get 13 5 2 (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 13 :=
  combine_pieces g51 g52 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7]).get
    13 1 (by exact @boundg52) (by exact @boundg14) (by decide) (by decide)

def g48p2 : Rule (edge g48) :=
  labelled_rule g48 g51 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg51) (by exact @boundg8) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 15 :=
  by_window ([g48p0, g48p2] : List (Rule (edge g48))).get 15 7 0 (by decide) (by decide)

def g53 : Edges 6 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg53 : Universal (edge g53) 6 := @Round85.SmallPruned.boundg20

def g49p4 : Rule (edge g49) :=
  labelled_rule g49 g53 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 5 (by exact @boundg53) (by exact @boundg6) (by decide) (by decide)

def g54 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg54 : Universal (edge g54) 4 := @Round85.SmallPruned.boundg19

def g49p3 : Rule (edge g49) :=
  labelled_rule g49 g54 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 11 (by exact @boundg54) (by exact @boundg13) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 17 :=
  by_window ([g49p4, g49p3] : List (Rule (edge g49))).get 17 4 5 (by decide) (by decide)

def g32p3 : Rule (edge g32) :=
  labelled_rule g32 g48 g49 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 7, .inl 8, .inl 9, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    15 17 (by exact @boundg48) (by exact @boundg49) (by decide) (by decide)

theorem flip1_bound : Universal (edge g32) 38 :=
  by_window ([g32p0, g32p3] : List (Rule (edge g32))).get 38 15 2 (by decide) (by decide)

def g55 : Edges 23 := [(0,9), (0,10), (1,0), (2,1), (3,2), (3,4), (5,4), (6,5), (6,7), (7,8), (8,14), (8,15), (8,20), (8,21), (8,22), (11,0), (12,2), (13,6), (16,8), (17,0), (18,0), (19,0)]

def g56 : Edges 20 := [(1,0), (2,1), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,17), (7,18), (7,19), (9,1), (10,5), (13,7)]

def g57 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,4), (5,6), (6,7), (7,10), (7,11), (7,13), (7,14), (7,15), (8,1), (9,5), (12,7)]

def g58 : Edges 15 := [(1,0), (2,1), (4,3), (4,5), (5,6), (6,9), (6,10), (6,12), (6,13), (6,14), (7,1), (8,4), (11,6)]

def g59 : Edges 4 := [(1,0), (2,1), (3,1)]

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g4 g14 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1]).get
    2 1 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 5 :=
  by_window ([g59p1] : List (Rule (edge g59))).get 5 2 1 (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 16 :=
  combine_pieces g58 g9 g59 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 5 (by exact @boundg9) (by exact @boundg59) (by decide) (by decide)

def g57p3 : Rule (edge g57) :=
  labelled_rule g57 g58 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg58) (by exact @boundg8) (by decide) (by decide)

def g60 : Edges 10 := [(1,0), (2,1), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g61 : Edges 9 := [(1,0), (2,1), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g62 : Edges 8 := [(1,0), (3,2), (4,3), (4,5), (6,1), (7,4)]

theorem boundg62 : Universal (edge g62) 8 :=
  combine_pieces g62 g12 g39 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inr 4]).get
    3 5 (by exact @boundg12) (by exact @boundg39) (by decide) (by decide)

def g61p2 : Rule (edge g61) :=
  labelled_rule g61 g8 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg8) (by exact @boundg62) (by decide) (by decide)

def g63 : Edges 5 := [(1,0), (2,1), (2,3), (4,1)]

theorem boundg63 : Universal (edge g63) 5 :=
  PortSmall.certified g63 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 3, 4, 0]).get, ([4, 3, 0, 1, 2]).get, ([0, 3, 1, 4, 2]).get, ([0, 3, 2, 4, 1]).get, ([3, 1, 4, 2, 0]).get] (by decide) (by decide) (by decide)

def g61p4 : Rule (edge g61) :=
  labelled_rule g61 g40 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inl 2]).get
    3 5 (by exact @boundg40) (by exact @boundg63) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 11 :=
  by_window ([g61p2, g61p4] : List (Rule (edge g61))).get 11 0 5 (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 11 :=
  combine_pieces g60 g61 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    11 1 (by exact @boundg61) (by exact @boundg14) (by decide) (by decide)

def g57p7 : Rule (edge g57) :=
  labelled_rule g57 g60 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    11 5 (by exact @boundg60) (by exact @boundg6) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 22 :=
  by_window ([g57p3, g57p7] : List (Rule (edge g57))).get 22 11 0 (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 22 :=
  combine_pieces g56 g57 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 1, .inr 2, .inr 3, .inl 13, .inl 14, .inl 15]).get
    22 4 (by exact @boundg57) (by exact @boundg1) (by decide) (by decide)

def g55p0 : Rule (edge g55) :=
  labelled_rule g55 g56 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 2 (by exact @boundg56) (by exact @boundg4) (by decide) (by decide)

def g64 : Edges 14 := [(0,1), (2,1), (3,2), (3,4), (4,5), (5,8), (5,9), (5,11), (5,12), (5,13), (7,3), (10,5)]

theorem boundg64 : Universal (edge g64) 18 :=
  combine_pieces g64 g26 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 1 (by exact @boundg26) (by exact @boundg14) (by decide) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g64 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 11, .inl 12, .inl 13]).get
    18 13 (by exact @boundg64) (by exact @boundg52) (by decide) (by decide)

def g65 : Edges 22 := [(0,8), (0,9), (1,0), (2,1), (3,2), (5,4), (5,6), (6,7), (7,13), (7,14), (7,19), (7,20), (7,21), (10,0), (11,2), (12,5), (15,7), (16,0), (17,0), (18,0)]

def g66 : Edges 11 := [(0,4), (0,5), (1,0), (2,1), (3,2), (6,0), (7,2), (8,0), (9,0), (10,0)]

def g67 : Edges 8 := [(1,0), (2,1), (4,1)]

theorem boundg67 : Universal (edge g67) 8 :=
  combine_pieces g67 g59 g1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg59) (by exact @boundg1) (by decide) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g67 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg67) (by exact @boundg4) (by decide) (by decide)

def g68 : Edges 10 := [(0,4), (1,0), (2,1), (3,2), (5,0), (6,2), (7,0), (8,0), (9,0)]

def g69 : Edges 10 := [(0,1), (0,5), (0,7), (0,8), (0,9), (1,2), (2,3), (2,6), (4,0)]

noncomputable def middle0grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g69) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g69) middle0grade 15 6 7 {2}
    [(1,2,false,0), (0,1,false,0), (5,0,true,0), (7,0,true,0), (8,0,true,0), (9,0,true,0), (3,2,true,0), (6,2,true,0), (4,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g69) (edge g14) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g68p0 : Rule (edge g68) :=
  labelled_rule g68 g67 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg67) (by exact @boundg14) (by decide) (by decide)

def g70 : Edges 3 := [(1,0), (2,0)]

def g71 : Edges 6 := [(0,1), (2,0), (3,0), (4,0), (5,0)]

theorem boundg70 : Universal (edge g70) 4 := @Round84.boundg56

def g71p0 : Rule (edge g71) :=
  labelled_rule g71 g1 g14 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg1) (by exact @boundg14) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 9 :=
  by_window ([g71p0] : List (Rule (edge g71))).get 9 4 1 (by decide) (by decide)

def g68p1 : Rule (edge g68) :=
  labelled_rule g68 g70 g71 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 9 (by exact @boundg70) (by exact @boundg71) (by decide) (by decide)

def g72 : Edges 7 := [(0,2), (1,0), (3,0), (4,0), (5,0), (6,0)]

def g72p0 : Rule (edge g72) :=
  labelled_rule g72 g6 g14 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg6) (by exact @boundg14) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 11 :=
  by_window ([g72p0] : List (Rule (edge g72))).get 11 5 1 (by decide) (by decide)

def g68p2 : Rule (edge g68) :=
  labelled_rule g68 g4 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 11 (by exact @boundg4) (by exact @boundg72) (by decide) (by decide)

def g73 : Edges 9 := [(0,4), (1,0), (2,1), (3,2), (5,2), (6,0), (7,0), (8,0)]

noncomputable def middle1grade : Fin 9 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g73) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g73) middle1grade 13 6 6 {0}
    [(1,0,false,0), (6,0,false,0), (7,0,false,0), (8,0,false,0), (2,1,false,0), (3,2,false,0), (5,2,false,0), (4,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g73) (edge g14) middle1grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g74 : Edges 7 := [(1,0), (2,1), (3,1)]

theorem boundg74 : Universal (edge g74) 7 :=
  combine_pieces g74 g59 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    5 3 (by exact @boundg59) (by exact @boundg24) (by decide) (by decide)

def g73p0 : Rule (edge g73) :=
  labelled_rule g73 g74 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg74) (by exact @boundg14) (by decide) (by decide)

def g75 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

theorem boundg75 : Universal (edge g75) 7 := @Round83Pivots.boundg47

def g73p1 : Rule (edge g73) :=
  labelled_rule g73 g70 g75 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg70) (by exact @boundg75) (by decide) (by decide)

def g76 : Edges 6 := [(0,2), (1,0), (3,0), (4,0), (5,0)]

theorem boundg76 : Universal (edge g76) 9 := @Round83Pivots.boundg46

def g73p2 : Rule (edge g73) :=
  labelled_rule g73 g4 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 9 (by exact @boundg4) (by exact @boundg76) (by decide) (by decide)

def g77 : Edges 8 := [(0,4), (1,0), (2,1), (3,2), (5,2), (6,0), (7,0)]

def g78 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg78 : Universal (edge g78) 6 :=
  combine_pieces g78 g59 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    5 2 (by exact @boundg59) (by exact @boundg4) (by decide) (by decide)

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g78 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg78) (by exact @boundg14) (by decide) (by decide)

def g79 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg79 : Universal (edge g79) 5 := @Round84.boundg51

def g77p1 : Rule (edge g77) :=
  labelled_rule g77 g70 g79 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    4 5 (by exact @boundg70) (by exact @boundg79) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 11 :=
  by_window ([g77p0, g77p1] : List (Rule (edge g77))).get 11 4 1 (by decide) (by decide)

def g73p6 : Rule (edge g73) :=
  labelled_rule g73 g8 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg8) (by exact @boundg77) (by decide) (by decide)

def g80 : Edges 8 := [(1,0), (2,1), (3,2), (4,2), (5,0), (6,0), (7,0)]

def g81 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg81 : Universal (edge g81) 6 := @Round83Pivots.boundg51

def g80p1 : Rule (edge g80) :=
  labelled_rule g80 g70 g81 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 6 (by exact @boundg70) (by exact @boundg81) (by decide) (by decide)

def g82 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg82 : Universal (edge g82) 8 := @Round83Pivots.boundg50

def g80p2 : Rule (edge g80) :=
  labelled_rule g80 g4 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 8 (by exact @boundg4) (by exact @boundg82) (by decide) (by decide)

def g83 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (5,0), (6,0)]

def g83p0 : Rule (edge g83) :=
  labelled_rule g83 g78 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg78) (by exact @boundg8) (by decide) (by decide)

def g83p1 : Rule (edge g83) :=
  labelled_rule g83 g70 g70 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @boundg70) (by exact @boundg70) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 10 :=
  by_window ([g83p0, g83p1] : List (Rule (edge g83))).get 10 4 0 (by decide) (by decide)

def g80p5 : Rule (edge g80) :=
  labelled_rule g80 g8 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg8) (by exact @boundg83) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 12 :=
  by_window ([g80p1, g80p2, g80p5] : List (Rule (edge g80))).get 12 0 6 (by decide) (by decide)

def g73p4 : Rule (edge g73) :=
  labelled_rule g73 g80 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg80) (by exact @boundg8) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 13 :=
  ScoreSeed.by_scores ([g73p0, g73p1, g73p2, g73p6, g73p4] : List (Rule (edge g73))).get 13 6 6 (by decide) middle1

def g68p5 : Rule (edge g68) :=
  labelled_rule g68 g8 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg8) (by exact @boundg73) (by decide) (by decide)

def g84 : Edges 9 := [(1,0), (2,1), (3,2), (4,0), (5,2), (6,0), (7,0), (8,0)]

def g85 : Edges 9 := [(0,1), (0,4), (0,6), (0,7), (0,8), (1,2), (2,3), (2,5)]

noncomputable def middle2grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g85) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g85) middle2grade 14 6 7 {2}
    [(1,2,false,0), (0,1,false,0), (4,0,true,0), (6,0,true,0), (7,0,true,0), (8,0,true,0), (3,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g85) (edge g14) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g67 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg67) (by exact @boundg8) (by decide) (by decide)

def g84p1 : Rule (edge g84) :=
  labelled_rule g84 g70 g82 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 8 (by exact @boundg70) (by exact @boundg82) (by decide) (by decide)

def g86 : Edges 6 := [(1,0), (2,0), (3,0), (4,0), (5,0)]

def g86p0 : Rule (edge g86) :=
  labelled_rule g86 g6 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg6) (by exact @boundg8) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 10 :=
  by_window ([g86p0] : List (Rule (edge g86))).get 10 5 0 (by decide) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g4 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 10 (by exact @boundg4) (by exact @boundg86) (by decide) (by decide)

def g84p4 : Rule (edge g84) :=
  labelled_rule g84 g8 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg8) (by exact @boundg80) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 14 :=
  ScoreSeed.by_scores ([g84p0, g84p1, g84p2, g84p4] : List (Rule (edge g84))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g84) (E:=edge g85) (by decide) middle2 (by decide))

def g68p4 : Rule (edge g68) :=
  labelled_rule g68 g84 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg84) (by exact @boundg8) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 15 :=
  ScoreSeed.by_scores ([g68p0, g68p1, g68p2, g68p5, g68p4] : List (Rule (edge g68))).get 15 7 8 (by decide) (PortOrder.turn_middle (D:=edge g68) (E:=edge g69) (by decide) middle0 (by decide))

def g66p4 : Rule (edge g66) :=
  labelled_rule g66 g68 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg68) (by exact @boundg8) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 17 :=
  by_window ([g66p0, g66p4] : List (Rule (edge g66))).get 17 8 0 (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 27 :=
  combine_pieces g65 g66 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 4, .inr 5, .inr 6, .inr 7, .inl 8, .inl 9, .inl 10, .inr 8, .inr 9, .inr 10]).get
    17 16 (by exact @boundg66) (by exact @boundg9) (by decide) (by decide)

def g55p4 : Rule (edge g55) :=
  labelled_rule g55 g65 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20, .inl 21]).get
    27 0 (by exact @boundg65) (by exact @boundg8) (by decide) (by decide)

theorem flip2_bound : Universal (edge g55) 36 :=
  by_window ([g55p0, g55p2, g55p4] : List (Rule (edge g55))).get 36 18 0 (by decide) (by decide)

def g87 : Edges 23 := [(0,9), (0,10), (1,0), (2,1), (2,3), (3,4), (4,5), (6,5), (6,7), (7,8), (8,14), (8,15), (8,20), (8,21), (8,22), (11,0), (12,2), (13,6), (16,8), (17,0), (18,0), (19,0)]

def g88 : Edges 20 := [(1,0), (1,2), (2,3), (3,4), (5,4), (5,6), (6,7), (7,11), (7,12), (7,17), (7,18), (7,19), (9,1), (10,5), (13,7)]

def g89 : Edges 16 := [(1,0), (1,2), (2,3), (3,4), (5,4), (5,6), (6,7), (7,10), (7,11), (7,13), (7,14), (7,15), (8,1), (9,5), (12,7)]

def g90 : Edges 15 := [(1,0), (1,2), (2,3), (4,5), (5,6), (6,9), (6,10), (6,12), (6,13), (6,14), (7,1), (8,4), (11,6)]

theorem boundg90 : Universal (edge g90) 15 :=
  combine_pieces g90 g15 g20 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inr 4, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 5 (by exact @boundg15) (by exact @boundg20) (by decide) (by decide)

def g89p4 : Rule (edge g89) :=
  labelled_rule g89 g90 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @boundg90) (by exact @boundg8) (by decide) (by decide)

def g91 : Edges 10 := [(1,0), (1,2), (2,3), (3,4), (5,4), (5,6), (7,1), (8,5)]

def g92 : Edges 9 := [(1,0), (1,2), (2,3), (3,4), (5,4), (5,6), (7,1), (8,5)]

def g93 : Edges 7 := [(1,2), (2,3), (4,3), (4,5), (6,4)]

def g94 : Edges 6 := [(0,1), (1,2), (3,2), (3,4), (5,3)]

noncomputable def middle3grade : Fin 6 → ℕ := ([0, 0, 0, 3, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g94) 7 2 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g94) middle3grade 7 2 3 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,false,0), (5,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g94) (edge g14) middle3grade {3} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g95 : Edges 5 := [(0,1), (2,1), (2,3), (4,2)]

theorem boundg95 : Universal (edge g95) 5 :=
  PortSmall.certified g95 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 3, 4, 2]).get, ([2, 3, 1, 4, 0]).get, ([0, 1, 4, 2, 3]).get, ([0, 2, 1, 3, 4]).get, ([3, 4, 2, 0, 1]).get] (by decide) (by decide) (by decide)

def g94p0 : Rule (edge g94) :=
  labelled_rule g94 g8 g95 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg8) (by exact @boundg95) (by decide) (by decide)

def g96 : Edges 5 := [(0,1), (2,3), (4,2)]

theorem boundg96 : Universal (edge g96) 5 :=
  combine_pieces g96 g23 g40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @boundg23) (by exact @boundg40) (by decide) (by decide)

def g94p2 : Rule (edge g94) :=
  labelled_rule g94 g96 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg96) (by exact @boundg8) (by decide) (by decide)

def g97 : Edges 4 := [(0,1), (1,2)]

def g98 : Edges 3 := [(0,1), (1,2)]

theorem boundg98 : Universal (edge g98) 3 := @Round84.SmallPruned.boundg16

theorem boundg97 : Universal (edge g97) 4 :=
  combine_pieces g97 g98 g14 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg98) (by exact @boundg14) (by decide) (by decide)

def g94p3 : Rule (edge g94) :=
  labelled_rule g94 g14 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg14) (by exact @boundg97) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 7 :=
  ScoreSeed.by_scores ([g94p0, g94p2, g94p3] : List (Rule (edge g94))).get 7 2 3 (by decide) middle3

theorem boundg93 : Universal (edge g93) 7 :=
  combine_pieces g93 g94 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg94) (by exact @boundg14) (by decide) (by decide)

def g92p1 : Rule (edge g92) :=
  labelled_rule g92 g14 g93 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg14) (by exact @boundg93) (by decide) (by decide)

def g92p2 : Rule (edge g92) :=
  labelled_rule g92 g12 g95 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @boundg12) (by exact @boundg95) (by decide) (by decide)

def g99 : Edges 8 := [(1,0), (1,2), (2,3), (3,4), (5,4), (5,6), (7,1)]

def g100 : Edges 6 := [(1,2), (2,3), (4,3), (4,5)]

def g101 : Edges 5 := [(0,1), (1,2), (3,2), (3,4)]

theorem boundg101 : Universal (edge g101) 5 :=
  PortSmall.certified g101 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 3, 4, 0, 1]).get, ([0, 1, 3, 2, 4]).get, ([2, 0, 1, 3, 4]).get, ([3, 4, 2, 0, 1]).get, ([0, 2, 4, 3, 1]).get, ([1, 2, 0, 3, 4]).get, ([4, 0, 3, 1, 2]).get] (by decide) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 6 :=
  combine_pieces g100 g14 g101 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    1 5 (by exact @boundg14) (by exact @boundg101) (by decide) (by decide)

def g99p1 : Rule (edge g99) :=
  labelled_rule g99 g14 g100 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg14) (by exact @boundg100) (by decide) (by decide)

def g102 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg102 : Universal (edge g102) 4 :=
  PortSmall.certified g102 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([2, 3, 0, 1]).get, ([0, 2, 1, 3]).get, ([1, 3, 2, 0]).get, ([2, 0, 3, 1]).get, ([3, 1, 0, 2]).get] (by decide) (by decide) (by decide)

def g99p2 : Rule (edge g99) :=
  labelled_rule g99 g12 g102 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2]).get
    3 4 (by exact @boundg12) (by exact @boundg102) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 9 :=
  by_window ([g99p1, g99p2] : List (Rule (edge g99))).get 9 1 4 (by decide) (by decide)

def g92p8 : Rule (edge g92) :=
  labelled_rule g92 g8 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ())]).get
    0 9 (by exact @boundg8) (by exact @boundg99) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 10 :=
  by_window ([g92p1, g92p2, g92p8] : List (Rule (edge g92))).get 10 0 5 (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 10 :=
  combine_pieces g91 g92 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    10 1 (by exact @boundg92) (by exact @boundg14) (by decide) (by decide)

def g89p7 : Rule (edge g89) :=
  labelled_rule g89 g91 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    10 5 (by exact @boundg91) (by exact @boundg6) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 20 :=
  by_window ([g89p4, g89p7] : List (Rule (edge g89))).get 20 10 0 (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 20 :=
  combine_pieces g88 g89 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 1, .inr 2, .inr 3, .inl 13, .inl 14, .inl 15]).get
    20 4 (by exact @boundg89) (by exact @boundg1) (by decide) (by decide)

def g87p0 : Rule (edge g87) :=
  labelled_rule g87 g88 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    20 2 (by exact @boundg88) (by exact @boundg4) (by decide) (by decide)

def g103 : Edges 11 := [(0,4), (0,5), (1,0), (2,1), (2,3), (6,0), (7,2), (8,0), (9,0), (10,0)]

def g104 : Edges 8 := [(1,0), (1,2), (4,1)]

theorem boundg104 : Universal (edge g104) 8 :=
  combine_pieces g104 g10 g1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg10) (by exact @boundg1) (by decide) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g104 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg104) (by exact @boundg4) (by decide) (by decide)

def g105 : Edges 10 := [(0,4), (1,0), (2,1), (2,3), (5,0), (6,2), (7,0), (8,0), (9,0)]

noncomputable def middle4grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g105) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g105) middle4grade 15 7 8 {0}
    [(1,0,false,0), (5,0,false,0), (7,0,false,0), (8,0,false,0), (9,0,false,0), (2,1,false,0), (3,2,true,0), (6,2,false,0), (4,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g105) (edge g14) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g105p0 : Rule (edge g105) :=
  labelled_rule g105 g104 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg104) (by exact @boundg14) (by decide) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g40 g71 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 9 (by exact @boundg40) (by exact @boundg71) (by decide) (by decide)

def g106 : Edges 8 := [(0,3), (1,0), (4,0), (5,0), (6,0), (7,0)]

theorem boundg106 : Universal (edge g106) 11 :=
  combine_pieces g106 g72 g14 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg72) (by exact @boundg14) (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g14 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @boundg14) (by exact @boundg106) (by decide) (by decide)

def g107 : Edges 9 := [(1,0), (2,1), (2,3), (4,0), (5,2), (6,0), (7,0), (8,0)]

noncomputable def middle5grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g107) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g107) middle5grade 14 6 7 {2}
    [(1,2,true,0), (0,1,true,0), (4,0,false,0), (6,0,false,0), (7,0,false,0), (8,0,false,0), (3,2,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g107) (edge g14) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g104 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg104) (by exact @boundg8) (by decide) (by decide)

def g107p1 : Rule (edge g107) :=
  labelled_rule g107 g40 g82 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 8 (by exact @boundg40) (by exact @boundg82) (by decide) (by decide)

def g108 : Edges 7 := [(1,0), (3,0), (4,0), (5,0), (6,0)]

theorem boundg108 : Universal (edge g108) 10 :=
  combine_pieces g108 g86 g14 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 1 (by exact @boundg86) (by exact @boundg14) (by decide) (by decide)

def g107p2 : Rule (edge g107) :=
  labelled_rule g107 g14 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 10 (by exact @boundg14) (by exact @boundg108) (by decide) (by decide)

def g109 : Edges 8 := [(1,0), (2,1), (2,3), (4,2), (5,0), (6,0), (7,0)]

def g109p1 : Rule (edge g109) :=
  labelled_rule g109 g40 g81 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg40) (by exact @boundg81) (by decide) (by decide)

def g110 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,0), (6,0)]

def g110p1 : Rule (edge g110) :=
  labelled_rule g110 g40 g70 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2)]).get
    3 4 (by exact @boundg40) (by exact @boundg70) (by decide) (by decide)

def g111 : Edges 5 := [(1,0), (3,0), (4,0)]

theorem boundg111 : Universal (edge g111) 6 :=
  combine_pieces g111 g81 g14 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3]).get
    6 1 (by exact @boundg81) (by exact @boundg14) (by decide) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g14 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 6 (by exact @boundg14) (by exact @boundg111) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 9 :=
  by_window ([g110p1, g110p2] : List (Rule (edge g110))).get 9 1 4 (by decide) (by decide)

def g109p5 : Rule (edge g109) :=
  labelled_rule g109 g8 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg8) (by exact @boundg110) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 12 :=
  by_window ([g109p1, g109p5] : List (Rule (edge g109))).get 12 0 6 (by decide) (by decide)

def g107p4 : Rule (edge g107) :=
  labelled_rule g107 g8 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg8) (by exact @boundg109) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 14 :=
  ScoreSeed.by_scores ([g107p0, g107p1, g107p2, g107p4] : List (Rule (edge g107))).get 14 6 7 (by decide) middle5

def g105p4 : Rule (edge g105) :=
  labelled_rule g105 g107 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg107) (by exact @boundg8) (by decide) (by decide)

def g112 : Edges 9 := [(0,4), (1,0), (2,1), (2,3), (5,2), (6,0), (7,0), (8,0)]

noncomputable def middle6grade : Fin 9 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g112) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g112) middle6grade 13 6 6 {0}
    [(4,0,true,0), (1,0,false,0), (6,0,false,0), (7,0,false,0), (2,1,false,0), (3,2,true,0), (8,0,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g112) (edge g14) middle6grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113 : Edges 7 := [(1,0), (1,2), (3,1)]

theorem boundg113 : Universal (edge g113) 7 :=
  combine_pieces g113 g10 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    5 3 (by exact @boundg10) (by exact @boundg24) (by decide) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g113 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg113) (by exact @boundg14) (by decide) (by decide)

def g112p1 : Rule (edge g112) :=
  labelled_rule g112 g40 g75 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg40) (by exact @boundg75) (by decide) (by decide)

def g114 : Edges 8 := [(0,4), (1,0), (2,1), (2,3), (5,2), (6,0), (7,0)]

def g114p1 : Rule (edge g114) :=
  labelled_rule g114 g40 g79 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 5 (by exact @boundg40) (by exact @boundg79) (by decide) (by decide)

def g115 : Edges 6 := [(0,3), (1,0), (4,0), (5,0)]

def g116 : Edges 5 := [(0,2), (1,0), (3,0), (4,0)]

theorem boundg116 : Universal (edge g116) 7 := @Round83Pivots.boundg57

theorem boundg115 : Universal (edge g115) 7 :=
  combine_pieces g115 g116 g14 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    7 1 (by exact @boundg116) (by exact @boundg14) (by decide) (by decide)

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g14 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @boundg14) (by exact @boundg115) (by decide) (by decide)

def g117 : Edges 7 := [(0,4), (1,0), (2,1), (2,3), (5,2), (6,0)]

def g117p1 : Rule (edge g117) :=
  labelled_rule g117 g40 g40 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inl 2, .inr (.inl 2)]).get
    3 3 (by exact @boundg40) (by exact @boundg40) (by decide) (by decide)

def g118 : Edges 5 := [(0,3), (1,0), (4,0)]

def g119 : Edges 4 := [(0,2), (1,0), (3,0)]

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g4 g14 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1]).get
    2 1 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 5 :=
  by_window ([g119p0] : List (Rule (edge g119))).get 5 2 1 (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 5 :=
  combine_pieces g118 g119 g14 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3]).get
    5 1 (by exact @boundg119) (by exact @boundg14) (by decide) (by decide)

def g117p2 : Rule (edge g117) :=
  labelled_rule g117 g14 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg14) (by exact @boundg118) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 8 :=
  by_window ([g117p1, g117p2] : List (Rule (edge g117))).get 8 1 3 (by decide) (by decide)

def g114p6 : Rule (edge g114) :=
  labelled_rule g114 g8 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 8 (by exact @boundg8) (by exact @boundg117) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 10 :=
  by_window ([g114p1, g114p2, g114p6] : List (Rule (edge g114))).get 10 0 5 (by decide) (by decide)

def g112p6 : Rule (edge g112) :=
  labelled_rule g112 g8 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg8) (by exact @boundg114) (by decide) (by decide)

def g120 : Edges 8 := [(0,3), (1,0), (2,1), (4,2), (5,0), (6,0), (7,0)]

def g121 : Edges 6 := [(1,0), (2,1)]

theorem boundg121 : Universal (edge g121) 6 :=
  combine_pieces g121 g12 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2]).get
    3 3 (by exact @boundg12) (by exact @boundg24) (by decide) (by decide)

def g120p0 : Rule (edge g120) :=
  labelled_rule g120 g121 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg121) (by exact @boundg14) (by decide) (by decide)

def g122 : Edges 7 := [(1,0), (2,1), (3,2), (4,0), (5,0), (6,0)]

def g122p0 : Rule (edge g122) :=
  labelled_rule g122 g121 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg121) (by exact @boundg8) (by decide) (by decide)

def g122p1 : Rule (edge g122) :=
  labelled_rule g122 g18 g81 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 6 (by exact @boundg18) (by exact @boundg81) (by decide) (by decide)

def g123 : Edges 6 := [(1,0), (2,1), (3,2), (4,0), (5,0)]

def g124 : Edges 5 := [(1,0), (2,1), (3,2), (4,0)]

theorem boundg124 : Universal (edge g124) 5 := @Round84.boundg55

def g123p4 : Rule (edge g123) :=
  labelled_rule g123 g8 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg8) (by exact @boundg124) (by decide) (by decide)

def g123p1 : Rule (edge g123) :=
  labelled_rule g123 g18 g70 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg18) (by exact @boundg70) (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 8 :=
  by_window ([g123p4, g123p1] : List (Rule (edge g123))).get 8 0 4 (by decide) (by decide)

def g122p4 : Rule (edge g122) :=
  labelled_rule g122 g8 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg8) (by exact @boundg123) (by decide) (by decide)

noncomputable def a0roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 3 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g122) :=
  PortOrder.labelled g122 (PortOrder.four 2 0 3 0) (PortOrder.four 2 0 3 0) (PortOrder.four 5 0 3 0)
    (PortOrder.forests g18 g8 g24 g8) (PortOrder.four_bounds g18 g8 g24 g8 (by exact @boundg18) (by exact @boundg8) (by exact @boundg24) (by exact @boundg8))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g122.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g8 g24 g8) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 11 :=
  PortOrder.by_crossing ([g122p0, g122p1, g122p4] : List (Rule (edge g122))).get ([a0] : List (PortOrder.Rule (edge g122))).get 11 5 (by decide) (by decide) (by decide)

def g120p3 : Rule (edge g120) :=
  labelled_rule g120 g122 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 0 (by exact @boundg122) (by exact @boundg8) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 12 :=
  by_window ([g120p0, g120p3] : List (Rule (edge g120))).get 12 6 0 (by decide) (by decide)

def g112p3 : Rule (edge g112) :=
  labelled_rule g112 g120 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg120) (by exact @boundg8) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 13 :=
  ScoreSeed.by_scores ([g112p0, g112p1, g112p6, g112p3] : List (Rule (edge g112))).get 13 6 6 (by decide) middle6

def g105p5 : Rule (edge g105) :=
  labelled_rule g105 g8 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg8) (by exact @boundg112) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 15 :=
  ScoreSeed.by_scores ([g105p0, g105p1, g105p2, g105p4, g105p5] : List (Rule (edge g105))).get 15 7 8 (by decide) middle4

def g103p4 : Rule (edge g103) :=
  labelled_rule g103 g105 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg105) (by exact @boundg8) (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 17 :=
  by_window ([g103p0, g103p4] : List (Rule (edge g103))).get 17 8 0 (by decide) (by decide)

def g87p4 : Rule (edge g87) :=
  labelled_rule g87 g103 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 8, .inl 9, .inl 10, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    17 16 (by exact @boundg103) (by exact @boundg9) (by decide) (by decide)

def g125 : Edges 22 := [(0,8), (0,9), (1,0), (2,1), (2,3), (3,4), (5,6), (6,7), (7,13), (7,14), (7,19), (7,20), (7,21), (10,0), (11,2), (12,5), (15,7), (16,0), (17,0), (18,0)]

def g126 : Edges 12 := [(0,5), (0,6), (1,0), (2,1), (2,3), (3,4), (7,0), (8,2), (9,0), (10,0), (11,0)]

def g127 : Edges 9 := [(1,0), (1,2), (2,3), (5,1)]

theorem boundg127 : Universal (edge g127) 9 :=
  combine_pieces g127 g20 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg20) (by exact @boundg1) (by decide) (by decide)

def g126p0 : Rule (edge g126) :=
  labelled_rule g126 g127 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 2 (by exact @boundg127) (by exact @boundg4) (by decide) (by decide)

def g128 : Edges 11 := [(0,5), (1,0), (2,1), (2,3), (3,4), (6,0), (7,2), (8,0), (9,0), (10,0)]

noncomputable def middle7grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g128) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g128) middle7grade 16 7 8 {0}
    [(1,0,false,0), (6,0,false,0), (8,0,false,0), (9,0,false,0), (10,0,false,0), (2,1,false,0), (3,2,true,0), (4,3,true,0), (7,2,false,0), (5,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g128) (edge g14) middle7grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g128p0 : Rule (edge g128) :=
  labelled_rule g128 g127 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg127) (by exact @boundg14) (by decide) (by decide)

def g129 : Edges 9 := [(0,4), (1,0), (2,3), (5,0), (6,0), (7,0), (8,0)]

theorem boundg129 : Universal (edge g129) 11 :=
  combine_pieces g129 g72 g23 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @boundg72) (by exact @boundg23) (by decide) (by decide)

def g128p2 : Rule (edge g128) :=
  labelled_rule g128 g14 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @boundg14) (by exact @boundg129) (by decide) (by decide)

def g128p1 : Rule (edge g128) :=
  labelled_rule g128 g42 g71 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 9 (by exact @boundg42) (by exact @boundg71) (by decide) (by decide)

def g128p4 : Rule (edge g128) :=
  labelled_rule g128 g105 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg105) (by exact @boundg8) (by decide) (by decide)

def g130 : Edges 10 := [(0,5), (1,0), (2,1), (2,3), (3,4), (6,2), (7,0), (8,0), (9,0)]

noncomputable def middle8grade : Fin 10 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g130) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g130) middle8grade 13 5 6 {3}
    [(2,3,false,0), (1,2,true,0), (0,1,true,0), (7,0,false,0), (8,0,false,0), (9,0,false,0), (4,3,true,0), (6,2,false,0), (5,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g130) (edge g14) middle8grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g131 : Edges 8 := [(1,0), (1,2), (2,3), (4,1)]

theorem boundg131 : Universal (edge g131) 8 :=
  combine_pieces g131 g20 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    5 3 (by exact @boundg20) (by exact @boundg24) (by decide) (by decide)

def g130p0 : Rule (edge g130) :=
  labelled_rule g130 g131 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg131) (by exact @boundg14) (by decide) (by decide)

def g132 : Edges 8 := [(0,4), (1,0), (2,3), (5,0), (6,0), (7,0)]

theorem boundg132 : Universal (edge g132) 9 := @Round83Pivots.boundg45

def g130p2 : Rule (edge g130) :=
  labelled_rule g130 g14 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @boundg14) (by exact @boundg132) (by decide) (by decide)

def g130p1 : Rule (edge g130) :=
  labelled_rule g130 g42 g75 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg42) (by exact @boundg75) (by decide) (by decide)

def g133 : Edges 9 := [(1,0), (2,1), (2,3), (3,4), (5,2), (6,0), (7,0), (8,0)]

def g134 : Edges 7 := [(1,0), (2,3), (4,0), (5,0), (6,0)]

theorem boundg134 : Universal (edge g134) 8 := @Round83Pivots.boundg49

def g133p2 : Rule (edge g133) :=
  labelled_rule g133 g14 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg14) (by exact @boundg134) (by decide) (by decide)

def g133p1 : Rule (edge g133) :=
  labelled_rule g133 g42 g81 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 6 (by exact @boundg42) (by exact @boundg81) (by decide) (by decide)

def g135 : Edges 8 := [(1,0), (2,1), (2,3), (3,4), (5,2), (6,0), (7,0)]

theorem boundg135 : Universal (edge g135) 10 := @Round83Pivots.boundg52

def g133p6 : Rule (edge g133) :=
  labelled_rule g133 g8 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg8) (by exact @boundg135) (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 12 :=
  by_window ([g133p2, g133p1, g133p6] : List (Rule (edge g133))).get 12 0 6 (by decide) (by decide)

def g130p5 : Rule (edge g130) :=
  labelled_rule g130 g133 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg133) (by exact @boundg8) (by decide) (by decide)

def g136 : Edges 9 := [(0,5), (1,0), (2,1), (2,3), (3,4), (6,2), (7,0), (8,0)]

theorem boundg136 : Universal (edge g136) 11 := @Round83Pivots.boundg55

def g130p7 : Rule (edge g130) :=
  labelled_rule g130 g8 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg8) (by exact @boundg136) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 13 :=
  ScoreSeed.by_scores ([g130p0, g130p2, g130p1, g130p5, g130p7] : List (Rule (edge g130))).get 13 5 6 (by decide) middle8

def g128p6 : Rule (edge g128) :=
  labelled_rule g128 g8 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg8) (by exact @boundg130) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 16 :=
  ScoreSeed.by_scores ([g128p0, g128p2, g128p1, g128p4, g128p6] : List (Rule (edge g128))).get 16 7 8 (by decide) middle7

def g126p5 : Rule (edge g126) :=
  labelled_rule g126 g128 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg128) (by exact @boundg8) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 18 :=
  by_window ([g126p0, g126p5] : List (Rule (edge g126))).get 18 9 0 (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 27 :=
  combine_pieces g125 g126 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7, .inl 8, .inr 3, .inr 4, .inr 5, .inr 6, .inl 9, .inl 10, .inl 11, .inr 7, .inr 8, .inr 9]).get
    18 15 (by exact @boundg126) (by exact @boundg15) (by decide) (by decide)

def g87p5 : Rule (edge g87) :=
  labelled_rule g87 g125 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20, .inl 21]).get
    27 0 (by exact @boundg125) (by exact @boundg8) (by decide) (by decide)

theorem flip4_bound : Universal (edge g87) 36 :=
  by_window ([g87p0, g87p4, g87p5] : List (Rule (edge g87))).get 36 17 0 (by decide) (by decide)

def g137 : Edges 23 := [(0,9), (0,10), (1,0), (2,1), (2,3), (3,4), (5,4), (5,6), (6,7), (7,8), (8,14), (8,15), (8,20), (8,21), (8,22), (11,0), (12,2), (13,6), (16,8), (17,0), (18,0), (19,0)]

def g138 : Edges 20 := [(1,0), (1,2), (2,3), (4,3), (4,5), (5,6), (6,7), (7,11), (7,12), (7,17), (7,18), (7,19), (9,1), (10,5), (13,7)]

def g139 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (4,5), (5,6), (6,7), (7,10), (7,11), (7,13), (7,14), (7,15), (8,1), (9,5), (12,7)]

def g140 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (4,5), (5,6), (7,1), (8,5)]

def g141 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (4,5), (5,6), (7,1), (8,5)]

def g142 : Edges 5 := [(1,0), (1,2), (2,3), (4,2)]

theorem boundg142 : Universal (edge g142) 5 :=
  PortSmall.certified g142 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 4, 2]).get, ([4, 3, 0, 1, 2]).get, ([1, 0, 2, 3, 4]).get, ([0, 3, 4, 1, 2]).get, ([4, 1, 2, 3, 0]).get] (by decide) (by decide) (by decide)

def g141p2 : Rule (edge g141) :=
  labelled_rule g141 g12 g142 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @boundg12) (by exact @boundg142) (by decide) (by decide)

def g143 : Edges 8 := [(1,0), (1,2), (2,3), (4,5), (6,1), (7,4)]

theorem boundg143 : Universal (edge g143) 8 :=
  combine_pieces g143 g20 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inr 2]).get
    5 3 (by exact @boundg20) (by exact @boundg40) (by decide) (by decide)

def g141p4 : Rule (edge g141) :=
  labelled_rule g141 g8 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg8) (by exact @boundg143) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 11 :=
  by_window ([g141p2, g141p4] : List (Rule (edge g141))).get 11 0 5 (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 11 :=
  combine_pieces g140 g141 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    11 1 (by exact @boundg141) (by exact @boundg14) (by decide) (by decide)

def g139p7 : Rule (edge g139) :=
  labelled_rule g139 g140 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    11 5 (by exact @boundg140) (by exact @boundg6) (by decide) (by decide)

def g144 : Edges 15 := [(1,0), (1,2), (3,4), (4,5), (5,6), (6,9), (6,10), (6,12), (6,13), (6,14), (7,1), (8,4), (11,6)]

def g145 : Edges 11 := [(0,1), (1,2), (2,3), (3,5), (3,6), (3,8), (3,9), (3,10), (4,1), (7,3)]

def g146 : Edges 5 := [(0,1), (1,2), (3,1)]

theorem boundg146 : Universal (edge g146) 5 :=
  combine_pieces g146 g47 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg47) (by exact @boundg14) (by decide) (by decide)

def g145p3 : Rule (edge g145) :=
  labelled_rule g145 g146 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @boundg146) (by exact @boundg6) (by decide) (by decide)

def g145p2 : Rule (edge g145) :=
  labelled_rule g145 g30 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 11 (by exact @boundg30) (by exact @boundg13) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 17 :=
  by_window ([g145p3, g145p2] : List (Rule (edge g145))).get 17 4 5 (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 17 :=
  combine_pieces g144 g145 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 5 (by exact @boundg145) (by exact @boundg10) (by decide) (by decide)

def g139p3 : Rule (edge g139) :=
  labelled_rule g139 g144 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg144) (by exact @boundg8) (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 22 :=
  by_window ([g139p7, g139p3] : List (Rule (edge g139))).get 22 11 0 (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 22 :=
  combine_pieces g138 g139 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 1, .inr 2, .inr 3, .inl 13, .inl 14, .inl 15]).get
    22 4 (by exact @boundg139) (by exact @boundg1) (by decide) (by decide)

def g137p0 : Rule (edge g137) :=
  labelled_rule g137 g138 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 2 (by exact @boundg138) (by exact @boundg4) (by decide) (by decide)

def g147 : Edges 14 := [(0,6), (0,7), (1,0), (2,1), (2,3), (3,4), (5,4), (8,0), (9,2), (11,0), (12,0), (13,0)]

def g148 : Edges 13 := [(0,6), (0,7), (1,0), (2,1), (2,3), (3,4), (5,4), (8,0), (9,2), (10,0), (11,0), (12,0)]

def g149 : Edges 13 := [(0,1), (0,8), (0,10), (0,11), (0,12), (1,2), (2,9), (3,2), (4,3), (4,5), (6,0), (7,0)]

noncomputable def middle9grade : Fin 13 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g149) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g149) middle9grade 19 8 9 {0}
    [(1,0,true,0), (8,0,true,0), (10,0,true,0), (11,0,true,0), (2,1,true,0), (3,2,false,0), (4,3,false,0), (5,4,true,0), (12,0,true,0), (9,2,true,0), (6,0,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g149) (edge g14) middle9grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g150 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (6,1)]

def g151 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,1)]

def g152 : Edges 4 := [(1,2), (3,2)]

theorem boundg152 : Universal (edge g152) 4 := @Round85.SmallPruned.boundg17

def g151p1 : Rule (edge g151) :=
  labelled_rule g151 g14 g152 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg14) (by exact @boundg152) (by decide) (by decide)

def g151p2 : Rule (edge g151) :=
  labelled_rule g151 g12 g18 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2]).get
    3 2 (by exact @boundg12) (by exact @boundg18) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 7 :=
  by_window ([g151p1, g151p2] : List (Rule (edge g151))).get 7 1 2 (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 10 :=
  combine_pieces g150 g151 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg151) (by exact @boundg1) (by decide) (by decide)

def g148p0 : Rule (edge g148) :=
  labelled_rule g148 g150 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 2 (by exact @boundg150) (by exact @boundg4) (by decide) (by decide)

def g153 : Edges 11 := [(0,5), (0,6), (1,0), (2,3), (4,3), (7,0), (8,0), (9,0), (10,0)]

theorem boundg153 : Universal (edge g153) 13 :=
  combine_pieces g153 g52 g30 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @boundg52) (by exact @boundg30) (by decide) (by decide)

def g148p2 : Rule (edge g148) :=
  labelled_rule g148 g14 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg14) (by exact @boundg153) (by decide) (by decide)

def g154 : Edges 7 := [(0,1), (0,2), (3,0), (4,0), (5,0), (6,0)]

def g154p0 : Rule (edge g154) :=
  labelled_rule g154 g1 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg1) (by exact @boundg4) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 11 :=
  by_window ([g154p0] : List (Rule (edge g154))).get 11 4 2 (by decide) (by decide)

def g148p1 : Rule (edge g148) :=
  labelled_rule g148 g45 g154 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 11 (by exact @boundg45) (by exact @boundg154) (by decide) (by decide)

def g155 : Edges 12 := [(0,5), (0,6), (1,0), (2,1), (2,3), (7,0), (8,2), (9,0), (10,0), (11,0)]

theorem boundg155 : Universal (edge g155) 17 :=
  combine_pieces g155 g103 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @boundg103) (by exact @boundg14) (by decide) (by decide)

def g148p4 : Rule (edge g148) :=
  labelled_rule g148 g155 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg155) (by exact @boundg8) (by decide) (by decide)

def g148p5 : Rule (edge g148) :=
  labelled_rule g148 g8 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg8) (by exact @boundg126) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 19 :=
  ScoreSeed.by_scores ([g148p0, g148p2, g148p1, g148p4, g148p5] : List (Rule (edge g148))).get 19 9 10 (by decide) (PortOrder.turn_middle (D:=edge g148) (E:=edge g149) (by decide) middle9 (by decide))

theorem boundg147 : Universal (edge g147) 19 :=
  combine_pieces g147 g148 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inl 10, .inl 11, .inl 12]).get
    19 1 (by exact @boundg148) (by exact @boundg14) (by decide) (by decide)

def g137p6 : Rule (edge g137) :=
  labelled_rule g137 g147 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 11, .inl 12, .inl 13, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    19 13 (by exact @boundg147) (by exact @boundg29) (by decide) (by decide)

def g156 : Edges 10 := [(0,3), (0,4), (1,0), (2,1), (5,0), (6,2), (7,0), (8,0), (9,0)]

def g157 : Edges 12 := [(1,0), (1,2), (2,3), (3,4), (4,6), (4,7), (4,9), (4,10), (4,11), (5,2), (8,4)]

def g158 : Edges 7 := [(1,0), (3,1)]

theorem boundg158 : Universal (edge g158) 7 :=
  combine_pieces g158 g12 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inr 1, .inr 2, .inr 3]).get
    3 4 (by exact @boundg12) (by exact @boundg1) (by decide) (by decide)

def g156p0 : Rule (edge g156) :=
  labelled_rule g156 g158 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 2 (by exact @boundg158) (by exact @boundg4) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 17 :=
  by_window ([g156p0] : List (Rule (edge g156))).get 17 7 2 (by decide) (by decide)

def g159 : Edges 6 := [(1,0), (1,2), (2,3), (4,2)]

theorem boundg159 : Universal (edge g159) 6 :=
  combine_pieces g159 g142 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg142) (by exact @boundg14) (by decide) (by decide)

def g157p4 : Rule (edge g157) :=
  labelled_rule g157 g159 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 5 (by exact @boundg159) (by exact @boundg6) (by decide) (by decide)

def g160 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg160 : Universal (edge g160) 4 := @Round85.SmallPruned.boundg11

def g157p3 : Rule (edge g157) :=
  labelled_rule g157 g160 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 11 (by exact @boundg160) (by exact @boundg13) (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 17 :=
  by_window ([g157p4, g157p3] : List (Rule (edge g157))).get 17 4 5 (by decide) (by decide)

def g137p3 : Rule (edge g137) :=
  labelled_rule g137 g156 g157 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 7, .inl 8, .inl 9, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    17 17 (by exact @boundg156) (by exact @boundg157) (by decide) (by decide)

def g161 : Edges 22 := [(0,8), (0,9), (1,0), (2,1), (2,3), (4,5), (5,6), (6,7), (7,13), (7,14), (7,19), (7,20), (7,21), (10,0), (11,2), (12,5), (15,7), (16,0), (17,0), (18,0)]

theorem boundg161 : Universal (edge g161) 28 :=
  combine_pieces g161 g103 g145 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 4, .inr 5, .inr 6, .inr 7, .inl 8, .inl 9, .inl 10, .inr 8, .inr 9, .inr 10]).get
    17 17 (by exact @boundg103) (by exact @boundg145) (by decide) (by decide)

def g137p4 : Rule (edge g137) :=
  labelled_rule g137 g161 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20, .inl 21]).get
    28 0 (by exact @boundg161) (by exact @boundg8) (by decide) (by decide)

theorem flip5_bound : Universal (edge g137) 36 :=
  by_window ([g137p0, g137p6, g137p3, g137p4] : List (Rule (edge g137))).get 36 17 0 (by decide) (by decide)

def g162 : Edges 23 := [(0,9), (0,10), (1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (7,6), (7,8), (8,14), (8,15), (8,20), (8,21), (8,22), (11,0), (12,2), (13,6), (16,8), (17,0), (18,0), (19,0)]

def g163 : Edges 20 := [(1,0), (1,2), (2,3), (4,3), (5,4), (6,5), (6,7), (7,11), (7,12), (7,17), (7,18), (7,19), (9,1), (10,5), (13,7)]

def g164 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,4), (6,5), (6,7), (7,10), (7,11), (7,13), (7,14), (7,15), (8,1), (9,5), (12,7)]

def g165 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (5,4), (6,5), (7,1), (8,5)]

def g166 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (5,4), (6,5), (7,1), (8,5)]

def g167 : Edges 7 := [(1,2), (3,2), (4,3), (5,4), (6,4)]

def g168 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g168p4 : Rule (edge g168) :=
  labelled_rule g168 g8 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg8) (by exact @boundg31) (by decide) (by decide)

def g168p3 : Rule (edge g168) :=
  labelled_rule g168 g4 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg4) (by exact @boundg30) (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 8 :=
  by_window ([g168p4, g168p3] : List (Rule (edge g168))).get 8 0 4 (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 8 :=
  combine_pieces g167 g168 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg168) (by exact @boundg14) (by decide) (by decide)

def g166p1 : Rule (edge g166) :=
  labelled_rule g166 g14 g167 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 8 (by exact @boundg14) (by exact @boundg167) (by decide) (by decide)

def g169 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

def g169p2 : Rule (edge g169) :=
  labelled_rule g169 g4 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1]).get
    2 2 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

def g169p3 : Rule (edge g169) :=
  labelled_rule g169 g8 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3)]).get
    0 4 (by exact @boundg8) (by exact @boundg54) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 6 :=
  by_window ([g169p2, g169p3] : List (Rule (edge g169))).get 6 0 2 (by decide) (by decide)

def g166p2 : Rule (edge g166) :=
  labelled_rule g166 g12 g169 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inr (.inl 4)]).get
    3 6 (by exact @boundg12) (by exact @boundg169) (by decide) (by decide)

def g166p4 : Rule (edge g166) :=
  labelled_rule g166 g70 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inl 2]).get
    4 5 (by exact @boundg70) (by exact @boundg20) (by decide) (by decide)

def g166p5 : Rule (edge g166) :=
  labelled_rule g166 g4 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inl 1]).get
    2 7 (by exact @boundg4) (by exact @boundg151) (by decide) (by decide)

def g170 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,4), (6,1), (7,5)]

theorem boundg170 : Universal (edge g170) 9 := @Round84.boundg63

def g166p6 : Rule (edge g166) :=
  labelled_rule g166 g8 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg8) (by exact @boundg170) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 10 :=
  by_window ([g166p1, g166p2, g166p4, g166p5, g166p6] : List (Rule (edge g166))).get 10 0 5 (by decide) (by decide)

theorem boundg165 : Universal (edge g165) 10 :=
  combine_pieces g165 g166 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    10 1 (by exact @boundg166) (by exact @boundg14) (by decide) (by decide)

def g164p7 : Rule (edge g164) :=
  labelled_rule g164 g165 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inl 9, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    10 5 (by exact @boundg165) (by exact @boundg6) (by decide) (by decide)

def g171 : Edges 15 := [(1,0), (1,2), (4,3), (5,4), (5,6), (6,9), (6,10), (6,12), (6,13), (6,14), (7,1), (8,4), (11,6)]

def g172 : Edges 11 := [(1,0), (2,1), (2,3), (3,5), (3,6), (3,8), (3,9), (3,10), (4,1), (7,3)]

def g173 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg173 : Universal (edge g173) 5 :=
  combine_pieces g173 g59 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg59) (by exact @boundg14) (by decide) (by decide)

def g172p3 : Rule (edge g172) :=
  labelled_rule g172 g173 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @boundg173) (by exact @boundg6) (by decide) (by decide)

def g174 : Edges 10 := [(1,0), (2,4), (2,5), (2,7), (2,8), (2,9), (3,1), (6,2)]

theorem boundg174 : Universal (edge g174) 11 :=
  combine_pieces g174 g13 g12 ([.inr 0, .inr 1, .inl 0, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 3 (by exact @boundg13) (by exact @boundg12) (by decide) (by decide)

def g172p2 : Rule (edge g172) :=
  labelled_rule g172 g8 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg8) (by exact @boundg174) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 16 :=
  by_window ([g172p3, g172p2] : List (Rule (edge g172))).get 16 0 5 (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 16 :=
  combine_pieces g171 g172 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 5 (by exact @boundg172) (by exact @boundg10) (by decide) (by decide)

def g164p3 : Rule (edge g164) :=
  labelled_rule g164 g171 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg171) (by exact @boundg8) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 21 :=
  by_window ([g164p7, g164p3] : List (Rule (edge g164))).get 21 10 0 (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 21 :=
  combine_pieces g163 g164 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 1, .inr 2, .inr 3, .inl 13, .inl 14, .inl 15]).get
    21 4 (by exact @boundg164) (by exact @boundg1) (by decide) (by decide)

def g162p0 : Rule (edge g162) :=
  labelled_rule g162 g163 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    21 2 (by exact @boundg163) (by exact @boundg4) (by decide) (by decide)

def g175 : Edges 12 := [(1,0), (2,1), (3,2), (3,4), (4,6), (4,7), (4,9), (4,10), (4,11), (5,2), (8,4)]

def g176 : Edges 11 := [(1,0), (2,1), (3,5), (3,6), (3,8), (3,9), (3,10), (4,2), (7,3)]

theorem boundg176 : Universal (edge g176) 11 :=
  combine_pieces g176 g13 g54 ([.inr 0, .inr 1, .inr 2, .inl 0, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg13) (by exact @boundg54) (by decide) (by decide)

def g175p3 : Rule (edge g175) :=
  labelled_rule g175 g8 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg8) (by exact @boundg176) (by decide) (by decide)

def g177 : Edges 6 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg177 : Universal (edge g177) 6 :=
  combine_pieces g177 g169 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    6 1 (by exact @boundg169) (by exact @boundg14) (by decide) (by decide)

def g175p4 : Rule (edge g175) :=
  labelled_rule g175 g177 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 5 (by exact @boundg177) (by exact @boundg6) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 17 :=
  by_window ([g175p3, g175p4] : List (Rule (edge g175))).get 17 0 5 (by decide) (by decide)

def g162p3 : Rule (edge g162) :=
  labelled_rule g162 g156 g175 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 7, .inl 8, .inl 9, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    17 17 (by exact @boundg156) (by exact @boundg175) (by decide) (by decide)

def g178 : Edges 15 := [(0,1), (1,2), (3,2), (4,3), (5,4), (5,6), (6,9), (6,10), (6,12), (6,13), (6,14), (7,0), (8,4), (11,6)]

def g179 : Edges 9 := [(0,1), (1,2), (3,2), (4,3), (5,4), (6,0), (7,4)]

def g180 : Edges 8 := [(0,1), (1,2), (3,2), (4,3), (5,4), (6,0), (7,4)]

def g180p4 : Rule (edge g180) :=
  labelled_rule g180 g4 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg45) (by decide) (by decide)

def g181 : Edges 7 := [(0,1), (1,2), (3,2), (4,3), (5,0), (6,4)]

theorem boundg181 : Universal (edge g181) 8 := @Round84.boundg31

def g180p5 : Rule (edge g180) :=
  labelled_rule g180 g8 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg8) (by exact @boundg181) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 10 :=
  by_window ([g180p4, g180p5] : List (Rule (edge g180))).get 10 0 5 (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 10 :=
  combine_pieces g179 g180 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @boundg180) (by exact @boundg14) (by decide) (by decide)

def g178p6 : Rule (edge g178) :=
  labelled_rule g178 g179 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    10 5 (by exact @boundg179) (by exact @boundg6) (by decide) (by decide)

def g182 : Edges 14 := [(0,1), (3,2), (4,3), (4,5), (5,8), (5,9), (5,11), (5,12), (5,13), (6,0), (7,3), (10,5)]

theorem boundg182 : Universal (edge g182) 16 :=
  combine_pieces g182 g172 g40 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg172) (by exact @boundg40) (by decide) (by decide)

def g178p2 : Rule (edge g178) :=
  labelled_rule g178 g182 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg182) (by exact @boundg8) (by decide) (by decide)

def g183 : Edges 10 := [(1,0), (1,2), (2,4), (2,5), (2,7), (2,8), (2,9), (3,0), (6,2)]

def g184 : Edges 4 := [(1,0), (2,0)]

theorem boundg184 : Universal (edge g184) 4 :=
  combine_pieces g184 g70 g14 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg70) (by exact @boundg14) (by decide) (by decide)

def g183p2 : Rule (edge g183) :=
  labelled_rule g183 g184 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg184) (by exact @boundg6) (by decide) (by decide)

def g185 : Edges 9 := [(1,3), (1,4), (1,6), (1,7), (1,8), (2,0), (5,1)]

theorem boundg185 : Universal (edge g185) 11 :=
  combine_pieces g185 g13 g18 ([.inr 0, .inl 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @boundg13) (by exact @boundg18) (by decide) (by decide)

def g183p1 : Rule (edge g183) :=
  labelled_rule g183 g8 g185 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg8) (by exact @boundg185) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 15 :=
  by_window ([g183p2, g183p1] : List (Rule (edge g183))).get 15 0 5 (by decide) (by decide)

def g178p3 : Rule (edge g178) :=
  labelled_rule g178 g183 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg183) (by exact @boundg42) (by decide) (by decide)

theorem boundg178 : Universal (edge g178) 20 :=
  by_window ([g178p6, g178p2, g178p3] : List (Rule (edge g178))).get 20 10 0 (by decide) (by decide)

def g162p1 : Rule (edge g162) :=
  labelled_rule g162 g178 g154 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 12, .inl 13, .inl 14]).get
    20 11 (by exact @boundg178) (by exact @boundg154) (by decide) (by decide)

theorem flip6_bound : Universal (edge g162) 37 :=
  by_window ([g162p0, g162p3, g162p1] : List (Rule (edge g162))).get 37 17 2 (by decide) (by decide)

def g186 : Edges 23 := [(0,9), (0,10), (1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (8,7), (8,14), (8,15), (8,20), (8,21), (8,22), (11,0), (12,2), (13,6), (16,8), (17,0), (18,0), (19,0)]

def g187 : Edges 21 := [(0,8), (0,9), (1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (10,0), (11,2), (12,6), (15,0), (16,0), (17,0)]

def g188 : Edges 16 := [(0,8), (0,9), (1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (10,0), (11,2), (12,6), (13,0), (14,0), (15,0)]

def g189 : Edges 14 := [(0,7), (0,8), (1,0), (2,3), (4,3), (5,4), (5,6), (9,0), (10,5), (11,0), (12,0), (13,0)]

theorem boundg189 : Universal (edge g189) 15 :=
  combine_pieces g189 g52 g38 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inr 5, .inl 5, .inl 6, .inl 7]).get
    13 7 (by exact @boundg52) (by exact @boundg38) (by decide) (by decide)

def g188p2 : Rule (edge g188) :=
  labelled_rule g188 g14 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 15 (by exact @boundg14) (by exact @boundg189) (by decide) (by decide)

def g188p1 : Rule (edge g188) :=
  labelled_rule g188 g37 g154 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    9 11 (by exact @boundg37) (by exact @boundg154) (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 24 :=
  by_window ([g188p2, g188p1] : List (Rule (edge g188))).get 24 1 11 (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 24 :=
  combine_pieces g187 g188 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14, .inl 15, .inr 2, .inr 3, .inr 4]).get
    24 5 (by exact @boundg188) (by exact @boundg6) (by decide) (by decide)

def g186p8 : Rule (edge g186) :=
  labelled_rule g186 g14 g187 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0, .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    1 24 (by exact @boundg14) (by exact @boundg187) (by decide) (by decide)

def g190 : Edges 10 := [(0,1), (2,1), (2,4), (2,5), (2,7), (2,8), (2,9), (3,0), (6,2)]

noncomputable def middle10grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g190) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g190) middle10grade 15 4 7 {2}
    [(1,2,true,0), (4,2,true,0), (5,2,true,0), (7,2,true,0), (8,2,true,0), (9,2,true,0), (0,1,false,0), (3,0,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g190) (edge g14) middle10grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g191 : Edges 8 := [(0,1), (2,0)]

theorem boundg191 : Universal (edge g191) 8 :=
  combine_pieces g191 g40 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    3 5 (by exact @boundg40) (by exact @boundg6) (by decide) (by decide)

def g190p2 : Rule (edge g190) :=
  labelled_rule g190 g14 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg14) (by exact @boundg191) (by decide) (by decide)

def g190p1 : Rule (edge g190) :=
  labelled_rule g190 g185 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg185) (by exact @boundg8) (by decide) (by decide)

def g192 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,6), (2,7), (2,8), (5,2)]

def g193 : Edges 7 := [(0,1)]

theorem boundg193 : Universal (edge g193) 7 :=
  combine_pieces g193 g23 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    2 5 (by exact @boundg23) (by exact @boundg6) (by decide) (by decide)

def g192p2 : Rule (edge g192) :=
  labelled_rule g192 g14 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg14) (by exact @boundg193) (by decide) (by decide)

def g194 : Edges 8 := [(1,0), (1,2), (1,3), (1,5), (1,6), (1,7), (4,1)]

def g195 : Edges 6 := []

theorem boundg195 : Universal (edge g195) 6 :=
  linear g195 ([0, 1, 2, 3, 4, 5]).get (by decide) (by decide)

def g194p1 : Rule (edge g194) :=
  labelled_rule g194 g14 g195 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg14) (by exact @boundg195) (by decide) (by decide)

theorem boundg194 : Universal (edge g194) 13 :=
  by_window ([g194p1] : List (Rule (edge g194))).get 13 1 6 (by decide) (by decide)

def g192p0 : Rule (edge g192) :=
  labelled_rule g192 g8 g194 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 13 (by exact @boundg8) (by exact @boundg194) (by decide) (by decide)

theorem boundg192 : Universal (edge g192) 14 :=
  by_window ([g192p2, g192p0] : List (Rule (edge g192))).get 14 0 7 (by decide) (by decide)

def g190p3 : Rule (edge g190) :=
  labelled_rule g190 g8 g192 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg8) (by exact @boundg192) (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 15 :=
  ScoreSeed.by_scores ([g190p2, g190p1, g190p3] : List (Rule (edge g190))).get 15 4 7 (by decide) middle10

def g186p5 : Rule (edge g186) :=
  labelled_rule g186 g190 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 7, .inl 8, .inl 9]).get
    15 18 (by exact @boundg190) (by exact @boundg126) (by decide) (by decide)

theorem flip7_bound : Universal (edge g186) 39 :=
  by_window ([g186p8, g186p5] : List (Rule (edge g186))).get 39 1 18 (by decide) (by decide)

def g196 : Edges 14 := [(0,1), (0,9), (0,10), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (11,2), (12,6), (13,8)]

def g197 : Edges 13 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (10,1), (11,5), (12,7)]

def g198 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (8,1), (9,5), (10,7)]

theorem boundg198 : Universal (edge g198) 13 := @Round84.boundg0

theorem boundg197 : Universal (edge g197) 13 :=
  combine_pieces g197 g198 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10]).get
    13 2 (by exact @boundg198) (by exact @boundg4) (by decide) (by decide)

def g196p0 : Rule (edge g196) :=
  labelled_rule g196 g8 g197 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg8) (by exact @boundg197) (by decide) (by decide)

def g199 : Edges 6 := [(0,1), (0,3), (0,4), (2,1), (5,2)]

def g200 : Edges 7 := [(1,0), (2,1), (2,3), (3,4), (5,2), (6,4)]

noncomputable def middle11grade : Fin 6 → ℕ := ([4, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g199) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g199) middle11grade 9 4 4 {0}
    [(1,0,true,0), (3,0,true,0), (4,0,true,0), (2,1,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g199) (edge g14) middle11grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g201 : Edges 5 := [(1,0), (4,1)]

theorem boundg201 : Universal (edge g201) 5 :=
  combine_pieces g201 g12 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    3 2 (by exact @boundg12) (by exact @boundg4) (by decide) (by decide)

def g199p0 : Rule (edge g199) :=
  labelled_rule g199 g8 g201 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg8) (by exact @boundg201) (by decide) (by decide)

def g202 : Edges 5 := [(0,2), (0,3), (4,1)]

def g203 : Edges 3 := [(0,1), (0,2)]

def g203p0 : Rule (edge g203) :=
  labelled_rule g203 g8 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 4 :=
  by_window ([g203p0] : List (Rule (edge g203))).get 4 0 2 (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 5 :=
  combine_pieces g202 g203 g18 ([.inl 0, .inr 0, .inl 1, .inl 2, .inr 1]).get
    4 2 (by exact @boundg203) (by exact @boundg18) (by decide) (by decide)

def g199p1 : Rule (edge g199) :=
  labelled_rule g199 g202 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg202) (by exact @boundg8) (by decide) (by decide)

theorem boundg199 : Universal (edge g199) 9 :=
  ScoreSeed.by_scores ([g199p0, g199p1] : List (Rule (edge g199))).get 9 4 4 (by decide) middle11

theorem boundg200 : Universal (edge g200) 8 := @Round85.SmallPruned.boundg14

def g196p3 : Rule (edge g196) :=
  labelled_rule g196 g199 g200 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inr (.inl 5), .inr (.inl 6)]).get
    9 8 (by exact @boundg199) (by exact @boundg200) (by decide) (by decide)

def g204 : Edges 5 := [(0,1), (1,2), (3,0), (4,2)]

def g205 : Edges 8 := [(0,1), (0,5), (0,6), (2,1), (2,3), (3,4), (7,2)]

theorem boundg204 : Universal (edge g204) 5 := @Round85.SmallPruned.boundg15

def g205p0 : Rule (edge g205) :=
  labelled_rule g205 g8 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg8) (by exact @boundg19) (by decide) (by decide)

def g206 : Edges 6 := [(0,1), (0,4), (0,5), (2,3)]

def g207 : Edges 4 := [(0,1), (0,2), (0,3)]

def g207p0 : Rule (edge g207) :=
  labelled_rule g207 g8 g24 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg8) (by exact @boundg24) (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 6 :=
  by_window ([g207p0] : List (Rule (edge g207))).get 6 0 3 (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 6 :=
  combine_pieces g206 g207 g23 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    6 2 (by exact @boundg207) (by exact @boundg23) (by decide) (by decide)

def g205p2 : Rule (edge g205) :=
  labelled_rule g205 g14 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg14) (by exact @boundg206) (by decide) (by decide)

theorem boundg205 : Universal (edge g205) 12 :=
  by_window ([g205p0, g205p2] : List (Rule (edge g205))).get 12 0 6 (by decide) (by decide)

def g196p5 : Rule (edge g196) :=
  labelled_rule g196 g204 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 12 (by exact @boundg204) (by exact @boundg205) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 21 :=
  by_window ([g196p0, g196p3, g196p5] : List (Rule (edge g196))).get 21 0 8 (by decide) (by decide)

def g208 : Edges 13 := [(0,1), (0,8), (0,9), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (10,2), (11,6)]

def g209 : Edges 12 := [(0,1), (0,8), (0,9), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (10,2), (11,6)]

def g210 : Edges 11 := [(0,7), (0,8), (1,2), (2,3), (4,3), (5,4), (5,6), (9,1), (10,5)]

theorem boundg210 : Universal (edge g210) 12 :=
  combine_pieces g210 g203 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inr 6, .inr 7]).get
    4 9 (by exact @boundg203) (by exact @boundg37) (by decide) (by decide)

def g209p1 : Rule (edge g209) :=
  labelled_rule g209 g210 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg210) (by exact @boundg8) (by decide) (by decide)

def g209p3 : Rule (edge g209) :=
  labelled_rule g209 g199 g39 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inr (.inl 4)]).get
    9 5 (by exact @boundg199) (by exact @boundg39) (by decide) (by decide)

theorem boundg209 : Universal (edge g209) 18 :=
  by_window ([g209p1, g209p3] : List (Rule (edge g209))).get 18 9 0 (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 18 :=
  combine_pieces g208 g209 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @boundg209) (by exact @boundg14) (by decide) (by decide)

def g211 : Edges 12 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (9,1), (10,5)]

def g212 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

theorem boundg212 : Universal (edge g212) 10 := @Round84.SmallPruned.boundg3

theorem boundg211 : Universal (edge g211) 12 :=
  combine_pieces g211 g212 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8, .inr 2]).get
    10 3 (by exact @boundg212) (by exact @boundg24) (by decide) (by decide)

def g213 : Edges 14 := [(0,1), (0,8), (0,9), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (10,2), (11,6), (13,0)]

def g214 : Edges 13 := [(0,1), (0,8), (0,9), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (10,2), (11,6), (12,0)]

def g215 : Edges 12 := [(0,7), (0,8), (1,2), (2,3), (4,3), (5,4), (5,6), (9,1), (10,5), (11,0)]

def g216 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg216 : Universal (edge g216) 5 := @Round83Pivots.boundg19

theorem boundg215 : Universal (edge g215) 13 :=
  combine_pieces g215 g216 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inr 6, .inr 7, .inl 3]).get
    5 9 (by exact @boundg216) (by exact @boundg37) (by decide) (by decide)

def g214p1 : Rule (edge g214) :=
  labelled_rule g214 g215 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg215) (by exact @boundg8) (by decide) (by decide)

def g217 : Edges 7 := [(0,1), (0,3), (0,4), (2,1), (5,2), (6,0)]

noncomputable def middle12grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g217) 9 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g217) middle12grade 9 3 4 {0}
    [(1,0,true,0), (3,0,true,0), (4,0,true,0), (2,1,false,0), (5,2,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g217) (edge g14) middle12grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g217p0 : Rule (edge g217) :=
  labelled_rule g217 g14 g201 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg14) (by exact @boundg201) (by decide) (by decide)

def g218 : Edges 6 := [(0,2), (0,3), (4,1), (5,0)]

theorem boundg218 : Universal (edge g218) 6 :=
  combine_pieces g218 g216 g18 ([.inl 0, .inr 0, .inl 1, .inl 2, .inr 1, .inl 3]).get
    5 2 (by exact @boundg216) (by exact @boundg18) (by decide) (by decide)

def g217p1 : Rule (edge g217) :=
  labelled_rule g217 g218 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg218) (by exact @boundg8) (by decide) (by decide)

def g219 : Edges 6 := [(0,1), (0,3), (0,4), (2,1), (5,0)]

def g220 : Edges 4 := [(1,0)]

theorem boundg220 : Universal (edge g220) 4 :=
  combine_pieces g220 g18 g4 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg18) (by exact @boundg4) (by decide) (by decide)

def g219p0 : Rule (edge g219) :=
  labelled_rule g219 g14 g220 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg14) (by exact @boundg220) (by decide) (by decide)

def g221 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

def g221p0 : Rule (edge g221) :=
  labelled_rule g221 g14 g24 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 3 (by exact @boundg14) (by exact @boundg24) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 7 :=
  by_window ([g221p0] : List (Rule (edge g221))).get 7 1 3 (by decide) (by decide)

def g219p2 : Rule (edge g219) :=
  labelled_rule g219 g8 g221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 7 (by exact @boundg8) (by exact @boundg221) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 8 :=
  by_window ([g219p0, g219p2] : List (Rule (edge g219))).get 8 0 4 (by decide) (by decide)

def g217p5 : Rule (edge g217) :=
  labelled_rule g217 g8 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 8 (by exact @boundg8) (by exact @boundg219) (by decide) (by decide)

theorem boundg217 : Universal (edge g217) 9 :=
  ScoreSeed.by_scores ([g217p0, g217p1, g217p5] : List (Rule (edge g217))).get 9 3 4 (by decide) middle12

def g214p3 : Rule (edge g214) :=
  labelled_rule g214 g217 g39 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inr (.inl 4), .inl 6]).get
    9 5 (by exact @boundg217) (by exact @boundg39) (by decide) (by decide)

theorem boundg214 : Universal (edge g214) 18 :=
  by_window ([g214p1, g214p3] : List (Rule (edge g214))).get 18 9 0 (by decide) (by decide)

theorem boundg213 : Universal (edge g213) 18 :=
  combine_pieces g213 g214 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inl 12]).get
    18 1 (by exact @boundg214) (by exact @boundg14) (by decide) (by decide)

def g222 : Edges 15 := [(0,1), (0,8), (0,9), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (10,2), (11,6), (13,0), (14,0)]

def g223 : Edges 14 := [(0,1), (0,8), (0,9), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (10,2), (11,6), (12,0), (13,0)]

def g224 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (2,10), (3,2), (4,3), (4,5), (5,6), (6,11), (7,6), (8,0), (9,0)]

noncomputable def middle13grade : Fin 14 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g224) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g224) middle13grade 20 9 10 {0}
    [(1,0,false,0), (8,0,false,0), (9,0,false,0), (2,1,true,0), (3,2,false,0), (4,3,false,0), (5,4,true,0), (6,5,true,0), (11,6,true,0), (7,6,false,0), (10,2,true,0), (12,0,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g224) (edge g14) middle13grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg14) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g225 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (9,1), (10,5)]

theorem boundg225 : Universal (edge g225) 11 :=
  combine_pieces g225 g212 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    10 2 (by exact @boundg212) (by exact @boundg4) (by decide) (by decide)

def g223p0 : Rule (edge g223) :=
  labelled_rule g223 g4 g225 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 11 (by exact @boundg4) (by exact @boundg225) (by decide) (by decide)

def g226 : Edges 13 := [(0,7), (0,8), (1,2), (2,3), (4,3), (5,4), (5,6), (9,1), (10,5), (11,0), (12,0)]

def g227 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg227 : Universal (edge g227) 7 := @Round83Pivots.boundg63

theorem boundg226 : Universal (edge g226) 14 :=
  combine_pieces g226 g227 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inr 6, .inr 7, .inl 3, .inl 4]).get
    7 9 (by exact @boundg227) (by exact @boundg37) (by decide) (by decide)

def g223p1 : Rule (edge g223) :=
  labelled_rule g223 g226 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg226) (by exact @boundg8) (by decide) (by decide)

def g228 : Edges 8 := [(0,1), (0,3), (0,4), (2,1), (5,2), (6,0), (7,0)]

def g228p0 : Rule (edge g228) :=
  labelled_rule g228 g4 g201 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg201) (by decide) (by decide)

def g228p6 : Rule (edge g228) :=
  labelled_rule g228 g8 g217 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 9 (by exact @boundg8) (by exact @boundg217) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 11 :=
  by_window ([g228p0, g228p6] : List (Rule (edge g228))).get 11 0 5 (by decide) (by decide)

def g223p3 : Rule (edge g223) :=
  labelled_rule g223 g228 g39 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inr (.inl 4), .inl 6, .inl 7]).get
    11 5 (by exact @boundg228) (by exact @boundg39) (by decide) (by decide)

def g223p12 : Rule (edge g223) :=
  labelled_rule g223 g8 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 18 (by exact @boundg8) (by exact @boundg214) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 20 :=
  ScoreSeed.by_scores ([g223p0, g223p1, g223p3, g223p12] : List (Rule (edge g223))).get 20 9 10 (by decide) (PortOrder.turn_middle (D:=edge g223) (E:=edge g224) (by decide) middle13 (by decide))

theorem boundg222 : Universal (edge g222) 20 :=
  combine_pieces g222 g223 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inl 12, .inl 13]).get
    20 1 (by exact @boundg223) (by exact @boundg14) (by decide) (by decide)

def g229 : Edges 15 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,13), (7,14), (10,1), (11,5), (12,7)]

def g230 : Edges 13 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (8,1), (9,5), (10,7)]

def g230p7 : Rule (edge g230) :=
  labelled_rule g230 g5 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1)]).get
    10 2 (by exact @boundg5) (by exact @boundg4) (by decide) (by decide)

def g231 : Edges 12 := [(0,1), (1,2), (3,2), (4,3), (4,5), (5,6), (6,10), (6,11), (7,0), (8,4), (9,6)]

def g232 : Edges 11 := [(0,1), (3,2), (3,4), (4,5), (5,9), (5,10), (6,0), (7,3), (8,5)]

def g233 : Edges 8 := [(1,0), (1,2), (2,3), (3,6), (3,7), (4,1), (5,3)]

def g233p3 : Rule (edge g233) :=
  labelled_rule g233 g11 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1)]).get
    5 2 (by exact @boundg11) (by exact @boundg4) (by decide) (by decide)

def g234 : Edges 4 := [(0,2), (0,3), (1,0)]

theorem boundg234 : Universal (edge g234) 5 := @Round85.boundg41

def g233p2 : Rule (edge g233) :=
  labelled_rule g233 g12 g234 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 5 (by exact @boundg12) (by exact @boundg234) (by decide) (by decide)

theorem boundg233 : Universal (edge g233) 10 :=
  by_window ([g233p3, g233p2] : List (Rule (edge g233))).get 10 3 2 (by decide) (by decide)

theorem boundg232 : Universal (edge g232) 11 :=
  combine_pieces g232 g233 g40 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg233) (by exact @boundg40) (by decide) (by decide)

def g231p2 : Rule (edge g231) :=
  labelled_rule g231 g232 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg232) (by exact @boundg8) (by decide) (by decide)

def g231p5 : Rule (edge g231) :=
  labelled_rule g231 g181 g234 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    8 5 (by exact @boundg181) (by exact @boundg234) (by decide) (by decide)

theorem boundg231 : Universal (edge g231) 16 :=
  by_window ([g231p2, g231p5] : List (Rule (edge g231))).get 16 8 0 (by decide) (by decide)

def g230p0 : Rule (edge g230) :=
  labelled_rule g230 g231 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg231) (by exact @boundg8) (by decide) (by decide)

def g235 : Edges 7 := [(0,1), (1,2), (2,5), (2,6), (3,0), (4,2)]

def g235p2 : Rule (edge g235) :=
  labelled_rule g235 g17 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    4 2 (by exact @boundg17) (by exact @boundg4) (by decide) (by decide)

def g235p1 : Rule (edge g235) :=
  labelled_rule g235 g18 g234 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 5 (by exact @boundg18) (by exact @boundg234) (by decide) (by decide)

theorem boundg235 : Universal (edge g235) 9 :=
  by_window ([g235p2, g235p1] : List (Rule (edge g235))).get 9 2 2 (by decide) (by decide)

def g230p4 : Rule (edge g230) :=
  labelled_rule g230 g235 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 5 (by exact @boundg235) (by exact @boundg20) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 18 :=
  by_window ([g230p7, g230p0, g230p4] : List (Rule (edge g230))).get 18 9 0 (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 18 :=
  combine_pieces g229 g230 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 2 (by exact @boundg230) (by exact @boundg4) (by decide) (by decide)

def g236 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,13), (7,14), (7,15), (10,1), (11,5), (12,7)]

def g237 : Edges 14 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,13), (8,1), (9,5), (10,7)]

theorem boundg237 : Universal (edge g237) 18 := @Round84.boundg57

theorem boundg236 : Universal (edge g236) 18 :=
  combine_pieces g236 g237 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    18 2 (by exact @boundg237) (by exact @boundg4) (by decide) (by decide)

def g238 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,13), (7,14), (7,15), (7,16), (10,1), (11,5), (12,7)]

def g239 : Edges 15 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,13), (7,14), (8,1), (9,5), (10,7)]

def g239p7 : Rule (edge g239) :=
  labelled_rule g239 g5 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    10 4 (by exact @boundg5) (by exact @boundg1) (by decide) (by decide)

def g240 : Edges 14 := [(1,0), (1,2), (4,3), (4,5), (5,6), (6,10), (6,11), (6,12), (6,13), (7,1), (8,4), (9,6)]

def g241 : Edges 10 := [(1,0), (1,2), (2,3), (3,6), (3,7), (3,8), (3,9), (4,1), (5,3)]

theorem boundg241 : Universal (edge g241) 14 := @Round85.boundg54

theorem boundg240 : Universal (edge g240) 15 :=
  combine_pieces g240 g241 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 5 (by exact @boundg241) (by exact @boundg10) (by decide) (by decide)

def g239p3 : Rule (edge g239) :=
  labelled_rule g239 g240 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg240) (by exact @boundg8) (by decide) (by decide)

def g242 : Edges 6 := [(0,2), (0,3), (0,4), (0,5), (1,0)]

theorem boundg242 : Universal (edge g242) 9 := @Round85.boundg53

def g239p6 : Rule (edge g239) :=
  labelled_rule g239 g170 g242 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    9 9 (by exact @boundg170) (by exact @boundg242) (by decide) (by decide)

theorem boundg239 : Universal (edge g239) 19 :=
  by_window ([g239p7, g239p3, g239p6] : List (Rule (edge g239))).get 19 9 0 (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 19 :=
  combine_pieces g238 g239 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    19 2 (by exact @boundg239) (by exact @boundg4) (by decide) (by decide)

def g243 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,13), (7,14), (7,15), (7,16), (7,17), (10,1), (11,5), (12,7)]

def g244 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,13), (7,14), (7,15), (8,1), (9,5), (10,7)]

def g244p7 : Rule (edge g244) :=
  labelled_rule g244 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    10 5 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g245 : Edges 15 := [(1,0), (1,2), (4,3), (4,5), (5,6), (6,10), (6,11), (6,12), (6,13), (6,14), (7,1), (8,4), (9,6)]

def g246 : Edges 11 := [(1,0), (1,2), (2,3), (3,6), (3,7), (3,8), (3,9), (3,10), (4,1), (5,3)]

def g246p3 : Rule (edge g246) :=
  labelled_rule g246 g11 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @boundg11) (by exact @boundg6) (by decide) (by decide)

def g247 : Edges 7 := [(0,2), (0,3), (0,4), (0,5), (0,6), (1,0)]

def g247p0 : Rule (edge g247) :=
  labelled_rule g247 g14 g6 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg14) (by exact @boundg6) (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 11 :=
  by_window ([g247p0] : List (Rule (edge g247))).get 11 1 5 (by decide) (by decide)

def g246p2 : Rule (edge g246) :=
  labelled_rule g246 g12 g247 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 11 (by exact @boundg12) (by exact @boundg247) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 16 :=
  by_window ([g246p3, g246p2] : List (Rule (edge g246))).get 16 3 5 (by decide) (by decide)

theorem boundg245 : Universal (edge g245) 16 :=
  combine_pieces g245 g246 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 5 (by exact @boundg246) (by exact @boundg10) (by decide) (by decide)

def g244p3 : Rule (edge g244) :=
  labelled_rule g244 g245 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg245) (by exact @boundg8) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 21 :=
  by_window ([g244p7, g244p3] : List (Rule (edge g244))).get 21 10 0 (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 21 :=
  combine_pieces g243 g244 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    21 2 (by exact @boundg244) (by exact @boundg4) (by decide) (by decide)

def g248 : Edges 19 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,13), (7,14), (7,15), (7,16), (7,17), (7,18), (10,1), (11,5), (12,7)]

def g249 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,13), (7,14), (7,15), (7,16), (8,1), (9,5), (10,7)]

def g249p7 : Rule (edge g249) :=
  labelled_rule g249 g5 g195 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    10 6 (by exact @boundg5) (by exact @boundg195) (by decide) (by decide)

def g250 : Edges 16 := [(1,0), (1,2), (4,3), (4,5), (5,6), (6,10), (6,11), (6,12), (6,13), (6,14), (6,15), (7,1), (8,4), (9,6)]

def g251 : Edges 12 := [(1,0), (1,2), (2,3), (3,6), (3,7), (3,8), (3,9), (3,10), (3,11), (4,1), (5,3)]

def g251p3 : Rule (edge g251) :=
  labelled_rule g251 g11 g195 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 6 (by exact @boundg11) (by exact @boundg195) (by decide) (by decide)

def g252 : Edges 8 := [(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0)]

def g252p0 : Rule (edge g252) :=
  labelled_rule g252 g14 g195 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg14) (by exact @boundg195) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 13 :=
  by_window ([g252p0] : List (Rule (edge g252))).get 13 1 6 (by decide) (by decide)

def g251p2 : Rule (edge g251) :=
  labelled_rule g251 g12 g252 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 13 (by exact @boundg12) (by exact @boundg252) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 18 :=
  by_window ([g251p3, g251p2] : List (Rule (edge g251))).get 18 3 6 (by decide) (by decide)

theorem boundg250 : Universal (edge g250) 18 :=
  combine_pieces g250 g251 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 5 (by exact @boundg251) (by exact @boundg10) (by decide) (by decide)

def g249p3 : Rule (edge g249) :=
  labelled_rule g249 g250 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg250) (by exact @boundg8) (by decide) (by decide)

def g253 : Edges 11 := [(0,1), (1,2), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (3,0), (4,2)]

def g253p2 : Rule (edge g253) :=
  labelled_rule g253 g17 g195 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 6 (by exact @boundg17) (by exact @boundg195) (by decide) (by decide)

def g253p1 : Rule (edge g253) :=
  labelled_rule g253 g18 g252 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 13 (by exact @boundg18) (by exact @boundg252) (by decide) (by decide)

theorem boundg253 : Universal (edge g253) 17 :=
  by_window ([g253p2, g253p1] : List (Rule (edge g253))).get 17 2 6 (by decide) (by decide)

def g249p4 : Rule (edge g249) :=
  labelled_rule g249 g253 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 5 (by exact @boundg253) (by exact @boundg20) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 23 :=
  by_window ([g249p7, g249p3, g249p4] : List (Rule (edge g249))).get 23 10 0 (by decide) (by decide)

theorem boundg248 : Universal (edge g248) 23 :=
  combine_pieces g248 g249 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    23 2 (by exact @boundg249) (by exact @boundg4) (by decide) (by decide)

def g254 : Edges 20 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,13), (7,14), (7,15), (7,16), (7,17), (7,18), (7,19), (10,1), (11,5), (12,7)]

def g255 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,13), (7,14), (7,15), (7,16), (7,17), (8,1), (9,5), (10,7)]

def g256 : Edges 7 := []

theorem boundg256 : Universal (edge g256) 7 :=
  linear g256 ([0, 1, 2, 3, 4, 5, 6]).get (by decide) (by decide)

def g255p7 : Rule (edge g255) :=
  labelled_rule g255 g5 g256 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    10 7 (by exact @boundg5) (by exact @boundg256) (by decide) (by decide)

def g257 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,6), (6,9), (6,10), (6,11), (6,12), (6,13), (6,14), (6,15), (7,1), (8,6)]

def g258 : Edges 10 := [(0,1), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,1)]

def g258p1 : Rule (edge g258) :=
  labelled_rule g258 g4 g256 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg4) (by exact @boundg256) (by decide) (by decide)

theorem boundg258 : Universal (edge g258) 17 :=
  by_window ([g258p1] : List (Rule (edge g258))).get 17 2 7 (by decide) (by decide)

theorem boundg257 : Universal (edge g257) 17 :=
  combine_pieces g257 g258 g151 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inr 5, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 7 (by exact @boundg258) (by exact @boundg151) (by decide) (by decide)

def g255p5 : Rule (edge g255) :=
  labelled_rule g255 g14 g257 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 17 (by exact @boundg14) (by exact @boundg257) (by decide) (by decide)

def g259 : Edges 9 := [(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (1,0)]

def g259p0 : Rule (edge g259) :=
  labelled_rule g259 g14 g256 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg14) (by exact @boundg256) (by decide) (by decide)

theorem boundg259 : Universal (edge g259) 15 :=
  by_window ([g259p0] : List (Rule (edge g259))).get 15 1 7 (by decide) (by decide)

def g255p6 : Rule (edge g255) :=
  labelled_rule g255 g170 g259 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    9 15 (by exact @boundg170) (by exact @boundg259) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 26 :=
  by_window ([g255p7, g255p5, g255p6] : List (Rule (edge g255))).get 26 1 7 (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 26 :=
  combine_pieces g254 g255 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    26 2 (by exact @boundg255) (by exact @boundg4) (by decide) (by decide)

def g260 : Edges 21 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,13), (7,14), (7,15), (7,16), (7,17), (7,18), (7,19), (7,20), (10,1), (11,5), (12,7)]

def g261 : Edges 19 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (6,7), (7,11), (7,12), (7,13), (7,14), (7,15), (7,16), (7,17), (7,18), (8,1), (9,5), (10,7)]

def g262 : Edges 8 := []

theorem boundg262 : Universal (edge g262) 8 :=
  linear g262 ([0, 1, 2, 3, 4, 5, 6, 7]).get (by decide) (by decide)

def g261p7 : Rule (edge g261) :=
  labelled_rule g261 g5 g262 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    10 8 (by exact @boundg5) (by exact @boundg262) (by decide) (by decide)

def g263 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,6), (6,9), (6,10), (6,11), (6,12), (6,13), (6,14), (6,15), (6,16), (7,1), (8,6)]

def g264 : Edges 11 := [(0,1), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (2,1)]

def g264p1 : Rule (edge g264) :=
  labelled_rule g264 g4 g262 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg4) (by exact @boundg262) (by decide) (by decide)

theorem boundg264 : Universal (edge g264) 19 :=
  by_window ([g264p1] : List (Rule (edge g264))).get 19 2 8 (by decide) (by decide)

theorem boundg263 : Universal (edge g263) 19 :=
  combine_pieces g263 g264 g151 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inr 5, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 7 (by exact @boundg264) (by exact @boundg151) (by decide) (by decide)

def g261p5 : Rule (edge g261) :=
  labelled_rule g261 g14 g263 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 19 (by exact @boundg14) (by exact @boundg263) (by decide) (by decide)

def g265 : Edges 10 := [(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (1,0)]

def g265p0 : Rule (edge g265) :=
  labelled_rule g265 g14 g262 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg14) (by exact @boundg262) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 17 :=
  by_window ([g265p0] : List (Rule (edge g265))).get 17 1 8 (by decide) (by decide)

def g261p6 : Rule (edge g261) :=
  labelled_rule g261 g170 g265 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    9 17 (by exact @boundg170) (by exact @boundg265) (by decide) (by decide)

theorem boundg261 : Universal (edge g261) 28 :=
  by_window ([g261p7, g261p5, g261p6] : List (Rule (edge g261))).get 28 1 8 (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 28 :=
  combine_pieces g260 g261 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    28 2 (by exact @boundg261) (by exact @boundg4) (by decide) (by decide)

def g266 : Edges 16 := [(0,1), (0,9), (0,10), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (8,14), (8,15), (11,2), (12,6), (13,8)]

def g267 : Edges 14 := [(0,1), (0,8), (0,9), (2,3), (4,3), (5,4), (5,6), (6,7), (7,12), (7,13), (10,5), (11,7)]

def g268 : Edges 10 := [(0,1), (2,1), (3,2), (3,4), (4,5), (5,8), (5,9), (6,3), (7,5)]

def g268p5 : Rule (edge g268) :=
  labelled_rule g268 g27 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1)]).get
    7 2 (by exact @boundg27) (by exact @boundg4) (by decide) (by decide)

def g269 : Edges 9 := [(2,1), (2,3), (3,4), (4,7), (4,8), (5,2), (6,4)]

theorem boundg269 : Universal (edge g269) 10 :=
  combine_pieces g269 g233 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg233) (by exact @boundg14) (by decide) (by decide)

def g268p1 : Rule (edge g268) :=
  labelled_rule g268 g269 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg269) (by exact @boundg8) (by decide) (by decide)

def g268p4 : Rule (edge g268) :=
  labelled_rule g268 g31 g234 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    5 5 (by exact @boundg31) (by exact @boundg234) (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 12 :=
  by_window ([g268p5, g268p1, g268p4] : List (Rule (edge g268))).get 12 5 0 (by decide) (by decide)

theorem boundg267 : Universal (edge g267) 16 :=
  combine_pieces g267 g207 g268 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg207) (by exact @boundg268) (by decide) (by decide)

def g266p2 : Rule (edge g266) :=
  labelled_rule g266 g14 g267 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 16 (by exact @boundg14) (by exact @boundg267) (by decide) (by decide)

def g270 : Edges 9 := [(1,0), (2,1), (2,3), (3,4), (4,7), (4,8), (5,2), (6,4)]

theorem boundg270 : Universal (edge g270) 11 := @Round85.boundg38

def g266p3 : Rule (edge g266) :=
  labelled_rule g266 g199 g270 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    9 11 (by exact @boundg199) (by exact @boundg270) (by decide) (by decide)

theorem boundg266 : Universal (edge g266) 25 :=
  by_window ([g266p2, g266p3] : List (Rule (edge g266))).get 25 1 11 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData
