import Sumner_ScoreSeed

namespace SumnerLocal.ThreeArmBounds.Pivot.NearLeaf
open SinkExtension

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]
def g1 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,0)]
def g2 : Edges 1 := []
theorem boundg2 : Universal (edge g2) 1 :=
  linear g2 ([0]).get (by decide) (by decide)

def g3 : Edges 0 := []
theorem boundg3 : Universal (edge g3) 0 :=
  linear g3 ([]).get (by decide) (by decide)

def g4 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,0)]
def g5 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0)]
def g6 : Edges 7 := [(1,0), (1,2), (6,0)]
def g7 : Edges 4 := [(1,0), (1,2), (3,0)]
def g8 : Edges 3 := [(0,1)]
def g9 : Edges 2 := [(0,1)]
theorem boundg9 : Universal (edge g9) 2 :=
  linear g9 ([0, 1]).get (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 3 :=
  combine_pieces g8 g9 g2 ([.inl 0, .inl 1, .inr 0]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g7at0 : Rule (edge g7) :=
  labelled_rule g7 g8 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg8) (by exact @boundg3) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 6 :=
  single g7at0

def g10 : Edges 3 := []
theorem boundg10 : Universal (edge g10) 3 :=
  linear g10 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 7 :=
  combine_pieces g6 g7 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    6 3 (by exact @boundg7) (by exact @boundg10) (by decide) (by decide)

def g5at3 : Rule (edge g5) :=
  labelled_rule g5 g3 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg6) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 14 :=
  single g5at3

def g11 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]
def g12 : Edges 4 := [(1,0), (1,2), (1,3)]
def g12at1 : Rule (edge g12) :=
  labelled_rule g12 g3 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 6 :=
  single g12at1

theorem boundg11 : Universal (edge g11) 10 :=
  combine_pieces g11 g12 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 6 (by exact @boundg12) (by exact @boundg12) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 18 :=
  combine_pieces g4 g5 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    14 10 (by exact @boundg5) (by exact @boundg11) (by decide) (by decide)

def g1at7 : Rule (edge g1) :=
  labelled_rule g1 g3 g4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g13 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g14 : Edges 9 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8)]
def g15 : Edges 8 := [(0,4), (1,2), (1,3), (5,4), (5,6), (5,7)]
def g16 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]
def g17 : Edges 4 := [(1,2), (1,3)]
def g18 : Edges 3 := [(0,1), (0,2)]
def g19 : Edges 2 := []
theorem boundg19 : Universal (edge g19) 2 :=
  linear g19 ([0, 1]).get (by decide) (by decide)

def g18at0 : Rule (edge g18) :=
  labelled_rule g18 g3 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg3) (by exact @boundg19) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 4 :=
  single g18at0

theorem boundg17 : Universal (edge g17) 4 :=
  combine_pieces g17 g18 g2 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

def g16at1 : Rule (edge g16) :=
  labelled_rule g16 g17 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg17) (by exact @boundg3) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 8 :=
  single g16at1

theorem boundg15 : Universal (edge g15) 9 :=
  combine_pieces g15 g16 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg16) (by exact @boundg18) (by decide) (by decide)

def g14at1 : Rule (edge g14) :=
  labelled_rule g14 g15 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg15) (by exact @boundg3) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 18 :=
  single g14at1

def g20 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5)]
def g21 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]
def g22 : Edges 5 := [(0,1)]
theorem boundg22 : Universal (edge g22) 5 :=
  combine_pieces g22 g9 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g21at2 : Rule (edge g21) :=
  labelled_rule g21 g3 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  single g21at2

theorem boundg20 : Universal (edge g20) 10 :=
  combine_pieces g20 g21 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    10 1 (by exact @boundg21) (by exact @boundg2) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 19 :=
  combine_pieces g13 g14 g20 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 6]).get
    18 10 (by exact @boundg14) (by exact @boundg20) (by decide) (by decide)

def g1at0 : Rule (edge g1) :=
  labelled_rule g1 g13 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg13) (by exact @boundg3) (by decide) (by decide)

def g23 : Edges 17 := [(0,16), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]
def g24 : Edges 16 := [(0,15), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g25 : Edges 8 := [(0,7), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6)]
def g26 : Edges 7 := [(0,6), (1,0), (2,3), (2,4), (2,5)]
def g27 : Edges 4 := [(0,1), (0,2), (0,3)]
def g27at0 : Rule (edge g27) :=
  labelled_rule g27 g3 g10 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 6 :=
  single g27at0

def g28 : Edges 3 := [(0,2), (1,0)]
theorem boundg28 : Universal (edge g28) 3 :=
  linear g28 ([1, 0, 2]).get (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 7 :=
  combine_pieces g26 g27 g28 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    6 3 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g25at2 : Rule (edge g25) :=
  labelled_rule g25 g26 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg26) (by exact @boundg3) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 14 :=
  single g25at2

theorem boundg24 : Universal (edge g24) 18 :=
  combine_pieces g24 g25 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    14 10 (by exact @boundg25) (by exact @boundg11) (by decide) (by decide)

def g23at7 : Rule (edge g23) :=
  labelled_rule g23 g3 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg24) (by decide) (by decide)

def g29 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
theorem boundg29 : Universal (edge g29) 19 :=
  combine_pieces g29 g14 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    18 10 (by exact @boundg14) (by exact @boundg21) (by decide) (by decide)

def g23at0 : Rule (edge g23) :=
  labelled_rule g23 g29 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr (.inl 0)]).get
    19 1 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g30 : Edges 16 := [(0,15), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g31 : Edges 12 := [(0,11), (1,0), (2,0), (2,3), (2,7), (4,3), (4,5), (4,6), (8,7), (8,9), (8,10)]
def g32 : Edges 11 := [(0,10), (1,0), (3,2), (3,4), (3,5), (7,6), (7,8), (7,9)]
def g33 : Edges 7 := [(0,6), (1,0), (3,2), (3,4), (3,5)]
theorem boundg33 : Universal (edge g33) 7 :=
  combine_pieces g33 g12 g28 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    6 3 (by exact @boundg12) (by exact @boundg28) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 11 :=
  combine_pieces g32 g12 g33 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg12) (by exact @boundg33) (by decide) (by decide)

def g31at2 : Rule (edge g31) :=
  labelled_rule g31 g3 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 22 :=
  single g31at2

theorem boundg30 : Universal (edge g30) 22 :=
  combine_pieces g30 g31 g27 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 6 (by exact @boundg31) (by exact @boundg27) (by decide) (by decide)

def g23at2 : Rule (edge g23) :=
  labelled_rule g23 g30 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    22 0 (by exact @boundg30) (by exact @boundg3) (by decide) (by decide)

def g34 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,1)]
def g35 : Edges 5 := [(0,1), (0,3), (2,1), (4,3)]
def g36 : Edges 4 := [(1,0), (3,2)]
def g37 : Edges 2 := [(1,0)]
theorem boundg37 : Universal (edge g37) 2 :=
  linear g37 ([1, 0]).get (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 4 :=
  combine_pieces g36 g37 g37 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg37) (by exact @boundg37) (by decide) (by decide)

def g35at0 : Rule (edge g35) :=
  labelled_rule g35 g3 g36 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg36) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 8 :=
  single g35at0

def g38 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,1)]
def g39 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,1)]
def g40 : Edges 7 := [(1,0), (2,3), (2,4), (2,5), (6,1)]
def g41 : Edges 3 := [(1,0), (2,1)]
theorem boundg41 : Universal (edge g41) 3 :=
  linear g41 ([2, 1, 0]).get (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 7 :=
  combine_pieces g40 g27 g41 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    6 3 (by exact @boundg27) (by exact @boundg41) (by decide) (by decide)

def g39at2 : Rule (edge g39) :=
  labelled_rule g39 g40 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg40) (by exact @boundg3) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 14 :=
  single g39at2

theorem boundg38 : Universal (edge g38) 18 :=
  combine_pieces g38 g39 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    14 10 (by exact @boundg39) (by exact @boundg11) (by decide) (by decide)

def g34at7 : Rule (edge g34) :=
  labelled_rule g34 g3 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg38) (by decide) (by decide)

def g42 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,0)]
def g43 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0)]
def g44 : Edges 6 := [(1,2), (1,3), (1,4), (5,0)]
theorem boundg44 : Universal (edge g44) 6 :=
  combine_pieces g44 g27 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    6 2 (by exact @boundg27) (by exact @boundg37) (by decide) (by decide)

def g43at1 : Rule (edge g43) :=
  labelled_rule g43 g44 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg44) (by exact @boundg3) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  single g43at1

theorem boundg42 : Universal (edge g42) 21 :=
  combine_pieces g42 g14 g43 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 6]).get
    18 12 (by exact @boundg14) (by exact @boundg43) (by decide) (by decide)

def g34at0 : Rule (edge g34) :=
  labelled_rule g34 g42 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    21 0 (by exact @boundg42) (by exact @boundg3) (by decide) (by decide)

def g45 : Edges 17 := [(1,0), (1,2), (1,16), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]
def g46 : Edges 16 := [(1,0), (1,2), (1,15), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g47 : Edges 8 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6)]
def g48 : Edges 7 := [(1,0), (1,2), (1,6)]
theorem boundg48 : Universal (edge g48) 7 :=
  combine_pieces g48 g12 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    6 3 (by exact @boundg12) (by exact @boundg10) (by decide) (by decide)

def g47at3 : Rule (edge g47) :=
  labelled_rule g47 g3 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg48) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 14 :=
  single g47at3

theorem boundg46 : Universal (edge g46) 18 :=
  combine_pieces g46 g47 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    14 10 (by exact @boundg47) (by exact @boundg11) (by decide) (by decide)

def g45at7 : Rule (edge g45) :=
  labelled_rule g45 g3 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

def g49 : Edges 16 := [(0,1), (0,15), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g50 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]
def g51 : Edges 6 := [(0,5), (1,2), (1,3), (1,4)]
theorem boundg51 : Universal (edge g51) 6 :=
  combine_pieces g51 g27 g9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    6 2 (by exact @boundg27) (by exact @boundg9) (by decide) (by decide)

def g50at1 : Rule (edge g50) :=
  labelled_rule g50 g51 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg51) (by exact @boundg3) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 12 :=
  single g50at1

theorem boundg49 : Universal (edge g49) 21 :=
  combine_pieces g49 g14 g50 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 6]).get
    18 12 (by exact @boundg14) (by exact @boundg50) (by decide) (by decide)

def g45at0 : Rule (edge g45) :=
  labelled_rule g45 g49 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    21 0 (by exact @boundg49) (by exact @boundg3) (by decide) (by decide)

def g52 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,2)]
def g53 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,2)]
def g54 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2)]
def g55 : Edges 7 := [(1,0), (2,3), (2,4), (2,5)]
def g56 : Edges 3 := [(1,0)]
theorem boundg56 : Universal (edge g56) 3 :=
  combine_pieces g56 g37 g2 ([.inl 0, .inl 1, .inr 0]).get
    2 1 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 7 :=
  combine_pieces g55 g27 g56 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    6 3 (by exact @boundg27) (by exact @boundg56) (by decide) (by decide)

def g54at2 : Rule (edge g54) :=
  labelled_rule g54 g55 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg55) (by exact @boundg3) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 14 :=
  single g54at2

theorem boundg53 : Universal (edge g53) 18 :=
  combine_pieces g53 g54 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    14 10 (by exact @boundg54) (by exact @boundg11) (by decide) (by decide)

def g52at7 : Rule (edge g52) :=
  labelled_rule g52 g3 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg53) (by decide) (by decide)

def g57 : Edges 16 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g58 : Edges 11 := [(1,0), (2,0), (2,3), (2,7), (4,3), (4,5), (4,6), (8,7), (8,9), (8,10)]
def g59 : Edges 10 := [(1,0), (3,2), (3,4), (3,5), (7,6), (7,8), (7,9)]
def g60 : Edges 6 := [(1,0), (3,2), (3,4), (3,5)]
theorem boundg60 : Universal (edge g60) 6 :=
  combine_pieces g60 g12 g37 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 2 (by exact @boundg12) (by exact @boundg37) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 10 :=
  combine_pieces g59 g12 g60 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg12) (by exact @boundg60) (by decide) (by decide)

def g58at2 : Rule (edge g58) :=
  labelled_rule g58 g3 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg59) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 20 :=
  single g58at2

def g61 : Edges 5 := [(0,1), (0,2), (0,3)]
theorem boundg61 : Universal (edge g61) 6 :=
  combine_pieces g61 g27 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    6 1 (by exact @boundg27) (by exact @boundg2) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 20 :=
  combine_pieces g57 g58 g61 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    20 6 (by exact @boundg58) (by exact @boundg61) (by decide) (by decide)

def g52at2 : Rule (edge g52) :=
  labelled_rule g52 g57 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg57) (by exact @boundg3) (by decide) (by decide)

def g62 : Edges 17 := [(1,0), (1,2), (2,16), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]
def g63 : Edges 16 := [(1,0), (1,2), (2,15), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g64 : Edges 8 := [(1,0), (1,2), (2,7), (3,2), (3,4), (3,5), (3,6)]
def g65 : Edges 6 := [(1,0), (2,3), (2,4), (2,5)]
theorem boundg65 : Universal (edge g65) 6 :=
  combine_pieces g65 g27 g37 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 2 (by exact @boundg27) (by exact @boundg37) (by decide) (by decide)

def g64at2 : Rule (edge g64) :=
  labelled_rule g64 g65 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    6 1 (by exact @boundg65) (by exact @boundg2) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 13 :=
  single g64at2

theorem boundg63 : Universal (edge g63) 18 :=
  combine_pieces g63 g64 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    13 10 (by exact @boundg64) (by exact @boundg11) (by decide) (by decide)

def g62at7 : Rule (edge g62) :=
  labelled_rule g62 g3 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg63) (by decide) (by decide)

def g66 : Edges 16 := [(0,1), (1,15), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g67 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5)]
def g68 : Edges 6 := [(0,1), (1,5)]
def g69 : Edges 3 := [(0,1), (1,2)]
theorem boundg69 : Universal (edge g69) 3 :=
  linear g69 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 6 :=
  combine_pieces g68 g69 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    3 3 (by exact @boundg69) (by exact @boundg10) (by decide) (by decide)

def g67at2 : Rule (edge g67) :=
  labelled_rule g67 g3 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg68) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 12 :=
  single g67at2

theorem boundg66 : Universal (edge g66) 21 :=
  combine_pieces g66 g14 g67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 6]).get
    18 12 (by exact @boundg14) (by exact @boundg67) (by decide) (by decide)

def g62at0 : Rule (edge g62) :=
  labelled_rule g62 g66 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    21 0 (by exact @boundg66) (by exact @boundg3) (by decide) (by decide)

def g70 : Edges 15 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
theorem boundg70 : Universal (edge g70) 20 :=
  combine_pieces g70 g58 g27 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 6 (by exact @boundg58) (by exact @boundg27) (by decide) (by decide)

def g62at2 : Rule (edge g62) :=
  labelled_rule g62 g70 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr (.inl 0)]).get
    20 1 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

def g71 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,3)]
def g72 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,3)]
def g73 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,3)]
def g74 : Edges 6 := [(1,0), (1,2)]
def g75 : Edges 3 := [(1,0), (1,2)]
def g75at0 : Rule (edge g75) :=
  labelled_rule g75 g9 g3 ([.inr (.inr ()), .inl 0, .inl 1]).get
    2 0 (by exact @boundg9) (by exact @boundg3) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 4 :=
  single g75at0

theorem boundg74 : Universal (edge g74) 6 :=
  combine_pieces g74 g75 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg75) (by exact @boundg10) (by decide) (by decide)

def g73at3 : Rule (edge g73) :=
  labelled_rule g73 g2 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg2) (by exact @boundg74) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 13 :=
  single g73at3

theorem boundg72 : Universal (edge g72) 18 :=
  combine_pieces g72 g73 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    13 10 (by exact @boundg73) (by exact @boundg11) (by decide) (by decide)

def g71at7 : Rule (edge g71) :=
  labelled_rule g71 g3 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg72) (by decide) (by decide)

def g76 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,2)]
def g77 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2)]
def g77at2 : Rule (edge g77) :=
  labelled_rule g77 g2 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg2) (by exact @boundg22) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 11 :=
  single g77at2

theorem boundg76 : Universal (edge g76) 20 :=
  combine_pieces g76 g14 g77 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 6]).get
    18 11 (by exact @boundg14) (by exact @boundg77) (by decide) (by decide)

def g71at0 : Rule (edge g71) :=
  labelled_rule g71 g76 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg76) (by exact @boundg3) (by decide) (by decide)

def g78 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,16), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]
def g79 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,15), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g80 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7)]
def g81 : Edges 7 := [(1,0), (1,2)]
def g82 : Edges 4 := []
theorem boundg82 : Universal (edge g82) 4 :=
  linear g82 ([0, 1, 2, 3]).get (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 7 :=
  combine_pieces g81 g75 g82 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg75) (by exact @boundg82) (by decide) (by decide)

def g80at3 : Rule (edge g80) :=
  labelled_rule g80 g3 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg81) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 14 :=
  single g80at3

theorem boundg79 : Universal (edge g79) 18 :=
  combine_pieces g79 g80 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    14 10 (by exact @boundg80) (by exact @boundg11) (by decide) (by decide)

def g78at7 : Rule (edge g78) :=
  labelled_rule g78 g3 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg79) (by decide) (by decide)

def g83 : Edges 16 := [(1,0), (2,3), (2,4), (2,5), (2,15), (6,0), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g84 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]
def g84at0 : Rule (edge g84) :=
  labelled_rule g84 g3 g82 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg82) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 8 :=
  single g84at0

theorem boundg83 : Universal (edge g83) 20 :=
  combine_pieces g83 g58 g84 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    20 8 (by exact @boundg58) (by exact @boundg84) (by decide) (by decide)

def g78at2 : Rule (edge g78) :=
  labelled_rule g78 g83 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg83) (by exact @boundg3) (by decide) (by decide)

def g85 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,4)]
def g86 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,4)]
def g87 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,4)]
def g88 : Edges 7 := [(1,0), (1,2), (6,3)]
def g89 : Edges 4 := [(3,0)]
theorem boundg89 : Universal (edge g89) 4 :=
  combine_pieces g89 g37 g19 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg37) (by exact @boundg19) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 7 :=
  combine_pieces g88 g75 g89 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg75) (by exact @boundg89) (by decide) (by decide)

def g87at3 : Rule (edge g87) :=
  labelled_rule g87 g3 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg88) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 14 :=
  single g87at3

theorem boundg86 : Universal (edge g86) 18 :=
  combine_pieces g86 g87 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    14 10 (by exact @boundg87) (by exact @boundg11) (by decide) (by decide)

def g85at7 : Rule (edge g85) :=
  labelled_rule g85 g3 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg86) (by decide) (by decide)

def g90 : Edges 16 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,3)]
def g91 : Edges 5 := [(0,1), (0,2), (0,3), (4,1)]
def g91at0 : Rule (edge g91) :=
  labelled_rule g91 g3 g89 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg89) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 8 :=
  single g91at0

theorem boundg90 : Universal (edge g90) 20 :=
  combine_pieces g90 g58 g91 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    20 8 (by exact @boundg58) (by exact @boundg91) (by decide) (by decide)

def g85at2 : Rule (edge g85) :=
  labelled_rule g85 g90 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg90) (by exact @boundg3) (by decide) (by decide)

def g92 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (4,16), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]
def g93 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (4,15), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g94 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (4,7)]
def g95 : Edges 7 := [(1,0), (1,2), (3,6)]
def g96 : Edges 4 := [(0,3)]
theorem boundg96 : Universal (edge g96) 4 :=
  combine_pieces g96 g9 g19 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg9) (by exact @boundg19) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 7 :=
  combine_pieces g95 g75 g96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg75) (by exact @boundg96) (by decide) (by decide)

def g94at3 : Rule (edge g94) :=
  labelled_rule g94 g3 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg95) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 14 :=
  single g94at3

theorem boundg93 : Universal (edge g93) 18 :=
  combine_pieces g93 g94 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 7]).get
    14 10 (by exact @boundg94) (by exact @boundg11) (by decide) (by decide)

def g92at7 : Rule (edge g92) :=
  labelled_rule g92 g3 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg93) (by decide) (by decide)

def g97 : Edges 16 := [(1,0), (2,3), (2,4), (2,5), (3,15), (6,0), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g98 : Edges 5 := [(0,1), (0,2), (0,3), (1,4)]
def g98at0 : Rule (edge g98) :=
  labelled_rule g98 g3 g96 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg96) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 8 :=
  single g98at0

theorem boundg97 : Universal (edge g97) 20 :=
  combine_pieces g97 g58 g98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    20 8 (by exact @boundg58) (by exact @boundg98) (by decide) (by decide)

def g92at2 : Rule (edge g92) :=
  labelled_rule g92 g97 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg97) (by exact @boundg3) (by decide) (by decide)

def g99 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,7)]
def g100 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g101 : Edges 7 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6)]
def g101at2 : Rule (edge g101) :=
  labelled_rule g101 g65 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg65) (by exact @boundg3) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 12 :=
  single g101at2

theorem boundg100 : Universal (edge g100) 17 :=
  combine_pieces g100 g101 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 10 (by exact @boundg101) (by exact @boundg11) (by decide) (by decide)

def g99at7 : Rule (edge g99) :=
  labelled_rule g99 g2 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0]).get
    1 17 (by exact @boundg2) (by exact @boundg100) (by decide) (by decide)

def g102 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,6)]
def g103 : Edges 10 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,0)]
def g104 : Edges 9 := [(0,4), (1,2), (1,3), (5,4), (5,6), (5,7), (8,0)]
def g105 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (5,0)]
def g106 : Edges 5 := [(1,2), (1,3), (4,0)]
theorem boundg106 : Universal (edge g106) 5 :=
  combine_pieces g106 g18 g37 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1]).get
    4 2 (by exact @boundg18) (by exact @boundg37) (by decide) (by decide)

def g105at1 : Rule (edge g105) :=
  labelled_rule g105 g106 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg106) (by exact @boundg3) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 10 :=
  single g105at1

theorem boundg104 : Universal (edge g104) 10 :=
  combine_pieces g104 g105 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg105) (by exact @boundg18) (by decide) (by decide)

def g103at1 : Rule (edge g103) :=
  labelled_rule g103 g104 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg104) (by exact @boundg3) (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 20 :=
  single g103at1

theorem boundg102 : Universal (edge g102) 20 :=
  combine_pieces g102 g103 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    20 10 (by exact @boundg103) (by exact @boundg21) (by decide) (by decide)

def g99at0 : Rule (edge g99) :=
  labelled_rule g99 g102 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg102) (by exact @boundg3) (by decide) (by decide)

def g107 : Edges 16 := [(2,1), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,6)]
def g108 : Edges 11 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (7,8), (7,9), (10,1)]
def g109 : Edges 9 := [(2,1), (2,3), (2,4), (6,5), (6,7), (6,8)]
def g110 : Edges 5 := [(2,1), (2,3), (2,4)]
theorem boundg110 : Universal (edge g110) 6 :=
  combine_pieces g110 g12 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg12) (by exact @boundg2) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 10 :=
  combine_pieces g109 g12 g110 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg12) (by exact @boundg110) (by decide) (by decide)

def g108at1 : Rule (edge g108) :=
  labelled_rule g108 g2 g109 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg2) (by exact @boundg109) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 21 :=
  single g108at1

def g111 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]
def g111at1 : Rule (edge g111) :=
  labelled_rule g111 g3 g82 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg82) (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 8 :=
  single g111at1

theorem boundg107 : Universal (edge g107) 21 :=
  combine_pieces g107 g108 g111 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    21 8 (by exact @boundg108) (by exact @boundg111) (by decide) (by decide)

def g99at1 : Rule (edge g99) :=
  labelled_rule g99 g3 g107 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 21 (by exact @boundg3) (by exact @boundg107) (by decide) (by decide)

def g112 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (7,16), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]
def g113 : Edges 5 := [(1,0), (1,2), (3,2), (4,0)]
def g114 : Edges 4 := [(0,1), (2,1)]
def g115 : Edges 3 := [(0,1), (2,1)]
def g115at0 : Rule (edge g115) :=
  labelled_rule g115 g3 g37 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg3) (by exact @boundg37) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 4 :=
  single g115at0

theorem boundg114 : Universal (edge g114) 4 :=
  combine_pieces g114 g115 g2 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg115) (by exact @boundg2) (by decide) (by decide)

def g113at0 : Rule (edge g113) :=
  labelled_rule g113 g114 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg114) (by exact @boundg3) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 8 :=
  single g113at0

def g116 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g117 : Edges 9 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]
def g118 : Edges 5 := [(1,0), (1,2), (1,3)]
theorem boundg118 : Universal (edge g118) 6 :=
  combine_pieces g118 g12 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    6 1 (by exact @boundg12) (by exact @boundg2) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 10 :=
  combine_pieces g117 g12 g118 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg12) (by exact @boundg118) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 17 :=
  combine_pieces g116 g101 g117 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 10 (by exact @boundg101) (by exact @boundg117) (by decide) (by decide)

def g112at7 : Rule (edge g112) :=
  labelled_rule g112 g3 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg3) (by exact @boundg116) (by decide) (by decide)

def g119 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (6,15), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g120 : Edges 10 := [(0,1), (0,5), (0,9), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8)]
def g120at0 : Rule (edge g120) :=
  labelled_rule g120 g3 g117 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg117) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 20 :=
  single g120at0

theorem boundg119 : Universal (edge g119) 20 :=
  combine_pieces g119 g120 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    20 10 (by exact @boundg120) (by exact @boundg21) (by decide) (by decide)

def g112at0 : Rule (edge g112) :=
  labelled_rule g112 g119 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg119) (by exact @boundg3) (by decide) (by decide)

def g121 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,8)]
def g122 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,7)]
def g123 : Edges 9 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,0)]
def g124 : Edges 5 := [(1,0), (1,2), (1,3), (4,0)]
def g125 : Edges 4 := [(0,1), (0,2)]
theorem boundg125 : Universal (edge g125) 4 :=
  combine_pieces g125 g18 g2 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

def g124at0 : Rule (edge g124) :=
  labelled_rule g124 g125 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg125) (by exact @boundg3) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 8 :=
  single g124at0

theorem boundg123 : Universal (edge g123) 11 :=
  combine_pieces g123 g124 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4]).get
    8 6 (by exact @boundg124) (by exact @boundg12) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 18 :=
  combine_pieces g122 g101 g123 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg101) (by exact @boundg123) (by decide) (by decide)

def g121at7 : Rule (edge g121) :=
  labelled_rule g121 g3 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg122) (by decide) (by decide)

def g126 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,7)]
def g127 : Edges 10 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,1)]
def g128 : Edges 9 := [(0,4), (1,2), (1,3), (5,4), (5,6), (5,7)]
theorem boundg128 : Universal (edge g128) 9 :=
  combine_pieces g128 g16 g125 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 4 (by exact @boundg16) (by exact @boundg125) (by decide) (by decide)

def g127at1 : Rule (edge g127) :=
  labelled_rule g127 g128 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg128) (by exact @boundg3) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 18 :=
  single g127at1

theorem boundg126 : Universal (edge g126) 20 :=
  combine_pieces g126 g127 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 10 (by exact @boundg127) (by exact @boundg21) (by decide) (by decide)

def g121at0 : Rule (edge g121) :=
  labelled_rule g121 g126 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg126) (by exact @boundg3) (by decide) (by decide)

def g129 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (8,16), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15)]
def g130 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,15), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g131 : Edges 9 := [(0,8), (1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]
def g132 : Edges 5 := [(0,4), (1,0), (1,2), (1,3)]
def g132at1 : Rule (edge g132) :=
  labelled_rule g132 g3 g96 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg96) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 8 :=
  single g132at1

theorem boundg131 : Universal (edge g131) 11 :=
  combine_pieces g131 g132 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4]).get
    8 6 (by exact @boundg132) (by exact @boundg12) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 18 :=
  combine_pieces g130 g101 g131 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg101) (by exact @boundg131) (by decide) (by decide)

def g129at7 : Rule (edge g129) :=
  labelled_rule g129 g3 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg130) (by decide) (by decide)

def g133 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (7,15), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14)]
def g134 : Edges 10 := [(0,1), (0,5), (1,9), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8)]
def g134at1 : Rule (edge g134) :=
  labelled_rule g134 g15 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0)]).get
    9 1 (by exact @boundg15) (by exact @boundg2) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 19 :=
  single g134at1

theorem boundg133 : Universal (edge g133) 20 :=
  combine_pieces g133 g134 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    19 10 (by exact @boundg134) (by exact @boundg21) (by decide) (by decide)

def g129at0 : Rule (edge g129) :=
  labelled_rule g129 g133 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg133) (by exact @boundg3) (by decide) (by decide)

def g135 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,9)]
def g136 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,8)]
def g137 : Edges 9 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,1)]
def g138 : Edges 5 := [(1,0), (1,2), (1,3), (4,1)]
def g138at1 : Rule (edge g138) :=
  labelled_rule g138 g2 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 3 (by exact @boundg2) (by exact @boundg10) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 7 :=
  single g138at1

theorem boundg137 : Universal (edge g137) 11 :=
  combine_pieces g137 g138 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4]).get
    7 6 (by exact @boundg138) (by exact @boundg12) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 18 :=
  combine_pieces g136 g101 g137 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg101) (by exact @boundg137) (by decide) (by decide)

def g135at7 : Rule (edge g135) :=
  labelled_rule g135 g3 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg136) (by decide) (by decide)

def g139 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,8)]
def g140 : Edges 10 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,2)]
def g141 : Edges 9 := [(0,4), (1,2), (1,3), (5,4), (5,6), (5,7), (8,1)]
def g142 : Edges 4 := [(0,1), (0,2), (3,0)]
def g142at0 : Rule (edge g142) :=
  labelled_rule g142 g2 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg2) (by exact @boundg19) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 5 :=
  single g142at0

theorem boundg141 : Universal (edge g141) 10 :=
  combine_pieces g141 g16 g142 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 5 (by exact @boundg16) (by exact @boundg142) (by decide) (by decide)

def g140at1 : Rule (edge g140) :=
  labelled_rule g140 g141 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg141) (by exact @boundg3) (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 20 :=
  single g140at1

theorem boundg139 : Universal (edge g139) 20 :=
  combine_pieces g139 g140 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    20 10 (by exact @boundg140) (by exact @boundg21) (by decide) (by decide)

def g135at0 : Rule (edge g135) :=
  labelled_rule g135 g139 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg139) (by exact @boundg3) (by decide) (by decide)

def g143 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (9,16), (13,12), (13,14), (13,15)]
def g144 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (8,15), (12,11), (12,13), (12,14)]
def g145 : Edges 9 := [(1,0), (1,2), (1,3), (1,8), (5,4), (5,6), (5,7)]
theorem boundg145 : Universal (edge g145) 11 :=
  combine_pieces g145 g111 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4]).get
    8 6 (by exact @boundg111) (by exact @boundg12) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 18 :=
  combine_pieces g144 g101 g145 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg101) (by exact @boundg145) (by decide) (by decide)

def g143at7 : Rule (edge g143) :=
  labelled_rule g143 g3 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg144) (by decide) (by decide)

def g146 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (8,15), (12,11), (12,13), (12,14)]
def g147 : Edges 10 := [(0,1), (0,5), (2,1), (2,3), (2,4), (2,9), (6,5), (6,7), (6,8)]
def g148 : Edges 9 := [(0,1), (0,4), (5,4), (5,6), (5,7)]
def g149 : Edges 6 := [(0,1), (0,2), (3,2), (3,4), (3,5)]
def g150 : Edges 5 := [(0,1), (2,3), (2,4)]
theorem boundg150 : Universal (edge g150) 5 :=
  combine_pieces g150 g18 g9 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg18) (by exact @boundg9) (by decide) (by decide)

def g149at2 : Rule (edge g149) :=
  labelled_rule g149 g150 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg150) (by exact @boundg3) (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 10 :=
  single g149at2

theorem boundg148 : Universal (edge g148) 10 :=
  combine_pieces g148 g149 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    10 3 (by exact @boundg149) (by exact @boundg10) (by decide) (by decide)

def g147at2 : Rule (edge g147) :=
  labelled_rule g147 g3 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg148) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 20 :=
  single g147at2

theorem boundg146 : Universal (edge g146) 20 :=
  combine_pieces g146 g147 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    20 10 (by exact @boundg147) (by exact @boundg21) (by decide) (by decide)

def g143at0 : Rule (edge g143) :=
  labelled_rule g143 g146 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg146) (by exact @boundg3) (by decide) (by decide)

def g151 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (13,14), (13,15), (16,10)]
def g152 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,9)]
def g153 : Edges 9 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,2)]
def g154 : Edges 5 := [(1,0), (1,2), (1,3), (4,2)]
def g155 : Edges 4 := [(3,1)]
def g156 : Edges 3 := [(2,0)]
theorem boundg156 : Universal (edge g156) 3 :=
  combine_pieces g156 g37 g2 ([.inl 0, .inr 0, .inl 1]).get
    2 1 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 4 :=
  combine_pieces g155 g2 g156 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg2) (by exact @boundg156) (by decide) (by decide)

def g154at1 : Rule (edge g154) :=
  labelled_rule g154 g3 g155 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg155) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 8 :=
  single g154at1

theorem boundg153 : Universal (edge g153) 11 :=
  combine_pieces g153 g154 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4]).get
    8 6 (by exact @boundg154) (by exact @boundg12) (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 18 :=
  combine_pieces g152 g101 g153 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg101) (by exact @boundg153) (by decide) (by decide)

def g151at7 : Rule (edge g151) :=
  labelled_rule g151 g3 g152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg152) (by decide) (by decide)

def g157 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,9)]
def g158 : Edges 10 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,3)]
def g159 : Edges 9 := [(0,1), (0,4), (5,4), (5,6), (5,7), (8,2)]
theorem boundg159 : Universal (edge g159) 10 :=
  combine_pieces g159 g149 g156 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    10 3 (by exact @boundg149) (by exact @boundg156) (by decide) (by decide)

def g158at2 : Rule (edge g158) :=
  labelled_rule g158 g3 g159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg159) (by decide) (by decide)

theorem boundg158 : Universal (edge g158) 20 :=
  single g158at2

theorem boundg157 : Universal (edge g157) 20 :=
  combine_pieces g157 g158 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    20 10 (by exact @boundg158) (by exact @boundg21) (by decide) (by decide)

def g151at0 : Rule (edge g151) :=
  labelled_rule g151 g157 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg157) (by exact @boundg3) (by decide) (by decide)

def g160 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (10,16), (13,12), (13,14), (13,15)]
def g161 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (9,15), (12,11), (12,13), (12,14)]
def g162 : Edges 9 := [(1,0), (1,2), (1,3), (2,8), (5,4), (5,6), (5,7)]
def g163 : Edges 5 := [(1,0), (1,2), (1,3), (2,4)]
def g164 : Edges 4 := [(1,3)]
def g165 : Edges 3 := [(0,2)]
theorem boundg165 : Universal (edge g165) 3 :=
  combine_pieces g165 g9 g2 ([.inl 0, .inr 0, .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 4 :=
  combine_pieces g164 g2 g165 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg2) (by exact @boundg165) (by decide) (by decide)

def g163at1 : Rule (edge g163) :=
  labelled_rule g163 g3 g164 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg164) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 8 :=
  single g163at1

theorem boundg162 : Universal (edge g162) 11 :=
  combine_pieces g162 g163 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4]).get
    8 6 (by exact @boundg163) (by exact @boundg12) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 18 :=
  combine_pieces g161 g101 g162 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg101) (by exact @boundg162) (by decide) (by decide)

def g160at7 : Rule (edge g160) :=
  labelled_rule g160 g3 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg161) (by decide) (by decide)

def g166 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,7), (6,11), (8,7), (8,9), (8,10), (9,15), (12,11), (12,13), (12,14)]
def g167 : Edges 10 := [(0,1), (0,5), (2,1), (2,3), (2,4), (3,9), (6,5), (6,7), (6,8)]
def g168 : Edges 9 := [(0,4), (1,2), (1,3), (2,8), (5,4), (5,6), (5,7)]
def g169 : Edges 4 := [(0,1), (0,2), (1,3)]
def g169at1 : Rule (edge g169) :=
  labelled_rule g169 g9 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0)]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 5 :=
  single g169at1

theorem boundg168 : Universal (edge g168) 10 :=
  combine_pieces g168 g16 g169 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 5 (by exact @boundg16) (by exact @boundg169) (by decide) (by decide)

def g167at1 : Rule (edge g167) :=
  labelled_rule g167 g168 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg168) (by exact @boundg3) (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 20 :=
  single g167at1

theorem boundg166 : Universal (edge g166) 20 :=
  combine_pieces g166 g167 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    20 10 (by exact @boundg167) (by exact @boundg21) (by decide) (by decide)

def g160at0 : Rule (edge g160) :=
  labelled_rule g160 g166 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg166) (by exact @boundg3) (by decide) (by decide)


end SumnerLocal.ThreeArmBounds.Pivot.NearLeaf
