import Sumner_PivotPieces

namespace SumnerLocal.ThreeArmBounds.Pivot.Ledger
open SinkExtension

/- Generated from the 38 labelled rows of round 32. Each role map and
each original edge is checked in the kernel. Rebuild with make_certificates.py. -/

def g0 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,0), (6,0)]
def g1 : Edges 3 := []
theorem piece1 : Universal (edge g1) 3 :=
  linear g1 ([0, 1, 2]).get (by decide) (by decide)

def rule0at0 : Rule (edge g0) :=
  labelled_rule g0 g1 g1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @piece1) (by exact @piece1) (by decide) (by decide)

/-- Row 1 of remaining.csv. Sumner asks for 12 vertices. -/
theorem case01 : Universal (edge g0) 11 :=
  single rule0at0

def g2 : Edges 7 := [(0,1), (0,2), (0,3), (1,4), (5,4), (6,4)]
def g3 : Edges 0 := []
theorem piece3 : Universal (edge g3) 0 :=
  linear g3 ([]).get (by decide) (by decide)

def g4 : Edges 6 := [(0,3), (4,3), (5,3)]
def g5 : Edges 4 := [(0,1), (2,1), (3,1)]
def rule5at1 : Rule (edge g5) :=
  labelled_rule g5 g1 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2]).get
    3 0 (by exact @piece1) (by exact @piece3) (by decide) (by decide)

theorem piece5 : Universal (edge g5) 6 :=
  single rule5at1

def g6 : Edges 2 := []
theorem piece6 : Universal (edge g6) 2 :=
  linear g6 ([0, 1]).get (by decide) (by decide)

theorem piece4 : Universal (edge g4) 6 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3]).get
    6 2 (by exact @piece5) (by exact @piece6) (by decide) (by decide)

def rule2at0 : Rule (edge g2) :=
  labelled_rule g2 g3 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @piece3) (by exact @piece4) (by decide) (by decide)

def g7 : Edges 3 := [(0,1), (0,2)]
def rule7at0 : Rule (edge g7) :=
  labelled_rule g7 g3 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @piece3) (by exact @piece6) (by decide) (by decide)

theorem piece7 : Universal (edge g7) 4 :=
  single rule7at0

def g8 : Edges 3 := [(1,0), (2,0)]
def rule8at0 : Rule (edge g8) :=
  labelled_rule g8 g6 g3 ([.inr (.inr ()), .inl 0, .inl 1]).get
    2 0 (by exact @piece6) (by exact @piece3) (by decide) (by decide)

theorem piece8 : Universal (edge g8) 4 :=
  single rule8at0

def rule2at1 : Rule (edge g2) :=
  labelled_rule g2 g7 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @piece7) (by exact @piece8) (by decide) (by decide)

def g9 : Edges 6 := [(0,1), (0,2), (0,3)]
def g10 : Edges 4 := [(0,1), (0,2), (0,3)]
def rule10at0 : Rule (edge g10) :=
  labelled_rule g10 g3 g1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @piece3) (by exact @piece1) (by decide) (by decide)

theorem piece10 : Universal (edge g10) 6 :=
  single rule10at0

theorem piece9 : Universal (edge g9) 6 :=
  combine_pieces g9 g10 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    6 2 (by exact @piece10) (by exact @piece6) (by decide) (by decide)

def rule2at4 : Rule (edge g2) :=
  labelled_rule g2 g9 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @piece9) (by exact @piece3) (by decide) (by decide)

/-- Row 2 of remaining.csv. Sumner asks for 12 vertices. -/
theorem case02 : Universal (edge g2) 9 :=
  by_search ([rule2at0, rule2at1, rule2at4] : List (Rule (edge g2))).get 9 [3, 5]
    (by decide) (by decide)

def g11 : Edges 8 := [(0,1), (0,2), (0,3), (4,0), (5,0), (6,0), (7,0)]
def g12 : Edges 4 := []
theorem piece12 : Universal (edge g12) 4 :=
  linear g12 ([0, 1, 2, 3]).get (by decide) (by decide)

def rule11at0 : Rule (edge g11) :=
  labelled_rule g11 g12 g1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @piece12) (by exact @piece1) (by decide) (by decide)

/-- Row 3 of remaining.csv. Sumner asks for 14 vertices. -/
theorem case03 : Universal (edge g11) 13 :=
  single rule11at0

def g13 : Edges 8 := [(0,1), (0,2), (0,3), (1,4), (5,4), (6,4), (7,4)]
def g14 : Edges 7 := [(0,3), (4,3), (5,3), (6,3)]
def g15 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]
def rule15at1 : Rule (edge g15) :=
  labelled_rule g15 g12 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @piece12) (by exact @piece3) (by decide) (by decide)

theorem piece15 : Universal (edge g15) 8 :=
  single rule15at1

theorem piece14 : Universal (edge g14) 8 :=
  combine_pieces g14 g15 g6 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 2 (by exact @piece15) (by exact @piece6) (by decide) (by decide)

def rule13at0 : Rule (edge g13) :=
  labelled_rule g13 g3 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @piece3) (by exact @piece14) (by decide) (by decide)

def g16 : Edges 4 := [(1,0), (2,0), (3,0)]
def rule16at0 : Rule (edge g16) :=
  labelled_rule g16 g1 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @piece1) (by exact @piece3) (by decide) (by decide)

theorem piece16 : Universal (edge g16) 6 :=
  single rule16at0

def rule13at1 : Rule (edge g13) :=
  labelled_rule g13 g7 g16 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 6 (by exact @piece7) (by exact @piece16) (by decide) (by decide)

/-- Row 4 of remaining.csv. Sumner asks for 14 vertices. -/
theorem case04 : Universal (edge g13) 12 :=
  by_window ([rule13at0, rule13at1] : List (Rule (edge g13))).get 12 0 6
    (by decide) (by decide)

def g17 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0), (7,0)]
def rule17at0 : Rule (edge g17) :=
  labelled_rule g17 g1 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @piece1) (by exact @piece12) (by decide) (by decide)

/-- Row 5 of remaining.csv. Sumner asks for 14 vertices. -/
theorem case05 : Universal (edge g17) 13 :=
  single rule17at0

def g18 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5), (7,5)]
def rule18at1 : Rule (edge g18) :=
  labelled_rule g18 g10 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    6 4 (by exact @piece10) (by exact @piece8) (by decide) (by decide)

def g19 : Edges 7 := [(0,1), (0,2), (0,3), (0,4)]
def g20 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]
def rule20at0 : Rule (edge g20) :=
  labelled_rule g20 g3 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @piece3) (by exact @piece12) (by decide) (by decide)

theorem piece20 : Universal (edge g20) 8 :=
  single rule20at0

theorem piece19 : Universal (edge g19) 8 :=
  combine_pieces g19 g20 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    8 2 (by exact @piece20) (by exact @piece6) (by decide) (by decide)

def rule18at5 : Rule (edge g18) :=
  labelled_rule g18 g19 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    8 0 (by exact @piece19) (by exact @piece3) (by decide) (by decide)

/-- Row 6 of remaining.csv. Sumner asks for 14 vertices. -/
theorem case06 : Universal (edge g18) 12 :=
  by_window ([rule18at1, rule18at5] : List (Rule (edge g18))).get 12 6 0
    (by decide) (by decide)

def g21 : Edges 9 := [(0,1), (0,2), (0,3), (4,0), (5,0), (6,0), (7,0), (8,0)]
def g22 : Edges 5 := []
theorem piece22 : Universal (edge g22) 5 :=
  linear g22 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def rule21at0 : Rule (edge g21) :=
  labelled_rule g21 g22 g1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @piece22) (by exact @piece1) (by decide) (by decide)

/-- Row 7 of remaining.csv. Sumner asks for 16 vertices. -/
theorem case07 : Universal (edge g21) 15 :=
  single rule21at0

def g23 : Edges 9 := [(0,1), (0,2), (0,3), (1,4), (5,4), (6,4), (7,4), (8,4)]
def g24 : Edges 8 := [(0,1), (0,2), (0,3)]
theorem piece24 : Universal (edge g24) 8 :=
  combine_pieces g24 g10 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @piece10) (by exact @piece12) (by decide) (by decide)

def rule23at4 : Rule (edge g23) :=
  labelled_rule g23 g24 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @piece24) (by exact @piece3) (by decide) (by decide)

/-- Row 8 of remaining.csv. Sumner asks for 16 vertices. -/
theorem case08 : Universal (edge g23) 16 :=
  single rule23at4

def g25 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0), (7,0), (8,0)]
def rule25at0 : Rule (edge g25) :=
  labelled_rule g25 g12 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @piece12) (by exact @piece12) (by decide) (by decide)

/-- Row 9 of remaining.csv. Sumner asks for 16 vertices. -/
theorem case09 : Universal (edge g25) 15 :=
  single rule25at0

def g26 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5), (7,5), (8,5)]
def g27 : Edges 8 := [(0,4), (5,4), (6,4), (7,4)]
theorem piece27 : Universal (edge g27) 8 :=
  combine_pieces g27 g15 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 3 (by exact @piece15) (by exact @piece1) (by decide) (by decide)

def rule26at0 : Rule (edge g26) :=
  labelled_rule g26 g3 g27 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @piece3) (by exact @piece27) (by decide) (by decide)

def rule26at1 : Rule (edge g26) :=
  labelled_rule g26 g10 g16 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 6 (by exact @piece10) (by exact @piece16) (by decide) (by decide)

def g28 : Edges 8 := [(0,1), (0,2), (0,3), (0,4)]
theorem piece28 : Universal (edge g28) 8 :=
  combine_pieces g28 g20 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @piece20) (by exact @piece1) (by decide) (by decide)

def rule26at5 : Rule (edge g26) :=
  labelled_rule g26 g28 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @piece28) (by exact @piece3) (by decide) (by decide)

/-- Row 10 of remaining.csv. Sumner asks for 16 vertices. -/
theorem case10 : Universal (edge g26) 13 :=
  by_search ([rule26at0, rule26at1, rule26at5] : List (Rule (edge g26))).get 13 [5, 7]
    (by decide) (by decide)

def g29 : Edges 9 := [(0,1), (0,2), (0,3), (4,0), (4,8), (5,0), (6,0), (7,0)]
def g30 : Edges 5 := [(0,4)]
def g31 : Edges 2 := [(0,1)]
theorem piece31 : Universal (edge g31) 2 :=
  linear g31 ([0, 1]).get (by decide) (by decide)

theorem piece30 : Universal (edge g30) 5 :=
  combine_pieces g30 g31 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @piece31) (by exact @piece1) (by decide) (by decide)

def rule29at0 : Rule (edge g29) :=
  labelled_rule g29 g30 g1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @piece30) (by exact @piece1) (by decide) (by decide)

/-- Row 11 of remaining.csv. Sumner asks for 16 vertices. -/
theorem case11 : Universal (edge g29) 15 :=
  single rule29at0

def g32 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,0), (7,0), (8,0)]
def rule32at0 : Rule (edge g32) :=
  labelled_rule g32 g1 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @piece1) (by exact @piece22) (by decide) (by decide)

/-- Row 12 of remaining.csv. Sumner asks for 16 vertices. -/
theorem case12 : Universal (edge g32) 15 :=
  single rule32at0

def g33 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0), (7,0), (8,1)]
def g34 : Edges 5 := [(4,0)]
def g35 : Edges 2 := [(1,0)]
theorem piece35 : Universal (edge g35) 2 :=
  linear g35 ([1, 0]).get (by decide) (by decide)

theorem piece34 : Universal (edge g34) 5 :=
  combine_pieces g34 g35 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @piece35) (by exact @piece1) (by decide) (by decide)

def rule33at0 : Rule (edge g33) :=
  labelled_rule g33 g1 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @piece1) (by exact @piece34) (by decide) (by decide)

/-- Row 13 of remaining.csv. Sumner asks for 16 vertices. -/
theorem case13 : Universal (edge g33) 15 :=
  single rule33at0

def g36 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,6), (7,6), (8,6)]
def rule36at1 : Rule (edge g36) :=
  labelled_rule g36 g20 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    8 4 (by exact @piece20) (by exact @piece8) (by decide) (by decide)

def g37 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (0,5)]
def g38 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]
def rule38at0 : Rule (edge g38) :=
  labelled_rule g38 g3 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @piece3) (by exact @piece22) (by decide) (by decide)

theorem piece38 : Universal (edge g38) 10 :=
  single rule38at0

theorem piece37 : Universal (edge g37) 10 :=
  combine_pieces g37 g38 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    10 2 (by exact @piece38) (by exact @piece6) (by decide) (by decide)

def rule36at6 : Rule (edge g36) :=
  labelled_rule g36 g37 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7]).get
    10 0 (by exact @piece37) (by exact @piece3) (by decide) (by decide)

/-- Row 14 of remaining.csv. Sumner asks for 16 vertices. -/
theorem case14 : Universal (edge g36) 16 :=
  by_window ([rule36at1, rule36at6] : List (Rule (edge g36))).get 16 8 0
    (by decide) (by decide)

def g39 : Edges 10 := [(0,1), (0,2), (0,3), (4,0), (5,0), (6,0), (7,0), (8,0), (9,0)]
def g40 : Edges 6 := []
theorem piece40 : Universal (edge g40) 6 :=
  linear g40 ([0, 1, 2, 3, 4, 5]).get (by decide) (by decide)

def rule39at0 : Rule (edge g39) :=
  labelled_rule g39 g40 g1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @piece40) (by exact @piece1) (by decide) (by decide)

/-- Row 15 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case15 : Universal (edge g39) 17 :=
  single rule39at0

def g41 : Edges 10 := [(0,1), (0,2), (0,3), (1,4), (5,4), (6,4), (7,4), (8,4), (9,4)]
def g42 : Edges 9 := [(0,1), (0,2), (0,3)]
theorem piece42 : Universal (edge g42) 9 :=
  combine_pieces g42 g10 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @piece10) (by exact @piece22) (by decide) (by decide)

def rule41at4 : Rule (edge g41) :=
  labelled_rule g41 g42 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @piece42) (by exact @piece3) (by decide) (by decide)

/-- Row 16 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case16 : Universal (edge g41) 18 :=
  single rule41at4

def g43 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0), (7,0), (8,0), (9,0)]
def rule43at0 : Rule (edge g43) :=
  labelled_rule g43 g22 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @piece22) (by exact @piece12) (by decide) (by decide)

/-- Row 17 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case17 : Universal (edge g43) 17 :=
  single rule43at0

def g44 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5), (7,5), (8,5), (9,5)]
def g45 : Edges 9 := [(0,4), (5,4), (6,4), (7,4), (8,4)]
def g46 : Edges 6 := [(0,1), (2,1), (3,1), (4,1), (5,1)]
def rule46at1 : Rule (edge g46) :=
  labelled_rule g46 g22 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @piece22) (by exact @piece3) (by decide) (by decide)

theorem piece46 : Universal (edge g46) 10 :=
  single rule46at1

theorem piece45 : Universal (edge g45) 10 :=
  combine_pieces g45 g46 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 3 (by exact @piece46) (by exact @piece1) (by decide) (by decide)

def rule44at0 : Rule (edge g44) :=
  labelled_rule g44 g3 g45 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @piece3) (by exact @piece45) (by decide) (by decide)

def g47 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]
def rule47at0 : Rule (edge g47) :=
  labelled_rule g47 g12 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @piece12) (by exact @piece3) (by decide) (by decide)

theorem piece47 : Universal (edge g47) 8 :=
  single rule47at0

def rule44at1 : Rule (edge g44) :=
  labelled_rule g44 g10 g47 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @piece10) (by exact @piece47) (by decide) (by decide)

/-- Row 18 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case18 : Universal (edge g44) 16 :=
  by_window ([rule44at0, rule44at1] : List (Rule (edge g44))).get 16 0 8
    (by decide) (by decide)

def g48 : Edges 10 := [(0,1), (0,2), (0,3), (4,0), (4,9), (5,0), (6,0), (7,0), (8,0)]
def g49 : Edges 6 := [(0,5)]
theorem piece49 : Universal (edge g49) 6 :=
  combine_pieces g49 g31 g12 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]).get
    2 4 (by exact @piece31) (by exact @piece12) (by decide) (by decide)

def rule48at0 : Rule (edge g48) :=
  labelled_rule g48 g49 g1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @piece49) (by exact @piece1) (by decide) (by decide)

/-- Row 19 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case19 : Universal (edge g48) 17 :=
  single rule48at0

def g50 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,0), (7,0), (8,0), (9,0)]
def rule50at0 : Rule (edge g50) :=
  labelled_rule g50 g12 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @piece12) (by exact @piece22) (by decide) (by decide)

/-- Row 20 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case20 : Universal (edge g50) 17 :=
  single rule50at0

def g51 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0), (7,0), (8,0), (9,1)]
def rule51at0 : Rule (edge g51) :=
  labelled_rule g51 g12 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4)]).get
    4 5 (by exact @piece12) (by exact @piece34) (by decide) (by decide)

/-- Row 21 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case21 : Universal (edge g51) 17 :=
  single rule51at0

def g52 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,9), (5,0), (6,0), (7,0), (8,0)]
def rule52at0 : Rule (edge g52) :=
  labelled_rule g52 g12 g30 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4)]).get
    4 5 (by exact @piece12) (by exact @piece30) (by decide) (by decide)

/-- Row 22 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case22 : Universal (edge g52) 17 :=
  single rule52at0

def g53 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,5), (7,5), (8,5), (9,5)]
def rule53at5 : Rule (edge g53) :=
  labelled_rule g53 g12 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @piece12) (by exact @piece20) (by decide) (by decide)

def rule53at0 : Rule (edge g53) :=
  labelled_rule g53 g47 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @piece47) (by exact @piece12) (by decide) (by decide)

/-- Row 23 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case23 : Universal (edge g53) 16 :=
  by_window ([rule53at5, rule53at0] : List (Rule (edge g53))).get 16 4 4
    (by decide) (by decide)

def g54 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0), (7,0), (8,0), (9,5)]
def rule54at0 : Rule (edge g54) :=
  labelled_rule g54 g34 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @piece34) (by exact @piece12) (by decide) (by decide)

/-- Row 24 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case24 : Universal (edge g54) 17 :=
  single rule54at0

def g55 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,1), (7,5), (8,5), (9,5)]
def g56 : Edges 9 := [(0,4), (5,0), (6,4), (7,4), (8,4)]
def g57 : Edges 6 := [(0,1), (2,0), (3,1), (4,1), (5,1)]
def g58 : Edges 5 := [(1,0)]
theorem piece58 : Universal (edge g58) 5 :=
  combine_pieces g58 g35 g1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @piece35) (by exact @piece1) (by decide) (by decide)

def rule57at1 : Rule (edge g57) :=
  labelled_rule g57 g58 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @piece58) (by exact @piece3) (by decide) (by decide)

theorem piece57 : Universal (edge g57) 10 :=
  single rule57at1

theorem piece56 : Universal (edge g56) 10 :=
  combine_pieces g56 g57 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 3 (by exact @piece57) (by exact @piece1) (by decide) (by decide)

def rule55at0 : Rule (edge g55) :=
  labelled_rule g55 g3 g56 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @piece3) (by exact @piece56) (by decide) (by decide)

def g59 : Edges 5 := [(0,1), (0,2), (0,3)]
def g60 : Edges 1 := []
theorem piece60 : Universal (edge g60) 1 :=
  linear g60 ([0]).get (by decide) (by decide)

theorem piece59 : Universal (edge g59) 6 :=
  combine_pieces g59 g10 g60 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    6 1 (by exact @piece10) (by exact @piece60) (by decide) (by decide)

def rule55at1 : Rule (edge g55) :=
  labelled_rule g55 g59 g16 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 6 (by exact @piece59) (by exact @piece16) (by decide) (by decide)

def g61 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,1)]
def g62 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (5,1)]
def rule62at0 : Rule (edge g62) :=
  labelled_rule g62 g3 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @piece3) (by exact @piece34) (by decide) (by decide)

theorem piece62 : Universal (edge g62) 10 :=
  single rule62at0

theorem piece61 : Universal (edge g61) 10 :=
  combine_pieces g61 g62 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @piece62) (by exact @piece1) (by decide) (by decide)

def rule55at5 : Rule (edge g55) :=
  labelled_rule g55 g61 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @piece61) (by exact @piece3) (by decide) (by decide)

/-- Row 25 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case25 : Universal (edge g55) 15 :=
  by_search ([rule55at0, rule55at1, rule55at5] : List (Rule (edge g55))).get 15 [5, 9]
    (by decide) (by decide)

def g63 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,6), (5,0), (7,6), (8,6), (9,6)]
def rule63at0 : Rule (edge g63) :=
  labelled_rule g63 g60 g27 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @piece60) (by exact @piece27) (by decide) (by decide)

def g64 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]
def rule64at0 : Rule (edge g64) :=
  labelled_rule g64 g60 g1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 3 (by exact @piece60) (by exact @piece1) (by decide) (by decide)

theorem piece64 : Universal (edge g64) 7 :=
  single rule64at0

def rule63at1 : Rule (edge g63) :=
  labelled_rule g63 g64 g16 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @piece64) (by exact @piece16) (by decide) (by decide)

def g65 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,0)]
def g66 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (5,0)]
def rule66at0 : Rule (edge g66) :=
  labelled_rule g66 g60 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @piece60) (by exact @piece12) (by decide) (by decide)

theorem piece66 : Universal (edge g66) 9 :=
  single rule66at0

theorem piece65 : Universal (edge g65) 9 :=
  combine_pieces g65 g66 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    9 3 (by exact @piece66) (by exact @piece1) (by decide) (by decide)

def rule63at6 : Rule (edge g63) :=
  labelled_rule g63 g65 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @piece65) (by exact @piece3) (by decide) (by decide)

/-- Row 26 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case26 : Universal (edge g63) 14 :=
  by_search ([rule63at0, rule63at1, rule63at6] : List (Rule (edge g63))).get 14 [5, 7, 13]
    (by decide) (by decide)

def g67 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (5,6), (7,6), (8,6), (9,6)]
def rule67at5 : Rule (edge g67) :=
  labelled_rule g67 g20 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    8 6 (by exact @piece20) (by exact @piece16) (by decide) (by decide)

def g68 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (1,5)]
def g69 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (1,5)]
def rule69at0 : Rule (edge g69) :=
  labelled_rule g69 g3 g30 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @piece3) (by exact @piece30) (by decide) (by decide)

theorem piece69 : Universal (edge g69) 10 :=
  single rule69at0

theorem piece68 : Universal (edge g68) 10 :=
  combine_pieces g68 g69 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @piece69) (by exact @piece1) (by decide) (by decide)

def rule67at6 : Rule (edge g67) :=
  labelled_rule g67 g68 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @piece68) (by exact @piece3) (by decide) (by decide)

/-- Row 27 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case27 : Universal (edge g67) 16 :=
  by_window ([rule67at5, rule67at6] : List (Rule (edge g67))).get 16 8 0
    (by decide) (by decide)

def g70 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (5,6), (7,5), (8,5), (9,5)]
def g71 : Edges 9 := [(0,4), (4,5), (6,4), (7,4), (8,4)]
def g72 : Edges 6 := [(0,1), (1,2), (3,1), (4,1), (5,1)]
def rule72at1 : Rule (edge g72) :=
  labelled_rule g72 g12 g60 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @piece12) (by exact @piece60) (by decide) (by decide)

theorem piece72 : Universal (edge g72) 9 :=
  single rule72at1

theorem piece71 : Universal (edge g71) 9 :=
  combine_pieces g71 g72 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @piece72) (by exact @piece1) (by decide) (by decide)

def rule70at0 : Rule (edge g70) :=
  labelled_rule g70 g3 g71 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @piece3) (by exact @piece71) (by decide) (by decide)

def g73 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]
def rule73at0 : Rule (edge g73) :=
  labelled_rule g73 g1 g60 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2]).get
    3 1 (by exact @piece1) (by exact @piece60) (by decide) (by decide)

theorem piece73 : Universal (edge g73) 7 :=
  single rule73at0

def rule70at1 : Rule (edge g70) :=
  labelled_rule g70 g10 g73 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 7 (by exact @piece10) (by exact @piece73) (by decide) (by decide)

def rule70at5 : Rule (edge g70) :=
  labelled_rule g70 g28 g60 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @piece28) (by exact @piece60) (by decide) (by decide)

/-- Row 28 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case28 : Universal (edge g70) 14 :=
  by_search ([rule70at0, rule70at1, rule70at5] : List (Rule (edge g70))).get 14 [0, 6, 8]
    (by decide) (by decide)

def g74 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (1,6), (7,5), (8,5), (9,5)]
def g75 : Edges 9 := [(0,4), (0,5), (6,4), (7,4), (8,4)]
def g76 : Edges 6 := [(0,1), (0,2), (3,1), (4,1), (5,1)]
def g77 : Edges 5 := [(0,1)]
theorem piece77 : Universal (edge g77) 5 :=
  combine_pieces g77 g31 g1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @piece31) (by exact @piece1) (by decide) (by decide)

def rule76at1 : Rule (edge g76) :=
  labelled_rule g76 g77 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @piece77) (by exact @piece3) (by decide) (by decide)

theorem piece76 : Universal (edge g76) 10 :=
  single rule76at1

theorem piece75 : Universal (edge g75) 10 :=
  combine_pieces g75 g76 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 3 (by exact @piece76) (by exact @piece1) (by decide) (by decide)

def rule74at0 : Rule (edge g74) :=
  labelled_rule g74 g3 g75 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @piece3) (by exact @piece75) (by decide) (by decide)

def g78 : Edges 5 := [(2,0), (3,0), (4,0)]
theorem piece78 : Universal (edge g78) 6 :=
  combine_pieces g78 g16 g60 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @piece16) (by exact @piece60) (by decide) (by decide)

def rule74at1 : Rule (edge g74) :=
  labelled_rule g74 g10 g78 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 6 (by exact @piece10) (by exact @piece78) (by decide) (by decide)

def rule74at5 : Rule (edge g74) :=
  labelled_rule g74 g68 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @piece68) (by exact @piece3) (by decide) (by decide)

/-- Row 29 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case29 : Universal (edge g74) 15 :=
  by_search ([rule74at0, rule74at1, rule74at5] : List (Rule (edge g74))).get 15 [5, 9]
    (by decide) (by decide)

def g79 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,6), (7,6), (8,6), (9,6)]
def rule79at1 : Rule (edge g79) :=
  labelled_rule g79 g20 g16 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    8 6 (by exact @piece20) (by exact @piece16) (by decide) (by decide)

def g80 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (0,5)]
theorem piece80 : Universal (edge g80) 10 :=
  combine_pieces g80 g38 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @piece38) (by exact @piece1) (by decide) (by decide)

def rule79at6 : Rule (edge g79) :=
  labelled_rule g79 g80 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @piece80) (by exact @piece3) (by decide) (by decide)

/-- Row 30 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case30 : Universal (edge g79) 16 :=
  by_window ([rule79at1, rule79at6] : List (Rule (edge g79))).get 16 8 0
    (by decide) (by decide)

def g81 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,2), (7,5), (8,5), (9,5)]
def g82 : Edges 5 := [(0,1), (0,2), (0,3), (4,1)]
def g83 : Edges 4 := [(3,0)]
theorem piece83 : Universal (edge g83) 4 :=
  combine_pieces g83 g35 g6 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @piece35) (by exact @piece6) (by decide) (by decide)

def rule82at0 : Rule (edge g82) :=
  labelled_rule g82 g3 g83 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @piece3) (by exact @piece83) (by decide) (by decide)

theorem piece82 : Universal (edge g82) 8 :=
  single rule82at0

def rule81at1 : Rule (edge g81) :=
  labelled_rule g81 g82 g16 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    8 6 (by exact @piece82) (by exact @piece16) (by decide) (by decide)

def g84 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,2)]
def g85 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (5,2)]
def g86 : Edges 5 := [(4,1)]
theorem piece86 : Universal (edge g86) 5 :=
  combine_pieces g86 g60 g83 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3]).get
    1 4 (by exact @piece60) (by exact @piece83) (by decide) (by decide)

def rule85at0 : Rule (edge g85) :=
  labelled_rule g85 g3 g86 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @piece3) (by exact @piece86) (by decide) (by decide)

theorem piece85 : Universal (edge g85) 10 :=
  single rule85at0

theorem piece84 : Universal (edge g84) 10 :=
  combine_pieces g84 g85 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @piece85) (by exact @piece1) (by decide) (by decide)

def rule81at5 : Rule (edge g81) :=
  labelled_rule g81 g84 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @piece84) (by exact @piece3) (by decide) (by decide)

/-- Row 31 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case31 : Universal (edge g81) 16 :=
  by_window ([rule81at1, rule81at5] : List (Rule (edge g81))).get 16 8 0
    (by decide) (by decide)

def g87 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (2,6), (7,5), (8,5), (9,5)]
def g88 : Edges 5 := [(0,1), (0,2), (0,3), (1,4)]
def g89 : Edges 4 := [(0,3)]
theorem piece89 : Universal (edge g89) 4 :=
  combine_pieces g89 g31 g6 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @piece31) (by exact @piece6) (by decide) (by decide)

def rule88at0 : Rule (edge g88) :=
  labelled_rule g88 g3 g89 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @piece3) (by exact @piece89) (by decide) (by decide)

theorem piece88 : Universal (edge g88) 8 :=
  single rule88at0

def rule87at1 : Rule (edge g87) :=
  labelled_rule g87 g88 g16 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    8 6 (by exact @piece88) (by exact @piece16) (by decide) (by decide)

def g90 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (2,5)]
def g91 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (2,5)]
def g92 : Edges 5 := [(1,4)]
theorem piece92 : Universal (edge g92) 5 :=
  combine_pieces g92 g60 g89 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3]).get
    1 4 (by exact @piece60) (by exact @piece89) (by decide) (by decide)

def rule91at0 : Rule (edge g91) :=
  labelled_rule g91 g3 g92 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @piece3) (by exact @piece92) (by decide) (by decide)

theorem piece91 : Universal (edge g91) 10 :=
  single rule91at0

theorem piece90 : Universal (edge g90) 10 :=
  combine_pieces g90 g91 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @piece91) (by exact @piece1) (by decide) (by decide)

def rule87at5 : Rule (edge g87) :=
  labelled_rule g87 g90 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @piece90) (by exact @piece3) (by decide) (by decide)

/-- Row 32 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case32 : Universal (edge g87) 16 :=
  by_window ([rule87at1, rule87at5] : List (Rule (edge g87))).get 16 8 0
    (by decide) (by decide)

def g93 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,9), (6,0), (7,0), (8,0)]
def rule93at0 : Rule (edge g93) :=
  labelled_rule g93 g30 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @piece30) (by exact @piece12) (by decide) (by decide)

/-- Row 33 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case33 : Universal (edge g93) 17 :=
  single rule93at0

def g94 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (7,0), (8,0), (9,0)]
def rule94at0 : Rule (edge g94) :=
  labelled_rule g94 g1 g40 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @piece1) (by exact @piece40) (by decide) (by decide)

/-- Row 34 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case34 : Universal (edge g94) 17 :=
  single rule94at0

def g95 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,0), (7,0), (8,0), (9,1)]
def g96 : Edges 6 := [(5,0)]
theorem piece96 : Universal (edge g96) 6 :=
  combine_pieces g96 g35 g12 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]).get
    2 4 (by exact @piece35) (by exact @piece12) (by decide) (by decide)

def rule95at0 : Rule (edge g95) :=
  labelled_rule g95 g1 g96 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 6 (by exact @piece1) (by exact @piece96) (by decide) (by decide)

/-- Row 35 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case35 : Universal (edge g95) 17 :=
  single rule95at0

def g97 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5), (7,5), (8,5), (9,6)]
def g98 : Edges 9 := [(0,4), (5,4), (6,4), (7,4), (8,5)]
def g99 : Edges 6 := [(0,1), (2,1), (3,1), (4,1), (5,2)]
def rule99at1 : Rule (edge g99) :=
  labelled_rule g99 g86 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @piece86) (by exact @piece3) (by decide) (by decide)

theorem piece99 : Universal (edge g99) 10 :=
  single rule99at1

theorem piece98 : Universal (edge g98) 10 :=
  combine_pieces g98 g99 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 3 (by exact @piece99) (by exact @piece1) (by decide) (by decide)

def rule97at0 : Rule (edge g97) :=
  labelled_rule g97 g3 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @piece3) (by exact @piece98) (by decide) (by decide)

def g100 : Edges 5 := [(1,0), (2,0), (3,0), (4,1)]
def rule100at0 : Rule (edge g100) :=
  labelled_rule g100 g83 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @piece83) (by exact @piece3) (by decide) (by decide)

theorem piece100 : Universal (edge g100) 8 :=
  single rule100at0

def rule97at1 : Rule (edge g97) :=
  labelled_rule g97 g10 g100 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @piece10) (by exact @piece100) (by decide) (by decide)

/-- Row 36 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case36 : Universal (edge g97) 16 :=
  by_window ([rule97at0, rule97at1] : List (Rule (edge g97))).get 16 0 8
    (by decide) (by decide)

def g101 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5), (6,9), (7,5), (8,5)]
def g102 : Edges 9 := [(0,4), (5,4), (5,8), (6,4), (7,4)]
def g103 : Edges 6 := [(0,1), (2,1), (2,5), (3,1), (4,1)]
def rule103at1 : Rule (edge g103) :=
  labelled_rule g103 g92 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @piece92) (by exact @piece3) (by decide) (by decide)

theorem piece103 : Universal (edge g103) 10 :=
  single rule103at1

theorem piece102 : Universal (edge g102) 10 :=
  combine_pieces g102 g103 g1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 3 (by exact @piece103) (by exact @piece1) (by decide) (by decide)

def rule101at0 : Rule (edge g101) :=
  labelled_rule g101 g3 g102 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @piece3) (by exact @piece102) (by decide) (by decide)

def g104 : Edges 5 := [(1,0), (1,4), (2,0), (3,0)]
def rule104at0 : Rule (edge g104) :=
  labelled_rule g104 g89 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @piece89) (by exact @piece3) (by decide) (by decide)

theorem piece104 : Universal (edge g104) 8 :=
  single rule104at0

def rule101at1 : Rule (edge g101) :=
  labelled_rule g101 g10 g104 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @piece10) (by exact @piece104) (by decide) (by decide)

/-- Row 37 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case37 : Universal (edge g101) 16 :=
  by_window ([rule101at0, rule101at1] : List (Rule (edge g101))).get 16 0 8
    (by decide) (by decide)

def g105 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,7), (8,7), (9,7)]
def g106 : Edges 9 := [(0,6), (7,6), (8,6)]
theorem piece106 : Universal (edge g106) 9 :=
  combine_pieces g106 g5 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @piece5) (by exact @piece22) (by decide) (by decide)

def rule105at0 : Rule (edge g105) :=
  labelled_rule g105 g3 g106 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @piece3) (by exact @piece106) (by decide) (by decide)

/-- Row 38 of remaining.csv. Sumner asks for 18 vertices. -/
theorem case38 : Universal (edge g105) 18 :=
  single rule105at0

end SumnerLocal.ThreeArmBounds.Pivot.Ledger
