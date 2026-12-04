import Sumner_PivotPieces

namespace SumnerLocal.ThreeArmBounds.Pivot.FirstResidual
open SinkExtension

/- Forest bounds and single-pivot alternatives for the first order-12 residual. -/

def g0 : Edges 12 := [(0,1), (0,2), (1,7), (1,8), (1,9), (2,10), (2,11), (3,0), (4,0), (5,0), (6,0)]
def g1 : Edges 4 := []
theorem piece1 : Universal (edge g1) 4 :=
  linear g1 ([0, 1, 2, 3]).get (by decide) (by decide)

def g2 : Edges 7 := [(0,2), (0,3), (0,4), (1,5), (1,6)]
def g3 : Edges 4 := [(0,1), (0,2), (0,3)]
def g4 : Edges 0 := []
theorem piece4 : Universal (edge g4) 0 :=
  linear g4 ([]).get (by decide) (by decide)

def g5 : Edges 3 := []
theorem piece5 : Universal (edge g5) 3 :=
  linear g5 ([0, 1, 2]).get (by decide) (by decide)

def rule3at0 : Rule (edge g3) :=
  labelled_rule g3 g4 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @piece4) (by exact @piece5) (by decide) (by decide)

theorem piece3 : Universal (edge g3) 6 :=
  single rule3at0

def g6 : Edges 3 := [(0,1), (0,2)]
def g7 : Edges 2 := []
theorem piece7 : Universal (edge g7) 2 :=
  linear g7 ([0, 1]).get (by decide) (by decide)

def rule6at0 : Rule (edge g6) :=
  labelled_rule g6 g4 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @piece4) (by exact @piece7) (by decide) (by decide)

theorem piece6 : Universal (edge g6) 4 :=
  single rule6at0

theorem piece2 : Universal (edge g2) 8 :=
  combine_pieces g2 g3 g6 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    6 4 (by exact @piece3) (by exact @piece6) (by decide) (by decide)

def rule0at0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @piece1) (by exact @piece2) (by decide) (by decide)

def g8 : Edges 8 := [(0,1), (1,6), (1,7), (2,0), (3,0), (4,0), (5,0)]
def rule8at0 : Rule (edge g8) :=
  labelled_rule g8 g1 g6 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @piece1) (by exact @piece6) (by decide) (by decide)

theorem piece8 : Universal (edge g8) 15 :=
  single rule8at0

def rule0at1 : Rule (edge g0) :=
  labelled_rule g0 g8 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7]).get
    15 3 (by exact @piece8) (by exact @piece5) (by decide) (by decide)

def g9 : Edges 11 := [(0,1), (0,2), (1,7), (1,8), (1,9), (2,10), (3,0), (4,0), (5,0), (6,0)]
def g10 : Edges 6 := [(0,2), (0,3), (0,4), (1,5)]
def g11 : Edges 2 := [(0,1)]
theorem piece11 : Universal (edge g11) 2 :=
  linear g11 ([0, 1]).get (by decide) (by decide)

theorem piece10 : Universal (edge g10) 6 :=
  combine_pieces g10 g3 g11 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    6 2 (by exact @piece3) (by exact @piece11) (by decide) (by decide)

def rule9at0 : Rule (edge g9) :=
  labelled_rule g9 g1 g10 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 6 (by exact @piece1) (by exact @piece10) (by decide) (by decide)

theorem piece9 : Universal (edge g9) 19 :=
  single rule9at0

def rule0at10 : Rule (edge g0) :=
  labelled_rule g0 g9 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10]).get
    19 0 (by exact @piece9) (by exact @piece4) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.FirstResidual
