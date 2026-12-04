import Sumner_PivotPieces

namespace SumnerLocal.ThreeArmBounds.Pivot.OrderThirteen
open SinkExtension

/- Labelled forest certificates reconstructed from the first round-44 residual. -/

def g0 : Edges 13 := [(0,1), (0,2), (1,7), (1,8), (1,9), (2,10), (2,11), (3,0), (4,0), (5,0), (6,0), (12,10)]
def g1 : Edges 4 := []
theorem boundg1 : Universal (edge g1) 4 :=
  linear g1 ([0, 1, 2, 3]).get (by decide) (by decide)

def g2 : Edges 8 := [(0,2), (0,3), (0,4), (1,5), (1,6), (7,5)]
def g3 : Edges 4 := [(0,1), (0,2), (0,3)]
def g4 : Edges 0 := []
theorem boundg4 : Universal (edge g4) 0 :=
  linear g4 ([]).get (by decide) (by decide)

def g5 : Edges 3 := []
theorem boundg5 : Universal (edge g5) 3 :=
  linear g5 ([0, 1, 2]).get (by decide) (by decide)

def g3at0 : Rule (edge g3) :=
  labelled_rule g3 g4 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 6 :=
  single g3at0

def g6 : Edges 4 := [(0,1), (0,2), (3,1)]
def g7 : Edges 3 := [(2,0)]
def g8 : Edges 2 := [(1,0)]
theorem boundg8 : Universal (edge g8) 2 :=
  linear g8 ([1, 0]).get (by decide) (by decide)

def g9 : Edges 1 := []
theorem boundg9 : Universal (edge g9) 1 :=
  linear g9 ([0]).get (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 3 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inr 0, .inl 1]).get
    2 1 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g6at0 : Rule (edge g6) :=
  labelled_rule g6 g4 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg4) (by exact @boundg7) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  single g6at0

theorem boundg2 : Universal (edge g2) 10 :=
  combine_pieces g2 g3 g6 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 6 (by exact @boundg3) (by exact @boundg6) (by decide) (by decide)

def g0at0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g10 : Edges 13 := [(0,3), (0,4), (0,5), (0,6), (1,0), (2,0), (7,1), (8,1), (9,1), (10,2), (10,12), (11,2)]
abbrev first := g0
abbrev inverse := g10
abbrev part := g6
abbrev gate := g0at0
theorem part_bound : Universal (edge part) 6 := boundg6
theorem reversed (i j) : edge inverse i j ↔ edge first j i := by
  revert i j; decide

end SumnerLocal.ThreeArmBounds.Pivot.OrderThirteen
