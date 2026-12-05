import Sumner_Independent84

namespace SumnerLocal.ThreeArmBounds.Pivot.Round85
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

private instance modelDec {n : ℕ} (F : Edges n) (b : Bool) : DecidableRel (LeafTransfer.Model (edge F) b) := by
  rintro (_|i) (_|j) <;> unfold LeafTransfer.Model <;> infer_instance

def g0 : Edges 11 := [(1,0), (1,2), (3,2), (4,3), (5,4), (5,6), (6,7), (8,1), (9,5), (10,7)]

def g1 : Edges 5 := [(0,1), (1,2), (3,0), (4,2)]

def g2 : Edges 5 := [(1,0), (1,2), (3,2), (4,1)]

theorem boundg1 : Universal (edge g1) 5 :=
  PortSmall.certified g1 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([0, 1, 2, 3, 4]).get, ([3, 4, 2, 0, 1]).get] (by decide) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 5 :=
  PortSmall.certified g2 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([0, 2, 4, 3, 1]).get, ([2, 0, 1, 4, 3]).get, ([4, 2, 3, 0, 1]).get] (by decide) (by decide) (by decide)

def g0p4 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g3 : Edges 1 := []

def g4 : Edges 9 := [(2,1), (3,2), (4,3), (4,5), (5,6), (7,4), (8,6)]

theorem boundg3 : Universal (edge g3) 1 :=
  linear g3 ([0]).get (by decide) (by decide)

def g5 : Edges 8 := [(1,0), (2,1), (3,2), (3,4), (4,5), (6,3), (7,5)]

def g6 : Edges 2 := [(1,0)]

theorem boundg6 : Universal (edge g6) 2 :=
  linear g6 ([1, 0]).get (by decide) (by decide)

def g5p2 : Rule (edge g5) :=
  labelled_rule g5 g1 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg1) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 7 := [(1,0), (2,1), (2,3), (3,4), (5,2), (6,4)]

def g8 : Edges 0 := []

def g7p1 : Rule (edge g7) :=
  labelled_rule g7 g1 g3 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg1) (by exact @boundg3) (by decide) (by decide)

def g9 : Edges 6 := [(1,0), (1,2), (2,3), (4,1), (5,3)]

def g10 : Edges 4 := [(1,2), (3,2)]

def g11 : Edges 3 := [(0,1), (2,1)]

theorem boundg8 : Universal (edge g8) 0 :=
  linear g8 ([]).get (by decide) (by decide)

def g11p0 : Rule (edge g11) :=
  labelled_rule g11 g8 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg8) (by exact @boundg6) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 4 :=
  by_window ([g11p0] : List (Rule (edge g11))).get 4 0 2 (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  combine_pieces g10 g11 g3 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg11) (by exact @boundg3) (by decide) (by decide)

def g9p1 : Rule (edge g9) :=
  labelled_rule g9 g3 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

def g12 : Edges 3 := [(1,0), (2,1)]

theorem boundg12 : Universal (edge g12) 3 :=
  linear g12 ([2, 1, 0]).get (by decide) (by decide)

def g9p2 : Rule (edge g9) :=
  labelled_rule g9 g12 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg12) (by exact @boundg6) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 7 :=
  by_window ([g9p1, g9p2] : List (Rule (edge g9))).get 7 1 2 (by decide) (by decide)

def g7p0 : Rule (edge g7) :=
  labelled_rule g7 g9 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg9) (by exact @boundg8) (by decide) (by decide)

def g13 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg13 : Universal (edge g13) 4 :=
  linear g13 ([3, 2, 1, 0]).get (by decide) (by decide)

def g7p3 : Rule (edge g7) :=
  labelled_rule g7 g13 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg13) (by exact @boundg6) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  by_window ([g7p1, g7p0, g7p3] : List (Rule (edge g7))).get 8 4 0 (by decide) (by decide)

def g5p0 : Rule (edge g5) :=
  labelled_rule g5 g7 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 10 :=
  by_window ([g5p2, g5p0] : List (Rule (edge g5))).get 10 5 0 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 10 :=
  combine_pieces g4 g5 g3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg5) (by exact @boundg3) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 15 :=
  by_window ([g0p4, g0p1] : List (Rule (edge g0))).get 15 1 5 (by decide) (by decide)

def g14 : Edges 10 := [(1,0), (1,2), (3,2), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g15 : Edges 9 := [(1,0), (1,2), (3,2), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g16 : Edges 7 := [(2,1), (3,2), (4,3), (4,5), (6,4)]

def g17 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (5,3)]

def g18 : Edges 3 := [(0,1), (2,0)]

theorem boundg18 : Universal (edge g18) 3 :=
  linear g18 ([1, 2, 0]).get (by decide) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g18 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg18) (by exact @boundg6) (by decide) (by decide)

def g19 : Edges 4 := [(1,0), (2,1)]

theorem boundg19 : Universal (edge g19) 4 :=
  combine_pieces g19 g12 g3 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg12) (by exact @boundg3) (by decide) (by decide)

def g17p3 : Rule (edge g17) :=
  labelled_rule g17 g3 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg3) (by exact @boundg19) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 7 :=
  by_window ([g17p2, g17p3] : List (Rule (edge g17))).get 7 1 2 (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 7 :=
  combine_pieces g16 g17 g3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg17) (by exact @boundg3) (by decide) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g3 g16 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg3) (by exact @boundg16) (by decide) (by decide)

def g15p4 : Rule (edge g15) :=
  labelled_rule g15 g18 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inl 2]).get
    3 5 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

def g20 : Edges 8 := [(1,0), (1,2), (3,2), (4,3), (5,4), (5,6), (7,5)]

def g21 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg21 : Universal (edge g21) 4 :=
  PortSmall.certified g21 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([1, 0, 3, 2]).get, ([0, 2, 3, 1]).get, ([1, 3, 0, 2]).get, ([2, 0, 1, 3]).get, ([3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g20p4 : Rule (edge g20) :=
  labelled_rule g20 g18 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg18) (by exact @boundg21) (by decide) (by decide)

def g22 : Edges 6 := [(1,0), (1,2), (3,2), (4,3)]

def g23 : Edges 5 := [(1,0), (1,2), (3,2), (4,3)]

theorem boundg23 : Universal (edge g23) 5 :=
  PortSmall.certified g23 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 4, 3, 2]).get, ([0, 3, 4, 2, 1]).get, ([0, 4, 2, 1, 3]).get, ([2, 1, 3, 0, 4]).get, ([2, 4, 0, 3, 1]).get, ([0, 4, 1, 3, 2]).get, ([2, 1, 4, 3, 0]).get] (by decide) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 6 :=
  combine_pieces g22 g23 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg23) (by exact @boundg3) (by decide) (by decide)

def g20p5 : Rule (edge g20) :=
  labelled_rule g20 g3 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 9 :=
  by_window ([g20p4, g20p5] : List (Rule (edge g20))).get 9 1 4 (by decide) (by decide)

def g15p7 : Rule (edge g15) :=
  labelled_rule g15 g8 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg8) (by exact @boundg20) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 10 :=
  by_window ([g15p1, g15p4, g15p7] : List (Rule (edge g15))).get 10 0 5 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  combine_pieces g14 g15 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    10 1 (by exact @boundg15) (by exact @boundg3) (by decide) (by decide)

def g24 : Edges 10 := [(0,1), (2,1), (3,2), (4,3), (4,5), (5,6), (7,0), (8,4), (9,6)]

def g25 : Edges 9 := [(2,1), (3,2), (3,4), (4,5), (6,0), (7,3), (8,5)]

theorem boundg25 : Universal (edge g25) 9 :=
  combine_pieces g25 g7 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inl 5, .inl 6]).get
    8 2 (by exact @boundg7) (by exact @boundg6) (by decide) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g25 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg25) (by exact @boundg8) (by decide) (by decide)

def g26 : Edges 4 := [(0,1), (2,1), (3,0)]

def g26p0 : Rule (edge g26) :=
  labelled_rule g26 g3 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg3) (by exact @boundg6) (by decide) (by decide)

def g26p2 : Rule (edge g26) :=
  labelled_rule g26 g8 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2)]).get
    0 3 (by exact @boundg8) (by exact @boundg18) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 4 :=
  by_window ([g26p0, g26p2] : List (Rule (edge g26))).get 4 0 2 (by decide) (by decide)

def g24p3 : Rule (edge g24) :=
  labelled_rule g24 g1 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inl 3, .inl 4]).get
    5 4 (by exact @boundg1) (by exact @boundg26) (by decide) (by decide)

def g27 : Edges 7 := [(0,1), (2,1), (3,2), (4,3), (5,0), (6,4)]

def g28 : Edges 5 := [(1,0), (2,1), (3,2), (4,3)]

theorem boundg28 : Universal (edge g28) 5 :=
  linear g28 ([4, 3, 2, 1, 0]).get (by decide) (by decide)

def g27p0 : Rule (edge g27) :=
  labelled_rule g27 g3 g28 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg3) (by exact @boundg28) (by decide) (by decide)

def g27p2 : Rule (edge g27) :=
  labelled_rule g27 g12 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inl 2]).get
    3 3 (by exact @boundg12) (by exact @boundg18) (by decide) (by decide)

def g27p3 : Rule (edge g27) :=
  labelled_rule g27 g6 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inl 1]).get
    2 4 (by exact @boundg6) (by exact @boundg26) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 7 :=
  by_window ([g27p0, g27p2, g27p3] : List (Rule (edge g27))).get 7 1 3 (by decide) (by decide)

def g24p5 : Rule (edge g24) :=
  labelled_rule g24 g27 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg27) (by exact @boundg6) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 11 :=
  by_window ([g24p1, g24p3, g24p5] : List (Rule (edge g24))).get 11 5 0 (by decide) (by decide)

def g29 : Edges 9 := [(0,1), (2,1), (3,2), (4,3), (4,5), (6,0), (7,4)]

def g30 : Edges 8 := [(0,1), (2,1), (3,2), (4,3), (4,5), (6,0), (7,4)]

def g30p3 : Rule (edge g30) :=
  labelled_rule g30 g18 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inl 2]).get
    3 4 (by exact @boundg18) (by exact @boundg26) (by decide) (by decide)

def g31 : Edges 6 := [(0,1), (2,1), (3,2), (5,0)]

def g32 : Edges 5 := [(0,1), (2,1), (3,2), (4,0)]

theorem boundg32 : Universal (edge g32) 5 :=
  PortSmall.certified g32 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([1, 4, 3, 2, 0]).get, ([0, 1, 4, 2, 3]).get, ([2, 4, 3, 0, 1]).get] (by decide) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 6 :=
  combine_pieces g31 g32 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4]).get
    5 1 (by exact @boundg32) (by exact @boundg3) (by decide) (by decide)

def g30p4 : Rule (edge g30) :=
  labelled_rule g30 g3 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg3) (by exact @boundg31) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 9 :=
  by_window ([g30p3, g30p4] : List (Rule (edge g30))).get 9 1 4 (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 9 :=
  combine_pieces g29 g30 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    9 1 (by exact @boundg30) (by exact @boundg3) (by decide) (by decide)

def g33 : Edges 5 := [(1,0), (1,2), (3,1)]

def g34 : Edges 4 := [(1,0), (1,2), (3,1)]

def g35 : Edges 2 := []

theorem boundg35 : Universal (edge g35) 2 :=
  linear g35 ([0, 1]).get (by decide) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g3 g35 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg3) (by exact @boundg35) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 5 :=
  by_window ([g34p1] : List (Rule (edge g34))).get 5 1 2 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 5 :=
  combine_pieces g33 g34 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg34) (by exact @boundg3) (by decide) (by decide)

abbrev right0 (s : ℕ) := LeafTransfer.Add (edge g0) (7 : Fin 11) true (s+2)
def cut0 : LeafTransfer.Cut (edge g0) (7 : Fin 11) true (edge g14) :=
  ⟨⟨(([some 0, some 1, some 2, some 3, some 4, some 5, some 6, none, some 7, some 8, some 9]).get : Fin 11 → Option (Fin 10)),by decide⟩,rfl,by decide⟩

theorem right0_bound (s : ℕ) : Universal (right0 s) (max (2*s+19) (s+20)) := by
  intro V _ R ht size
  apply LeafTransfer.transfer cut0 (by exact @boundg0) (by exact @boundg14)
    {6, 7, 10} (by change ∀ i ∈ ({6, 7, 10} : Finset (Fin 11)), i=7 ∨ edge g0 i 7; decide) _ _ (by omega) _ R ht size
  rw [Fintype.card_fin]; have h : ({6, 7, 10} : Finset (Fin 11)).card=3 := by decide
  rw [h]; omega

abbrev right1 (s : ℕ) := LeafTransfer.Add (edge g24) (6 : Fin 10) true (s+2)
def cut1 : LeafTransfer.Cut (edge g24) (6 : Fin 10) true (edge g29) :=
  ⟨⟨(([some 0, some 1, some 2, some 3, some 4, some 5, none, some 6, some 7, some 8]).get : Fin 10 → Option (Fin 9)),by decide⟩,rfl,by decide⟩

theorem right1_bound (s : ℕ) : Universal (right1 s) (max (2*s+15) (s+18)) := by
  intro V _ R ht size
  apply LeafTransfer.transfer cut1 (by exact @boundg24) (by exact @boundg29)
    {5, 6, 9} (by change ∀ i ∈ ({5, 6, 9} : Finset (Fin 10)), i=6 ∨ edge g24 i 6; decide) _ _ (by omega) _ R ht size
  rw [Fintype.card_fin]; have h : ({5, 6, 9} : Finset (Fin 10)).card=3 := by decide
  rw [h]; omega

abbrev right4 (s : ℕ) := LeafTransfer.Add (edge g9) (3 : Fin 6) true (s+2)
def cut4 : LeafTransfer.Cut (edge g9) (3 : Fin 6) true (edge g33) :=
  ⟨⟨(([some 0, some 1, some 2, none, some 3, some 4]).get : Fin 6 → Option (Fin 5)),by decide⟩,rfl,by decide⟩

theorem right4_bound (s : ℕ) : Universal (right4 s) (max (2*s+11) (s+10)) := by
  intro V _ R ht size
  apply LeafTransfer.transfer cut4 (by exact @boundg9) (by exact @boundg33)
    {2, 3, 5} (by change ∀ i ∈ ({2, 3, 5} : Finset (Fin 6)), i=3 ∨ edge g9 i 3; decide) _ _ (by omega) _ R ht size
  rw [Fintype.card_fin]; have h : ({2, 3, 5} : Finset (Fin 6)).card=3 := by decide
  rw [h]; omega

private instance smallDec {n : ℕ} (F : Edges n) (p : Fin n) (b : Bool) (k : ℕ) : DecidableRel (LeafTransfer.Add (edge F) p b k) := by
  rintro (i|i) (j|j) <;> unfold LeafTransfer.Add <;> infer_instance

def g36 : Edges 12 := [(0,1), (2,1), (3,2), (4,3), (4,5), (5,6), (6,10), (6,11), (7,0), (8,4), (9,6)]

def g37 : Edges 11 := [(2,1), (3,2), (3,4), (4,5), (5,9), (5,10), (6,0), (7,3), (8,5)]

def g38 : Edges 9 := [(1,0), (2,1), (2,3), (3,4), (4,7), (4,8), (5,2), (6,4)]

def g39 : Edges 7 := [(1,0), (2,3), (3,5), (3,6), (4,3)]

def g40 : Edges 5 := [(0,1), (1,3), (1,4), (2,1)]

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g35 g35 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1)]).get
    2 2 (by exact @boundg35) (by exact @boundg35) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 7 :=
  by_window ([g40p1] : List (Rule (edge g40))).get 7 2 2 (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 7 :=
  combine_pieces g39 g40 g6 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @boundg40) (by exact @boundg6) (by decide) (by decide)

def g38p2 : Rule (edge g38) :=
  labelled_rule g38 g3 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg3) (by exact @boundg39) (by decide) (by decide)

def g41 : Edges 4 := [(0,2), (0,3), (1,0)]

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g3 g35 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1)]).get
    1 2 (by exact @boundg3) (by exact @boundg35) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 5 :=
  by_window ([g41p0] : List (Rule (edge g41))).get 5 1 2 (by decide) (by decide)

def g38p3 : Rule (edge g38) :=
  labelled_rule g38 g13 g41 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 5 (by exact @boundg13) (by exact @boundg41) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 11 :=
  by_window ([g38p2, g38p3] : List (Rule (edge g38))).get 11 1 5 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 11 :=
  combine_pieces g37 g38 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 2 (by exact @boundg38) (by exact @boundg6) (by decide) (by decide)

def g36p1 : Rule (edge g36) :=
  labelled_rule g36 g37 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg37) (by exact @boundg8) (by decide) (by decide)

def g36p5 : Rule (edge g36) :=
  labelled_rule g36 g27 g41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 5 (by exact @boundg27) (by exact @boundg41) (by decide) (by decide)

def g36p6 : Rule (edge g36) :=
  labelled_rule g36 g29 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1)]).get
    9 2 (by exact @boundg29) (by exact @boundg35) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 14 :=
  by_window ([g36p1, g36p5, g36p6] : List (Rule (edge g36))).get 14 7 0 (by decide) (by decide)

private theorem finiteRight0 : Universal (right1 0) 14 := by
  let label : Fin 10 ⊕ Fin (0+2) → Fin 12 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get ([10, 11]).get
  intro V _ R ht n; exact ForestBudget.transport (E:=edge g36) ⟨label,by decide⟩
    (by decide) (by exact @boundg36) R ht n

def g42 : Edges 13 := [(0,1), (2,1), (3,2), (4,3), (4,5), (5,6), (6,10), (6,11), (6,12), (7,0), (8,4), (9,6)]

def g43 : Edges 3 := []

theorem boundg43 : Universal (edge g43) 3 :=
  linear g43 ([0, 1, 2]).get (by decide) (by decide)

def g42p6 : Rule (edge g42) :=
  labelled_rule g42 g29 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    9 3 (by exact @boundg29) (by exact @boundg43) (by decide) (by decide)

def g44 : Edges 12 := [(2,1), (3,2), (3,4), (4,5), (5,9), (5,10), (5,11), (6,0), (7,3), (8,5)]

def g45 : Edges 10 := [(1,0), (2,1), (2,3), (3,4), (4,7), (4,8), (4,9), (5,2), (6,4)]

def g46 : Edges 6 := [(1,0), (2,1), (2,3), (4,2)]

def g47 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg47 : Universal (edge g47) 5 :=
  PortSmall.certified g47 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 4, 2]).get, ([2, 1, 0, 3, 4]).get, ([2, 1, 3, 4, 0]).get, ([4, 3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 6 :=
  combine_pieces g46 g47 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg47) (by exact @boundg3) (by decide) (by decide)

def g45p4 : Rule (edge g45) :=
  labelled_rule g45 g46 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    6 3 (by exact @boundg46) (by exact @boundg43) (by decide) (by decide)

def g48 : Edges 5 := [(0,2), (0,3), (0,4), (1,0)]

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g3 g43 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    1 3 (by exact @boundg3) (by exact @boundg43) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 7 :=
  by_window ([g48p0] : List (Rule (edge g48))).get 7 1 3 (by decide) (by decide)

def g45p3 : Rule (edge g45) :=
  labelled_rule g45 g13 g48 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg13) (by exact @boundg48) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 13 :=
  by_window ([g45p4, g45p3] : List (Rule (edge g45))).get 13 4 3 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 13 :=
  combine_pieces g44 g45 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg45) (by exact @boundg6) (by decide) (by decide)

def g42p1 : Rule (edge g42) :=
  labelled_rule g42 g44 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg44) (by exact @boundg8) (by decide) (by decide)

def g42p5 : Rule (edge g42) :=
  labelled_rule g42 g27 g48 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    7 7 (by exact @boundg27) (by exact @boundg48) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 16 :=
  by_window ([g42p6, g42p1, g42p5] : List (Rule (edge g42))).get 16 7 0 (by decide) (by decide)

private theorem finiteRight1 : Universal (right1 1) 16 := by
  let label : Fin 10 ⊕ Fin (1+2) → Fin 13 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get ([10, 11, 12]).get
  intro V _ R ht n; exact ForestBudget.transport (E:=edge g42) ⟨label,by decide⟩
    (by decide) (by exact @boundg42) R ht n

def g49 : Edges 14 := [(0,1), (2,1), (3,2), (4,3), (4,5), (5,6), (6,10), (6,11), (6,12), (6,13), (7,0), (8,4), (9,6)]

def g50 : Edges 4 := []

theorem boundg50 : Universal (edge g50) 4 :=
  linear g50 ([0, 1, 2, 3]).get (by decide) (by decide)

def g49p6 : Rule (edge g49) :=
  labelled_rule g49 g29 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    9 4 (by exact @boundg29) (by exact @boundg50) (by decide) (by decide)

def g51 : Edges 13 := [(2,1), (3,2), (3,4), (4,5), (5,9), (5,10), (5,11), (5,12), (6,0), (7,3), (8,5)]

def g52 : Edges 11 := [(1,0), (2,1), (2,3), (3,4), (4,7), (4,8), (4,9), (4,10), (5,2), (6,4)]

def g52p4 : Rule (edge g52) :=
  labelled_rule g52 g46 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @boundg46) (by exact @boundg50) (by decide) (by decide)

def g53 : Edges 6 := [(0,2), (0,3), (0,4), (0,5), (1,0)]

def g53p0 : Rule (edge g53) :=
  labelled_rule g53 g3 g50 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg3) (by exact @boundg50) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 9 :=
  by_window ([g53p0] : List (Rule (edge g53))).get 9 1 4 (by decide) (by decide)

def g52p3 : Rule (edge g52) :=
  labelled_rule g52 g13 g53 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 9 (by exact @boundg13) (by exact @boundg53) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 15 :=
  by_window ([g52p4, g52p3] : List (Rule (edge g52))).get 15 4 4 (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 15 :=
  combine_pieces g51 g52 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg52) (by exact @boundg6) (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g51 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg51) (by exact @boundg8) (by decide) (by decide)

def g54 : Edges 10 := [(1,0), (1,2), (2,3), (3,6), (3,7), (3,8), (3,9), (4,1), (5,3)]

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g33 g50 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    5 4 (by exact @boundg33) (by exact @boundg50) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g12 g53 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 9 (by exact @boundg12) (by exact @boundg53) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 14 :=
  by_window ([g54p3, g54p2] : List (Rule (edge g54))).get 14 3 4 (by decide) (by decide)

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g54 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg54) (by exact @boundg18) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 18 :=
  by_window ([g49p6, g49p1, g49p2] : List (Rule (edge g49))).get 18 9 0 (by decide) (by decide)

private theorem finiteRight2 : Universal (right1 2) 18 := by
  let label : Fin 10 ⊕ Fin (2+2) → Fin 14 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get ([10, 11, 12, 13]).get
  intro V _ R ht n; exact ForestBudget.transport (E:=edge g49) ⟨label,by decide⟩
    (by decide) (by exact @boundg49) R ht n

theorem right1_sharp (s : ℕ) : Universal (right1 s) (2*s+15) := by
  intro V _ R ht n; by_cases big : 3≤s
  · exact right1_bound s R ht (by omega)
  · obtain rfl|rfl|rfl : s=0 ∨ s=1 ∨ s=2 := by omega
    · exact finiteRight0 R ht (by omega)
    · exact finiteRight1 R ht (by omega)
    · exact finiteRight2 R ht (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.Round85
