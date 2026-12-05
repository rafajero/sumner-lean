import Sumner_Universal84
import Sumner_LeafAtSecondPivot

namespace SumnerLocal.ThreeArmBounds.Pivot.Round84.SmallPruned
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 4 := [(1,0), (1,2), (3,1)]

def g1 : Edges 1 := []

def g2 : Edges 2 := []

theorem boundg1 : Universal (edge g1) 1 :=
  linear g1 ([0]).get (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 2 :=
  linear g2 ([0, 1]).get (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 5 :=
  by_window ([g0p1] : List (Rule (edge g0))).get 5 1 2 (by decide) (by decide)

def g3 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g4 : Edges 7 := [(1,2), (3,2), (4,3), (4,5), (6,4)]

def g5 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (5,3)]

def g6 : Edges 3 := [(0,1), (2,0)]

def g7 : Edges 2 := [(0,1)]

theorem boundg6 : Universal (edge g6) 3 :=
  linear g6 ([1, 2, 0]).get (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 2 :=
  linear g7 ([0, 1]).get (by decide) (by decide)

def g5p2 : Rule (edge g5) :=
  labelled_rule g5 g6 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g8 : Edges 4 := [(0,1), (2,1)]

def g9 : Edges 3 := [(0,1), (2,1)]

def g10 : Edges 0 := []

def g11 : Edges 2 := [(1,0)]

theorem boundg10 : Universal (edge g10) 0 :=
  linear g10 ([]).get (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 2 :=
  linear g11 ([1, 0]).get (by decide) (by decide)

def g9p0 : Rule (edge g9) :=
  labelled_rule g9 g10 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 4 :=
  by_window ([g9p0] : List (Rule (edge g9))).get 4 0 2 (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 4 :=
  combine_pieces g8 g9 g1 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    4 1 (by exact @boundg9) (by exact @boundg1) (by decide) (by decide)

def g5p3 : Rule (edge g5) :=
  labelled_rule g5 g1 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg1) (by exact @boundg8) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 7 :=
  by_window ([g5p2, g5p3] : List (Rule (edge g5))).get 7 1 2 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 7 :=
  combine_pieces g4 g5 g1 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg5) (by exact @boundg1) (by decide) (by decide)

def g3p1 : Rule (edge g3) :=
  labelled_rule g3 g1 g4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg1) (by exact @boundg4) (by decide) (by decide)

def g12 : Edges 3 := [(1,0), (2,1)]

def g13 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg12 : Universal (edge g12) 3 :=
  linear g12 ([2, 1, 0]).get (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 5 :=
  PortSmall.certified g13 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 4, 2]).get, ([2, 1, 0, 3, 4]).get, ([2, 1, 3, 4, 0]).get, ([4, 3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g3p2 : Rule (edge g3) :=
  labelled_rule g3 g12 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

def g14 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,4), (5,6), (7,5)]

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g10 g4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg4) (by decide) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g11 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg11) (by exact @boundg13) (by decide) (by decide)

def g15 : Edges 4 := [(1,0), (1,2), (2,3)]

def g16 : Edges 3 := [(0,1), (1,2)]

theorem boundg16 : Universal (edge g16) 3 :=
  linear g16 ([0, 1, 2]).get (by decide) (by decide)

def g15p0 : Rule (edge g15) :=
  labelled_rule g15 g16 g10 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg16) (by exact @boundg10) (by decide) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g11 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0)]).get
    2 1 (by exact @boundg11) (by exact @boundg1) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 4 :=
  by_window ([g15p0, g15p2] : List (Rule (edge g15))).get 4 2 0 (by decide) (by decide)

def g14p4 : Rule (edge g14) :=
  labelled_rule g14 g6 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg6) (by exact @boundg15) (by decide) (by decide)

def g17 : Edges 6 := [(1,0), (1,2), (2,3), (4,3)]

def g18 : Edges 5 := [(1,0), (1,2), (2,3), (4,3)]

theorem boundg18 : Universal (edge g18) 5 :=
  PortSmall.certified g18 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 4, 1]).get, ([1, 0, 2, 4, 3]).get, ([3, 2, 0, 1, 4]).get, ([0, 3, 4, 2, 1]).get, ([3, 0, 1, 2, 4]).get] (by decide) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 6 :=
  combine_pieces g17 g18 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg18) (by exact @boundg1) (by decide) (by decide)

def g14p5 : Rule (edge g14) :=
  labelled_rule g14 g1 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg1) (by exact @boundg17) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  by_window ([g14p1, g14p2, g14p4, g14p5] : List (Rule (edge g14))).get 8 0 4 (by decide) (by decide)

def g3p7 : Rule (edge g3) :=
  labelled_rule g3 g10 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg14) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 10 :=
  by_window ([g3p1, g3p2, g3p7] : List (Rule (edge g3))).get 10 0 5 (by decide) (by decide)

def g19 : Edges 6 := [(1,0), (1,2), (2,3), (4,1), (5,3)]

def g20 : Edges 4 := [(1,2), (3,2)]

theorem boundg20 : Universal (edge g20) 4 :=
  combine_pieces g20 g9 g1 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg9) (by exact @boundg1) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g1 g20 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg1) (by exact @boundg20) (by decide) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g12 g11 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg12) (by exact @boundg11) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 7 :=
  by_window ([g19p1, g19p2] : List (Rule (edge g19))).get 7 1 2 (by decide) (by decide)

def g21 : Edges 5 := [(1,0), (1,2), (3,1)]

theorem boundg21 : Universal (edge g21) 5 :=
  combine_pieces g21 g0 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    5 1 (by exact @boundg0) (by exact @boundg1) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.Round84.SmallPruned

namespace SumnerLocal.ThreeArmBounds.Pivot.Round84.Pruned
open Finset MixedBrooms SinkExtension LeafTransfer
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def pathBase : Edges 7 := [(1,0), (2,1), (2,3), (0,4), (0,5), (6,2)]

def minusEight : Edges 13 := [(1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (0,8), (0,9), (10,2), (11,6)]

abbrev leftPiece (r : ℕ) := Add (edge pathBase) (0 : Fin 7) false (r+1)

abbrev before (r : ℕ) := Add (edge fixed) (0 : Fin 14) false (r+1)

abbrev after (r : ℕ) := Add (edge minusEight) (0 : Fin 13) false (r+1)

private def armAt0Code (r : ℕ) : Fin 7 ⊕ Fin (r+1) → ((Fin 4 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit))
  | .inl x => ([.inr (.inr (())), .inl (.inl (0)), .inl (.inl (1)), .inl (.inl (2)), .inr (.inl (0)), .inr (.inl (1)), .inl (.inl (3))] : List (((Fin 4 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit)))).get x
  | .inr (i) => .inl (.inr (i))

private def armAt0Back (r : ℕ) : ((Fin 4 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit)) → Fin 7 ⊕ Fin (r+1)
  | .inl (.inl (i)) => .inl (([1, 2, 3, 6] : List (Fin 7)).get i)
  | .inr (.inl (i)) => .inl (([4, 5] : List (Fin 7)).get i)
  | .inr (.inr ()) => .inl 0
  | .inl (.inr (i)) => .inr (i)

private theorem armAt0Inj (r : ℕ) : Function.Injective (armAt0Code r) := by
  apply Function.LeftInverse.injective (g := armAt0Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def armAt0 (r : ℕ) : Rule (leftPiece r) := by
  have packed : Universal (ForestBudget.Split (edge SmallPruned.g0) (Empty (Fin (r+1)))) (max 5 (4+(r+1))) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=edge SmallPruned.g0) (E:=Empty (Fin (r+1)))
      (by exact @SmallPruned.boundg0) (by exact @empty_fin (r+1)) H ht
    simpa only [Fintype.card_fin] using n
  apply from_forests (D:=ForestBudget.Split (edge SmallPruned.g0) (Empty (Fin (r+1)))) (E:=Empty (Fin 2)) ⟨armAt0Code r,armAt0Inj r⟩ _ (max 5 (4+(r+1))) 2
    (by exact @packed) (by exact @empty_fin 2)
  rintro (x|x) (y|y) h
  · change edge pathBase x y at h
    simp only [edge, pathBase, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · change edge SmallPruned.g0 1 0; decide
    · change edge SmallPruned.g0 1 2; decide
    · exact True.intro
    · exact True.intro
    · change edge SmallPruned.g0 3 1; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact True.intro
  · exact h.elim

theorem leftPiece_bound (r : ℕ) : Universal (leftPiece r) (2*r+13) := by
  intro V _ H ht n; exact single (armAt0 r) H ht (by
    change (2*max 5 (4+(r+1))-1)+(2*2-1)+1 ≤ _; omega)

private def beforeAt0Code (r : ℕ) : Fin 14 ⊕ Fin (r+1) → ((Fin 11 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit))
  | .inl x => ([.inr (.inr (())), .inl (.inl (0)), .inl (.inl (1)), .inl (.inl (2)), .inl (.inl (3)), .inl (.inl (4)), .inl (.inl (5)), .inl (.inl (6)), .inl (.inl (7)), .inr (.inl (0)), .inr (.inl (1)), .inl (.inl (8)), .inl (.inl (9)), .inl (.inl (10))] : List (((Fin 11 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit)))).get x
  | .inr (i) => .inl (.inr (i))

private def beforeAt0Back (r : ℕ) : ((Fin 11 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit)) → Fin 14 ⊕ Fin (r+1)
  | .inl (.inl (i)) => .inl (([1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13] : List (Fin 14)).get i)
  | .inr (.inl (i)) => .inl (([9, 10] : List (Fin 14)).get i)
  | .inr (.inr ()) => .inl 0
  | .inl (.inr (i)) => .inr (i)

private theorem beforeAt0Inj (r : ℕ) : Function.Injective (beforeAt0Code r) := by
  apply Function.LeftInverse.injective (g := beforeAt0Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def beforeAt0 (r : ℕ) : Rule (before r) := by
  have packed : Universal (ForestBudget.Split (edge Round84.g0) (Empty (Fin (r+1)))) (max 13 (11+(r+1))) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=edge Round84.g0) (E:=Empty (Fin (r+1)))
      (by exact @Round84.boundg0) (by exact @empty_fin (r+1)) H ht
    simpa only [Fintype.card_fin] using n
  apply from_forests (D:=ForestBudget.Split (edge Round84.g0) (Empty (Fin (r+1)))) (E:=Empty (Fin 2)) ⟨beforeAt0Code r,beforeAt0Inj r⟩ _ (max 13 (11+(r+1))) 2
    (by exact @packed) (by exact @empty_fin 2)
  rintro (x|x) (y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · change edge Round84.g0 1 0; decide
    · change edge Round84.g0 1 2; decide
    · change edge Round84.g0 2 3; decide
    · change edge Round84.g0 4 3; decide
    · change edge Round84.g0 5 4; decide
    · change edge Round84.g0 5 6; decide
    · change edge Round84.g0 6 7; decide
    · exact True.intro
    · exact True.intro
    · change edge Round84.g0 8 1; decide
    · change edge Round84.g0 9 5; decide
    · change edge Round84.g0 10 7; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact True.intro
  · exact h.elim

private def beforeAt4Code (r : ℕ) : Fin 14 ⊕ Fin (r+1) → (((Fin 7 ⊕ Fin (r+1)) ⊕ Fin 6) ⊕ (Fin 0 ⊕ Unit))
  | .inl x => ([.inl (.inl (.inl (0))), .inl (.inl (.inl (1))), .inl (.inl (.inl (2))), .inl (.inl (.inl (3))), .inr (.inr (())), .inl (.inr (0)), .inl (.inr (1)), .inl (.inr (2)), .inl (.inr (3)), .inl (.inl (.inl (4))), .inl (.inl (.inl (5))), .inl (.inl (.inl (6))), .inl (.inr (4)), .inl (.inr (5))] : List ((((Fin 7 ⊕ Fin (r+1)) ⊕ Fin 6) ⊕ (Fin 0 ⊕ Unit)))).get x
  | .inr (i) => .inl (.inl (.inr (i)))

private def beforeAt4Back (r : ℕ) : (((Fin 7 ⊕ Fin (r+1)) ⊕ Fin 6) ⊕ (Fin 0 ⊕ Unit)) → Fin 14 ⊕ Fin (r+1)
  | .inl (.inl (.inl (i))) => .inl (([0, 1, 2, 3, 9, 10, 11] : List (Fin 14)).get i)
  | .inl (.inr (i)) => .inl (([5, 6, 7, 8, 12, 13] : List (Fin 14)).get i)
  | .inr (.inr ()) => .inl 4
  | .inl (.inl (.inr (i))) => .inr (i)
  | .inr (.inl i) => i.elim0

private theorem beforeAt4Inj (r : ℕ) : Function.Injective (beforeAt4Code r) := by
  apply Function.LeftInverse.injective (g := beforeAt4Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def beforeAt4 (r : ℕ) : Rule (before r) := by
  have packed : Universal (ForestBudget.Split (leftPiece r) (edge SmallPruned.g19)) (max (2*r+13) (8+r+7)) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=leftPiece r) (E:=edge SmallPruned.g19)
      (by exact @leftPiece_bound r) (by exact @SmallPruned.boundg19) H ht
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  apply from_forests (D:=ForestBudget.Split (leftPiece r) (edge SmallPruned.g19)) (E:=Empty (Fin 0)) ⟨beforeAt4Code r,beforeAt4Inj r⟩ _ (max (2*r+13) (8+r+7)) 0
    (by exact @packed) (by exact @empty_fin 0)
  rintro (x|x) (y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change edge pathBase 1 0; decide
    · change edge pathBase 2 1; decide
    · change edge pathBase 2 3; decide
    · exact True.intro
    · exact True.intro
    · change edge SmallPruned.g19 1 0; decide
    · change edge SmallPruned.g19 1 2; decide
    · change edge SmallPruned.g19 2 3; decide
    · change edge pathBase 0 4; decide
    · change edge pathBase 0 5; decide
    · change edge pathBase 6 2; decide
    · change edge SmallPruned.g19 4 1; decide
    · change edge SmallPruned.g19 5 3; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact ⟨rfl,rfl⟩
  · exact h.elim

theorem before_bound (r : ℕ) : Universal (before r) (2*r+26) := by
  let choices : Fin 2 → Rule (before r) := ([beforeAt0 r,beforeAt4 r] : List (Rule (before r))).get
  apply by_window choices (2*r+26) (r+13) 0 (by omega)
  intro z _ hi; by_cases avail : 2≤z.val
  · refine ⟨0,?_⟩; change 2≤z.val ∧ z.val+(max 13 (11+(r+1))) < 2*r+26; omega
  · refine ⟨1,?_⟩; change 0≤z.val ∧ z.val+(max (2*r+13) (8+r+7)) < 2*r+26; omega

private def afterAt0Code (r : ℕ) : Fin 13 ⊕ Fin (r+1) → ((Fin 9 ⊕ Fin (r+1)) ⊕ (Fin 3 ⊕ Unit))
  | .inl x => ([.inr (.inr (())), .inl (.inl (0)), .inl (.inl (1)), .inl (.inl (2)), .inl (.inl (3)), .inl (.inl (4)), .inl (.inl (5)), .inl (.inl (6)), .inr (.inl (0)), .inr (.inl (1)), .inl (.inl (7)), .inl (.inl (8)), .inr (.inl (2))] : List (((Fin 9 ⊕ Fin (r+1)) ⊕ (Fin 3 ⊕ Unit)))).get x
  | .inr (i) => .inl (.inr (i))

private def afterAt0Back (r : ℕ) : ((Fin 9 ⊕ Fin (r+1)) ⊕ (Fin 3 ⊕ Unit)) → Fin 13 ⊕ Fin (r+1)
  | .inl (.inl (i)) => .inl (([1, 2, 3, 4, 5, 6, 7, 10, 11] : List (Fin 13)).get i)
  | .inr (.inl (i)) => .inl (([8, 9, 12] : List (Fin 13)).get i)
  | .inr (.inr ()) => .inl 0
  | .inl (.inr (i)) => .inr (i)

private theorem afterAt0Inj (r : ℕ) : Function.Injective (afterAt0Code r) := by
  apply Function.LeftInverse.injective (g := afterAt0Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def afterAt0 (r : ℕ) : Rule (after r) := by
  have packed : Universal (ForestBudget.Split (edge SmallPruned.g3) (Empty (Fin (r+1)))) (max 10 (9+(r+1))) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=edge SmallPruned.g3) (E:=Empty (Fin (r+1)))
      (by exact @SmallPruned.boundg3) (by exact @empty_fin (r+1)) H ht
    simpa only [Fintype.card_fin] using n
  apply from_forests (D:=ForestBudget.Split (edge SmallPruned.g3) (Empty (Fin (r+1)))) (E:=Empty (Fin 3)) ⟨afterAt0Code r,afterAt0Inj r⟩ _ (max 10 (9+(r+1))) 3
    (by exact @packed) (by exact @empty_fin 3)
  rintro (x|x) (y|y) h
  · change edge minusEight x y at h
    simp only [edge, minusEight, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · change edge SmallPruned.g3 1 0; decide
    · change edge SmallPruned.g3 1 2; decide
    · change edge SmallPruned.g3 2 3; decide
    · change edge SmallPruned.g3 4 3; decide
    · change edge SmallPruned.g3 5 4; decide
    · change edge SmallPruned.g3 5 6; decide
    · exact True.intro
    · exact True.intro
    · change edge SmallPruned.g3 7 1; decide
    · change edge SmallPruned.g3 8 5; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact True.intro
  · exact h.elim

private def afterAt4Code (r : ℕ) : Fin 13 ⊕ Fin (r+1) → (((Fin 7 ⊕ Fin (r+1)) ⊕ Fin 5) ⊕ (Fin 0 ⊕ Unit))
  | .inl x => ([.inl (.inl (.inl (0))), .inl (.inl (.inl (1))), .inl (.inl (.inl (2))), .inl (.inl (.inl (3))), .inr (.inr (())), .inl (.inr (0)), .inl (.inr (1)), .inl (.inr (2)), .inl (.inl (.inl (4))), .inl (.inl (.inl (5))), .inl (.inl (.inl (6))), .inl (.inr (3)), .inl (.inr (4))] : List ((((Fin 7 ⊕ Fin (r+1)) ⊕ Fin 5) ⊕ (Fin 0 ⊕ Unit)))).get x
  | .inr (i) => .inl (.inl (.inr (i)))

private def afterAt4Back (r : ℕ) : (((Fin 7 ⊕ Fin (r+1)) ⊕ Fin 5) ⊕ (Fin 0 ⊕ Unit)) → Fin 13 ⊕ Fin (r+1)
  | .inl (.inl (.inl (i))) => .inl (([0, 1, 2, 3, 8, 9, 10] : List (Fin 13)).get i)
  | .inl (.inr (i)) => .inl (([5, 6, 7, 11, 12] : List (Fin 13)).get i)
  | .inr (.inr ()) => .inl 4
  | .inl (.inl (.inr (i))) => .inr (i)
  | .inr (.inl i) => i.elim0

private theorem afterAt4Inj (r : ℕ) : Function.Injective (afterAt4Code r) := by
  apply Function.LeftInverse.injective (g := afterAt4Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def afterAt4 (r : ℕ) : Rule (after r) := by
  have packed : Universal (ForestBudget.Split (leftPiece r) (edge SmallPruned.g21)) (max (2*r+13) (8+r+5)) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=leftPiece r) (E:=edge SmallPruned.g21)
      (by exact @leftPiece_bound r) (by exact @SmallPruned.boundg21) H ht
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  apply from_forests (D:=ForestBudget.Split (leftPiece r) (edge SmallPruned.g21)) (E:=Empty (Fin 0)) ⟨afterAt4Code r,afterAt4Inj r⟩ _ (max (2*r+13) (8+r+5)) 0
    (by exact @packed) (by exact @empty_fin 0)
  rintro (x|x) (y|y) h
  · change edge minusEight x y at h
    simp only [edge, minusEight, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change edge pathBase 1 0; decide
    · change edge pathBase 2 1; decide
    · change edge pathBase 2 3; decide
    · exact True.intro
    · exact True.intro
    · change edge SmallPruned.g21 1 0; decide
    · change edge SmallPruned.g21 1 2; decide
    · change edge pathBase 0 4; decide
    · change edge pathBase 0 5; decide
    · change edge pathBase 6 2; decide
    · change edge SmallPruned.g21 3 1; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact ⟨rfl,rfl⟩
  · exact h.elim

theorem after_bound (r : ℕ) : Universal (after r) (2*r+20) := by
  let choices : Fin 2 → Rule (after r) := ([afterAt0 r,afterAt4 r] : List (Rule (after r))).get
  apply by_window choices (2*r+20) (r+10) 0 (by omega)
  intro z _ hi; by_cases avail : 3≤z.val
  · refine ⟨0,?_⟩; change 3≤z.val ∧ z.val+(max 10 (9+(r+1))) < 2*r+20; omega
  · refine ⟨1,?_⟩; change 0≤z.val ∧ z.val+(max (2*r+13) (8+r+5)) < 2*r+20; omega

private instance decModel84 {n : ℕ} (F : Edges n) (b : Bool) : DecidableRel (Model (edge F) b) := by
  rintro (_|i) (_|j) <;> unfold Model <;> infer_instance

private def baseCut : Cut (edge fixed) (8 : Fin 14) true (edge minusEight) :=
  ⟨⟨([some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, none, some 8, some 9, some 10, some 11, some 12] : List (Option (Fin 13))).get,by decide⟩,rfl,by decide⟩

private def associate (r s : ℕ) : Nodes r s ↪ ((Fin 14 ⊕ Fin (r+1)) ⊕ Fin (s+2)) :=
  ⟨fun z => match z with | .inl i => .inl (.inl i) | .inr (.inl i) => .inl (.inr i) | .inr (.inr j) => .inr j,
   by rintro (i|i|i) (j|j|j) h <;> simp_all⟩

/-- Two old predecessors of 8 and the pivot itself never occupy an outgoing slot. -/
theorem outgoing_side (r s : ℕ) (many : r+2≤s) : Universal (whole r s) (2*(17+r+s)-2) := by
  intro V _ R ht n
  let blocked : Finset (Fin 14 ⊕ Fin (r+1)) := {.inl 7, .inl 8, .inl 13}
  have safe : ∀ i∈blocked, i=.inl 8 ∨ Attachment.Graft.orient (before r) (!true) (.inl 8) i := by
    intro i hi; simp only [blocked,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · right; change edge fixed 7 8; decide
    · left; rfl
    · right; change edge fixed 13 8; decide
  have card : blocked.card=3 := by simp [blocked]
  have cut := baseCut.lift (0 : Fin 14) (0 : Fin 13) (by rfl) false (r+1)
  have full : Universal (Add (before r) (.inl 8) true (s+2)) (2*(17+r+s)-2) := by
    intro U _ H hU m
    apply transfer cut (by exact @before_bound r) (by exact @after_bound r) blocked safe _ _ (by omega) _ H hU m
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,card]; omega
  obtain ⟨f,ok⟩ := full R ht n; refine ⟨(associate r s).trans f,?_⟩
  rintro (i|i|i) (j|j|j) h
  · exact ok _ _ h
  · exact h.elim
  · exact ok _ _ ⟨congrArg Sum.inl h,rfl⟩
  · exact ok _ _ ⟨h,rfl⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim

theorem independent_counts (r s : ℕ) : Universal (whole r s) (2*(17+r+s)-2) := by
  intro V _ R ht n; by_cases h : s≤r+2
  · exact incoming_side r s h R ht n
  · exact outgoing_side r s (by omega) R ht n

theorem nodes_order (r s : ℕ) : Fintype.card (Nodes r s)=17+r+s := by
  simp only [Nodes,Fintype.card_sum,Fintype.card_fin]; omega

end SumnerLocal.ThreeArmBounds.Pivot.Round84.Pruned
