import Sumner_Window85
import Sumner_LeafAtSecondPivot

namespace SumnerLocal.ThreeArmBounds.Pivot.Round85.SmallPruned
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 9 := [(1,0), (1,2), (3,2), (4,3), (5,4), (5,6), (7,1), (8,5)]

def g1 : Edges 1 := []

def g2 : Edges 7 := [(2,1), (3,2), (4,3), (4,5), (6,4)]

theorem boundg1 : Universal (edge g1) 1 :=
  linear g1 ([0]).get (by decide) (by decide)

def g3 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (5,3)]

def g4 : Edges 3 := [(0,1), (2,0)]

def g5 : Edges 2 := [(1,0)]

theorem boundg4 : Universal (edge g4) 3 :=
  linear g4 ([1, 2, 0]).get (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 2 :=
  linear g5 ([1, 0]).get (by decide) (by decide)

def g3p2 : Rule (edge g3) :=
  labelled_rule g3 g4 g5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g6 : Edges 4 := [(1,0), (2,1)]

def g7 : Edges 3 := [(1,0), (2,1)]

theorem boundg7 : Universal (edge g7) 3 :=
  linear g7 ([2, 1, 0]).get (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 4 :=
  combine_pieces g6 g7 g1 ([.inl 0, .inl 1, .inl 2, .inr 0]).get
    3 1 (by exact @boundg7) (by exact @boundg1) (by decide) (by decide)

def g3p3 : Rule (edge g3) :=
  labelled_rule g3 g1 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg1) (by exact @boundg6) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 7 :=
  by_window ([g3p2, g3p3] : List (Rule (edge g3))).get 7 1 2 (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 7 :=
  combine_pieces g2 g3 g1 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg3) (by exact @boundg1) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g8 : Edges 5 := [(1,0), (1,2), (3,2), (4,1)]

theorem boundg8 : Universal (edge g8) 5 :=
  PortSmall.certified g8 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([0, 2, 4, 3, 1]).get, ([2, 0, 1, 4, 3]).get, ([4, 2, 3, 0, 1]).get] (by decide) (by decide) (by decide)

def g0p4 : Rule (edge g0) :=
  labelled_rule g0 g4 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inl 2]).get
    3 5 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

def g9 : Edges 0 := []

def g10 : Edges 8 := [(1,0), (1,2), (3,2), (4,3), (5,4), (5,6), (7,5)]

theorem boundg9 : Universal (edge g9) 0 :=
  linear g9 ([]).get (by decide) (by decide)

def g11 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg11 : Universal (edge g11) 4 :=
  PortSmall.certified g11 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([1, 0, 3, 2]).get, ([0, 2, 3, 1]).get, ([1, 3, 0, 2]).get, ([2, 0, 1, 3]).get, ([3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g10p4 : Rule (edge g10) :=
  labelled_rule g10 g4 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

def g12 : Edges 6 := [(1,0), (1,2), (3,2), (4,3)]

def g13 : Edges 5 := [(1,0), (1,2), (3,2), (4,3)]

theorem boundg13 : Universal (edge g13) 5 :=
  PortSmall.certified g13 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 4, 3, 2]).get, ([0, 3, 4, 2, 1]).get, ([0, 4, 2, 1, 3]).get, ([2, 1, 3, 0, 4]).get, ([2, 4, 0, 3, 1]).get, ([0, 4, 1, 3, 2]).get, ([2, 1, 4, 3, 0]).get] (by decide) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 6 :=
  combine_pieces g12 g13 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg13) (by exact @boundg1) (by decide) (by decide)

def g10p5 : Rule (edge g10) :=
  labelled_rule g10 g1 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg1) (by exact @boundg12) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 9 :=
  by_window ([g10p4, g10p5] : List (Rule (edge g10))).get 9 1 4 (by decide) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g9 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 10 :=
  by_window ([g0p1, g0p4, g0p7] : List (Rule (edge g0))).get 10 0 5 (by decide) (by decide)

def g14 : Edges 7 := [(1,0), (2,1), (2,3), (3,4), (5,2), (6,4)]

def g15 : Edges 5 := [(0,1), (1,2), (3,0), (4,2)]

theorem boundg15 : Universal (edge g15) 5 :=
  PortSmall.certified g15 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([0, 1, 2, 3, 4]).get, ([3, 4, 2, 0, 1]).get] (by decide) (by decide) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g15 g1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg15) (by exact @boundg1) (by decide) (by decide)

def g16 : Edges 6 := [(1,0), (1,2), (2,3), (4,1), (5,3)]

def g17 : Edges 4 := [(1,2), (3,2)]

def g18 : Edges 3 := [(0,1), (2,1)]

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g9 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg9) (by exact @boundg5) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 4 :=
  by_window ([g18p0] : List (Rule (edge g18))).get 4 0 2 (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 4 :=
  combine_pieces g17 g18 g1 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg18) (by exact @boundg1) (by decide) (by decide)

def g16p1 : Rule (edge g16) :=
  labelled_rule g16 g1 g17 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg1) (by exact @boundg17) (by decide) (by decide)

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g7 g5 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg7) (by exact @boundg5) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 7 :=
  by_window ([g16p1, g16p2] : List (Rule (edge g16))).get 7 1 2 (by decide) (by decide)

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g16 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg16) (by exact @boundg9) (by decide) (by decide)

def g19 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg19 : Universal (edge g19) 4 :=
  linear g19 ([3, 2, 1, 0]).get (by decide) (by decide)

def g14p3 : Rule (edge g14) :=
  labelled_rule g14 g19 g5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg19) (by exact @boundg5) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  by_window ([g14p1, g14p0, g14p3] : List (Rule (edge g14))).get 8 4 0 (by decide) (by decide)

def g20 : Edges 6 := [(1,0), (2,1), (2,3), (4,2)]

def g21 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg21 : Universal (edge g21) 5 :=
  PortSmall.certified g21 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 4, 2]).get, ([2, 1, 0, 3, 4]).get, ([2, 1, 3, 4, 0]).get, ([4, 3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 6 :=
  combine_pieces g20 g21 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg21) (by exact @boundg1) (by decide) (by decide)

def zeroTree : Edges 15 := [(0,9), (0,10), (1,0), (2,1), (2,3), (4,3), (5,4), (6,5), (6,7), (7,8), (11,2), (12,6), (13,8), (14,0)]

def rootbaseZero28 : Rooting (edge zeroTree) :=
  ⟨11,([1, 2, 11, 2, 3, 4, 5, 6, 7, 0, 0, 11, 6, 8, 0]).get,([3, 2, 1, 2, 3, 4, 5, 6, 7, 4, 4, 0, 6, 8, 4]).get,rfl,by decide,by decide,by decide⟩

theorem baseZero28 : Universal (edge zeroTree) 28 := by
  intro V _ R ht size
  exact rootbaseZero28.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

end SumnerLocal.ThreeArmBounds.Pivot.Round85.SmallPruned

namespace SumnerLocal.ThreeArmBounds.Pivot.Round85.Pruned
open Finset MixedBrooms SinkExtension LeafTransfer
open Round84 (empty_fin)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def pathBase : Edges 6 := [(1,0), (2,1), (0,3), (0,4), (5,2)]

def minusEight : Edges 13 := [(1,0), (2,1), (2,3), (4,3), (5,4), (6,5), (6,7), (0,8), (0,9), (10,2), (11,6)]

abbrev leftPiece (r : ℕ) := Add (edge pathBase) (0 : Fin 6) false (r+1)

abbrev before (r : ℕ) := Add (edge fixed) (0 : Fin 14) false (r+1)

abbrev after (r : ℕ) := Add (edge minusEight) (0 : Fin 13) false (r+1)

theorem leftPiece_bound (r : ℕ) : Universal (leftPiece r) (2*r+11) :=
  @Round84.left3_bound r

private instance decAdd85 {n : ℕ} (F : Edges n) (p : Fin n) (b : Bool) (k : ℕ) : DecidableRel (Add (edge F) p b k) := by
  rintro (i|i) (j|j) <;> unfold LeafTransfer.Add <;> infer_instance

private theorem before_zero : Universal (before 0) 28 := by
  let label : Fin 14 ⊕ Fin (0+1) → Fin 15 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List (Fin 15)).get (fun _ => 14)
  intro V _ R ht n; exact ForestBudget.transport (E:=edge SmallPruned.zeroTree) ⟨label,by decide⟩
    (by decide) (by exact @SmallPruned.baseZero28) R ht (by omega)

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
  have packed : Universal (ForestBudget.Split (edge Round85.g0) (Empty (Fin (r+1)))) (max 15 (11+(r+1))) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=edge Round85.g0) (E:=Empty (Fin (r+1)))
      (by exact @Round85.boundg0) (by exact @empty_fin (r+1)) H ht
    simpa only [Fintype.card_fin] using n
  apply from_forests (D:=ForestBudget.Split (edge Round85.g0) (Empty (Fin (r+1)))) (E:=Empty (Fin 2)) ⟨beforeAt0Code r,beforeAt0Inj r⟩ _ (max 15 (11+(r+1))) 2
    (by exact @packed) (by exact @empty_fin 2)
  rintro (x|x) (y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · change edge Round85.g0 1 0; decide
    · change edge Round85.g0 1 2; decide
    · change edge Round85.g0 3 2; decide
    · change edge Round85.g0 4 3; decide
    · change edge Round85.g0 5 4; decide
    · change edge Round85.g0 5 6; decide
    · change edge Round85.g0 6 7; decide
    · exact True.intro
    · exact True.intro
    · change edge Round85.g0 8 1; decide
    · change edge Round85.g0 9 5; decide
    · change edge Round85.g0 10 7; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact True.intro
  · exact h.elim

private def beforeAt3Code (r : ℕ) : Fin 14 ⊕ Fin (r+1) → (((Fin 6 ⊕ Fin (r+1)) ⊕ Fin 7) ⊕ (Fin 0 ⊕ Unit))
  | .inl x => ([.inl (.inl (.inl (0))), .inl (.inl (.inl (1))), .inl (.inl (.inl (2))), .inr (.inr (())), .inl (.inr (0)), .inl (.inr (1)), .inl (.inr (2)), .inl (.inr (3)), .inl (.inr (4)), .inl (.inl (.inl (3))), .inl (.inl (.inl (4))), .inl (.inl (.inl (5))), .inl (.inr (5)), .inl (.inr (6))] : List ((((Fin 6 ⊕ Fin (r+1)) ⊕ Fin 7) ⊕ (Fin 0 ⊕ Unit)))).get x
  | .inr (i) => .inl (.inl (.inr (i)))

private def beforeAt3Back (r : ℕ) : (((Fin 6 ⊕ Fin (r+1)) ⊕ Fin 7) ⊕ (Fin 0 ⊕ Unit)) → Fin 14 ⊕ Fin (r+1)
  | .inl (.inl (.inl (i))) => .inl (([0, 1, 2, 9, 10, 11] : List (Fin 14)).get i)
  | .inl (.inr (i)) => .inl (([4, 5, 6, 7, 8, 12, 13] : List (Fin 14)).get i)
  | .inr (.inr ()) => .inl 3
  | .inl (.inl (.inr (i))) => .inr (i)
  | .inr (.inl i) => i.elim0

private theorem beforeAt3Inj (r : ℕ) : Function.Injective (beforeAt3Code r) := by
  apply Function.LeftInverse.injective (g := beforeAt3Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def beforeAt3 (r : ℕ) : Rule (before r) := by
  have packed : Universal (ForestBudget.Split (leftPiece r) (edge SmallPruned.g14)) (max (2*r+11) (7+r+8)) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=leftPiece r) (E:=edge SmallPruned.g14)
      (by exact @leftPiece_bound r) (by exact @SmallPruned.boundg14) H ht
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  apply from_forests (D:=ForestBudget.Split (leftPiece r) (edge SmallPruned.g14)) (E:=Empty (Fin 0)) ⟨beforeAt3Code r,beforeAt3Inj r⟩ _ (max (2*r+11) (7+r+8)) 0
    (by exact @packed) (by exact @empty_fin 0)
  rintro (x|x) (y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change edge pathBase 1 0; decide
    · change edge pathBase 2 1; decide
    · exact True.intro
    · exact True.intro
    · change edge SmallPruned.g14 1 0; decide
    · change edge SmallPruned.g14 2 1; decide
    · change edge SmallPruned.g14 2 3; decide
    · change edge SmallPruned.g14 3 4; decide
    · change edge pathBase 0 3; decide
    · change edge pathBase 0 4; decide
    · change edge pathBase 5 2; decide
    · change edge SmallPruned.g14 5 2; decide
    · change edge SmallPruned.g14 6 4; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact ⟨rfl,rfl⟩
  · exact h.elim

theorem before_bound (r : ℕ) : Universal (before r) (2*r+28) := by
  by_cases zero : r=0
  · subst r; exact before_zero
  let choices : Fin 2 → Rule (before r) := ([beforeAt0 r,beforeAt3 r] : List (Rule (before r))).get
  apply by_window choices (2*r+28) (r+14) 0 (by omega)
  intro z _ hi; by_cases avail : 2≤z.val
  · refine ⟨0,?_⟩; change 2≤z.val ∧ z.val+(max 15 (11+(r+1))) < 2*r+28; omega
  · refine ⟨1,?_⟩; change 0≤z.val ∧ z.val+(max (2*r+11) (7+r+8)) < 2*r+28; omega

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
  have packed : Universal (ForestBudget.Split (edge SmallPruned.g0) (Empty (Fin (r+1)))) (max 10 (9+(r+1))) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=edge SmallPruned.g0) (E:=Empty (Fin (r+1)))
      (by exact @SmallPruned.boundg0) (by exact @empty_fin (r+1)) H ht
    simpa only [Fintype.card_fin] using n
  apply from_forests (D:=ForestBudget.Split (edge SmallPruned.g0) (Empty (Fin (r+1)))) (E:=Empty (Fin 3)) ⟨afterAt0Code r,afterAt0Inj r⟩ _ (max 10 (9+(r+1))) 3
    (by exact @packed) (by exact @empty_fin 3)
  rintro (x|x) (y|y) h
  · change edge minusEight x y at h
    simp only [edge, minusEight, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · change edge SmallPruned.g0 1 0; decide
    · change edge SmallPruned.g0 1 2; decide
    · change edge SmallPruned.g0 3 2; decide
    · change edge SmallPruned.g0 4 3; decide
    · change edge SmallPruned.g0 5 4; decide
    · change edge SmallPruned.g0 5 6; decide
    · exact True.intro
    · exact True.intro
    · change edge SmallPruned.g0 7 1; decide
    · change edge SmallPruned.g0 8 5; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact True.intro
  · exact h.elim

private def afterAt3Code (r : ℕ) : Fin 13 ⊕ Fin (r+1) → (((Fin 6 ⊕ Fin (r+1)) ⊕ Fin 6) ⊕ (Fin 0 ⊕ Unit))
  | .inl x => ([.inl (.inl (.inl (0))), .inl (.inl (.inl (1))), .inl (.inl (.inl (2))), .inr (.inr (())), .inl (.inr (0)), .inl (.inr (1)), .inl (.inr (2)), .inl (.inr (3)), .inl (.inl (.inl (3))), .inl (.inl (.inl (4))), .inl (.inl (.inl (5))), .inl (.inr (4)), .inl (.inr (5))] : List ((((Fin 6 ⊕ Fin (r+1)) ⊕ Fin 6) ⊕ (Fin 0 ⊕ Unit)))).get x
  | .inr (i) => .inl (.inl (.inr (i)))

private def afterAt3Back (r : ℕ) : (((Fin 6 ⊕ Fin (r+1)) ⊕ Fin 6) ⊕ (Fin 0 ⊕ Unit)) → Fin 13 ⊕ Fin (r+1)
  | .inl (.inl (.inl (i))) => .inl (([0, 1, 2, 8, 9, 10] : List (Fin 13)).get i)
  | .inl (.inr (i)) => .inl (([4, 5, 6, 7, 11, 12] : List (Fin 13)).get i)
  | .inr (.inr ()) => .inl 3
  | .inl (.inl (.inr (i))) => .inr (i)
  | .inr (.inl i) => i.elim0

private theorem afterAt3Inj (r : ℕ) : Function.Injective (afterAt3Code r) := by
  apply Function.LeftInverse.injective (g := afterAt3Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def afterAt3 (r : ℕ) : Rule (after r) := by
  have packed : Universal (ForestBudget.Split (leftPiece r) (edge SmallPruned.g20)) (max (2*r+11) (7+r+6)) := by
    intro V _ H ht n
    apply ForestBudget.pack (D:=leftPiece r) (E:=edge SmallPruned.g20)
      (by exact @leftPiece_bound r) (by exact @SmallPruned.boundg20) H ht
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  apply from_forests (D:=ForestBudget.Split (leftPiece r) (edge SmallPruned.g20)) (E:=Empty (Fin 0)) ⟨afterAt3Code r,afterAt3Inj r⟩ _ (max (2*r+11) (7+r+6)) 0
    (by exact @packed) (by exact @empty_fin 0)
  rintro (x|x) (y|y) h
  · change edge minusEight x y at h
    simp only [edge, minusEight, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change edge pathBase 1 0; decide
    · change edge pathBase 2 1; decide
    · exact True.intro
    · exact True.intro
    · change edge SmallPruned.g20 1 0; decide
    · change edge SmallPruned.g20 2 1; decide
    · change edge SmallPruned.g20 2 3; decide
    · change edge pathBase 0 3; decide
    · change edge pathBase 0 4; decide
    · change edge pathBase 5 2; decide
    · change edge SmallPruned.g20 4 2; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; exact ⟨rfl,rfl⟩
  · exact h.elim

theorem after_bound (r : ℕ) : Universal (after r) (2*r+20) := by
  let choices : Fin 2 → Rule (after r) := ([afterAt0 r,afterAt3 r] : List (Rule (after r))).get
  apply by_window choices (2*r+20) (r+10) 0 (by omega)
  intro z _ hi; by_cases avail : 3≤z.val
  · refine ⟨0,?_⟩; change 3≤z.val ∧ z.val+(max 10 (9+(r+1))) < 2*r+20; omega
  · refine ⟨1,?_⟩; change 0≤z.val ∧ z.val+(max (2*r+11) (7+r+6)) < 2*r+20; omega

private instance decModel85 {n : ℕ} (F : Edges n) (b : Bool) : DecidableRel (Model (edge F) b) := by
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
  intro V _ R ht n; by_cases h : s≤r+3
  · exact incoming_side r s h R ht n
  · exact outgoing_side r s (by omega) R ht n

end SumnerLocal.ThreeArmBounds.Pivot.Round85.Pruned
