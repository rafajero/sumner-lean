import Sumner_ArmBudgets84
import Mathlib.Tactic.FinCases

namespace SumnerLocal.ThreeArmBounds.Pivot.Round84
open Finset MixedBrooms SinkExtension LeafTransfer
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

abbrev Nodes (r s : ℕ) := Fin 14 ⊕ (Fin (r+1) ⊕ Fin (s+2))

def fixed : Edges 14 := [(1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (0,9), (0,10), (11,2), (12,6), (13,8)]

def whole (r s : ℕ) : Nodes r s → Nodes r s → Prop
  | .inl i,.inl j => edge fixed i j
  | .inr (.inl _),.inl j => j=0
  | .inl i,.inr (.inr _) => i=8
  | _,_ => False

theorem empty_fin (n : ℕ) : Universal (Empty (Fin n)) n := by
  simpa only [Fintype.card_fin] using @empty_bound (Fin n) _

def stalk : Edges 3 := [(2,1),(1,0)]
theorem stalk_bound : Universal (edge stalk) 3 :=
  linear stalk ([2,1,0]).get (by decide) (by decide)

def leftBase1 : Edges 3 := [(0,1), (0,2)]
abbrev left1 (r : ℕ) := Add (edge leftBase1) (0 : Fin 3) false (r+1)

private def left1Code (r : ℕ) : Fin 3 ⊕ Fin (r+1) → Fin (r+1) ⊕ (Fin 2 ⊕ Unit)
  | .inl x => ([.inr (.inr (())), .inr (.inl (0)), .inr (.inl (1))] : List (Fin (r+1) ⊕ (Fin 2 ⊕ Unit))).get x
  | .inr (i) => .inl (i)

private def left1Back (r : ℕ) : Fin (r+1) ⊕ (Fin 2 ⊕ Unit) → Fin 3 ⊕ Fin (r+1)
  | .inr (.inl (i)) => .inl (([1, 2] : List (Fin 3)).get i)
  | .inr (.inr ()) => .inl 0
  | .inl (i) => .inr (i)

private theorem left1Inj (r : ℕ) : Function.Injective (left1Code r) := by
  apply Function.LeftInverse.injective (g := left1Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def left1Rule (r : ℕ) : Rule (left1 r) := by
  apply from_forests (D:=Empty (Fin (r+1))) (E:=Empty (Fin 2)) ⟨left1Code r,left1Inj r⟩ _ (r+1) 2
    (by exact @empty_fin (r+1)) (by exact @empty_fin 2)
  rintro (x|x) (y|y) h
  · change edge leftBase1 x y at h
    simp only [edge, leftBase1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · exact True.intro
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; trivial
  · exact h.elim

theorem left1_bound (r : ℕ) : Universal (left1 r) (2*r+5) := by
  intro V _ R ht size; exact single (left1Rule r) R ht (by
    change (2*(r+1)-1)+(2*2-1)+1 ≤ _; omega)

def leftBase3 : Edges 6 := [(1,0), (2,1), (0,3), (0,4), (5,2)]
abbrev left3 (r : ℕ) := Add (edge leftBase3) (0 : Fin 6) false (r+1)

private def left3Code (r : ℕ) : Fin 6 ⊕ Fin (r+1) → (Fin 3 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit)
  | .inl x => ([.inr (.inr (())), .inl (.inl (0)), .inl (.inl (1)), .inr (.inl (0)), .inr (.inl (1)), .inl (.inl (2))] : List ((Fin 3 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit))).get x
  | .inr (i) => .inl (.inr (i))

private def left3Back (r : ℕ) : (Fin 3 ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit) → Fin 6 ⊕ Fin (r+1)
  | .inl (.inl (i)) => .inl (([1, 2, 5] : List (Fin 6)).get i)
  | .inr (.inl (i)) => .inl (([3, 4] : List (Fin 6)).get i)
  | .inr (.inr ()) => .inl 0
  | .inl (.inr (i)) => .inr (i)

private theorem left3Inj (r : ℕ) : Function.Injective (left3Code r) := by
  apply Function.LeftInverse.injective (g := left3Back r)
  rintro (x|x)
  · fin_cases x <;> rfl
  · rfl

private def left3Rule (r : ℕ) : Rule (left3 r) := by
  have pathAndLeaves : Universal (ForestBudget.Split (edge stalk) (Empty (Fin (r+1)))) (r+4) := by
    intro V _ H ht size
    exact ForestBudget.pack (D:=edge stalk) (E:=Empty (Fin (r+1))) (by exact @stalk_bound)
      (by exact @empty_fin (r+1)) H ht (by rw [Fintype.card_fin]; omega)
  apply from_forests (D:=ForestBudget.Split (edge stalk) (Empty (Fin (r+1)))) (E:=Empty (Fin 2)) ⟨left3Code r,left3Inj r⟩ _ (r+4) 2
    (by exact @pathAndLeaves) (by exact @empty_fin 2)
  rintro (x|x) (y|y) h
  · change edge leftBase3 x y at h
    simp only [edge, leftBase3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · change edge stalk 1 0; decide
    · exact True.intro
    · exact True.intro
    · change edge stalk 2 1; decide
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h; trivial
  · exact h.elim

theorem left3_bound (r : ℕ) : Universal (left3 r) (2*r+11) := by
  intro V _ R ht size; exact single (left3Rule r) R ht (by
    change (2*(r+4)-1)+(2*2-1)+1 ≤ _; omega)

private def pivot0Code (r s : ℕ) : Nodes r s → ((Fin 11 ⊕ Fin (s+2)) ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit)
  | .inl x => ([.inr (.inr (())), .inl (.inl (.inl (0))), .inl (.inl (.inl (1))), .inl (.inl (.inl (2))), .inl (.inl (.inl (3))), .inl (.inl (.inl (4))), .inl (.inl (.inl (5))), .inl (.inl (.inl (6))), .inl (.inl (.inl (7))), .inr (.inl (0)), .inr (.inl (1)), .inl (.inl (.inl (8))), .inl (.inl (.inl (9))), .inl (.inl (.inl (10)))] : List (((Fin 11 ⊕ Fin (s+2)) ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit))).get x
  | .inr (.inl (i)) => .inl (.inr (i))
  | .inr (.inr (i)) => .inl (.inl (.inr (i)))

private def pivot0Back (r s : ℕ) : ((Fin 11 ⊕ Fin (s+2)) ⊕ Fin (r+1)) ⊕ (Fin 2 ⊕ Unit) → Nodes r s
  | .inl (.inl (.inl (i))) => .inl (([1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13] : List (Fin 14)).get i)
  | .inr (.inl (i)) => .inl (([9, 10] : List (Fin 14)).get i)
  | .inr (.inr ()) => .inl 0
  | .inl (.inr (i)) => .inr (.inl (i))
  | .inl (.inl (.inr (i))) => .inr (.inr (i))

private theorem pivot0Inj (r s : ℕ) : Function.Injective (pivot0Code r s) := by
  apply Function.LeftInverse.injective (g := pivot0Back r s)
  rintro (x|x|x)
  · fin_cases x <;> rfl
  · rfl
  · rfl

def pivot0Budget (r s B : ℕ) (arm : Universal (right0 s) B) : Rule (whole r s) := by
  have hin : Universal (ForestBudget.Split (right0 s) (Empty (Fin (r+1)))) (max B (14+r+s)) := by
    intro V _ H ht size; apply ForestBudget.pack (D:=right0 s) (E:=Empty (Fin (r+1)))
      (by exact @arm) (by exact @empty_fin (r+1)) H ht
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  apply from_forests (D:=ForestBudget.Split (right0 s) (Empty (Fin (r+1)))) (E:=Empty (Fin 2)) ⟨pivot0Code r s,pivot0Inj r s⟩ _ (max B (14+r+s)) (2)
    (by exact @hin) (by exact @empty_fin 2)
  rintro (x|x|x) (y|y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · change edge g0 1 0; decide
    · change edge g0 1 2; decide
    · change edge g0 2 3; decide
    · change edge g0 4 3; decide
    · change edge g0 5 4; decide
    · change edge g0 5 6; decide
    · change edge g0 6 7; decide
    · exact True.intro
    · exact True.intro
    · change edge g0 8 1; decide
    · change edge g0 9 5; decide
    · change edge g0 10 7; decide
  · exact h.elim
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · obtain rfl := h; exact True.intro
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim

def pivot0 (r s : ℕ) : Rule (whole r s) :=
  pivot0Budget r s _ (by exact @right0_bound s)

private def pivot1Code (r s : ℕ) : Nodes r s → (Fin 10 ⊕ Fin (s+2)) ⊕ ((Fin 3 ⊕ Fin (r+1)) ⊕ Unit)
  | .inl x => ([.inr (.inl (.inl (0))), .inr (.inr (())), .inl (.inl (0)), .inl (.inl (1)), .inl (.inl (2)), .inl (.inl (3)), .inl (.inl (4)), .inl (.inl (5)), .inl (.inl (6)), .inr (.inl (.inl (1))), .inr (.inl (.inl (2))), .inl (.inl (7)), .inl (.inl (8)), .inl (.inl (9))] : List ((Fin 10 ⊕ Fin (s+2)) ⊕ ((Fin 3 ⊕ Fin (r+1)) ⊕ Unit))).get x
  | .inr (.inl (i)) => .inr (.inl (.inr (i)))
  | .inr (.inr (i)) => .inl (.inr (i))

private def pivot1Back (r s : ℕ) : (Fin 10 ⊕ Fin (s+2)) ⊕ ((Fin 3 ⊕ Fin (r+1)) ⊕ Unit) → Nodes r s
  | .inl (.inl (i)) => .inl (([2, 3, 4, 5, 6, 7, 8, 11, 12, 13] : List (Fin 14)).get i)
  | .inr (.inl (.inl (i))) => .inl (([0, 9, 10] : List (Fin 14)).get i)
  | .inr (.inr ()) => .inl 1
  | .inr (.inl (.inr (i))) => .inr (.inl (i))
  | .inl (.inr (i)) => .inr (.inr (i))

private theorem pivot1Inj (r s : ℕ) : Function.Injective (pivot1Code r s) := by
  apply Function.LeftInverse.injective (g := pivot1Back r s)
  rintro (x|x|x)
  · fin_cases x <;> rfl
  · rfl
  · rfl

def pivot1 (r s : ℕ) : Rule (whole r s) := by
  apply from_forests (D:=right1 s) (E:=left1 r) ⟨pivot1Code r s,pivot1Inj r s⟩ _ (max (2*s+16) (s+18)) (2*r+5)
    (by exact @right1_bound s) (by exact @left1_bound r)
  rintro (x|x|x) (y|y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · exact True.intro
    · change edge g28 0 1; decide
    · change edge g28 1 2; decide
    · change edge g28 3 2; decide
    · change edge g28 4 3; decide
    · change edge g28 4 5; decide
    · change edge g28 5 6; decide
    · change edge leftBase1 0 1; decide
    · change edge leftBase1 0 2; decide
    · change edge g28 7 0; decide
    · change edge g28 8 4; decide
    · change edge g28 9 6; decide
  · exact h.elim
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim

private def pivot3Code (r s : ℕ) : Nodes r s → (Fin 6 ⊕ Fin (r+1)) ⊕ ((Fin 7 ⊕ Fin (s+2)) ⊕ Unit)
  | .inl x => ([.inl (.inl (0)), .inl (.inl (1)), .inl (.inl (2)), .inr (.inr (())), .inr (.inl (.inl (0))), .inr (.inl (.inl (1))), .inr (.inl (.inl (2))), .inr (.inl (.inl (3))), .inr (.inl (.inl (4))), .inl (.inl (3)), .inl (.inl (4)), .inl (.inl (5)), .inr (.inl (.inl (5))), .inr (.inl (.inl (6)))] : List ((Fin 6 ⊕ Fin (r+1)) ⊕ ((Fin 7 ⊕ Fin (s+2)) ⊕ Unit))).get x
  | .inr (.inl (i)) => .inl (.inr (i))
  | .inr (.inr (i)) => .inr (.inl (.inr (i)))

private def pivot3Back (r s : ℕ) : (Fin 6 ⊕ Fin (r+1)) ⊕ ((Fin 7 ⊕ Fin (s+2)) ⊕ Unit) → Nodes r s
  | .inl (.inl (i)) => .inl (([0, 1, 2, 9, 10, 11] : List (Fin 14)).get i)
  | .inr (.inl (.inl (i))) => .inl (([4, 5, 6, 7, 8, 12, 13] : List (Fin 14)).get i)
  | .inr (.inr ()) => .inl 3
  | .inl (.inr (i)) => .inr (.inl (i))
  | .inr (.inl (.inr (i))) => .inr (.inr (i))

private theorem pivot3Inj (r s : ℕ) : Function.Injective (pivot3Code r s) := by
  apply Function.LeftInverse.injective (g := pivot3Back r s)
  rintro (x|x|x)
  · fin_cases x <;> rfl
  · rfl
  · rfl

def pivot3 (r s : ℕ) : Rule (whole r s) := by
  apply from_forests (D:=left3 r) (E:=right3 s) ⟨pivot3Code r s,pivot3Inj r s⟩ _ (2*r+11) (max (2*s+12) (s+12))
    (by exact @left3_bound r) (by exact @right3_bound s)
  rintro (x|x|x) (y|y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change edge leftBase3 1 0; decide
    · change edge leftBase3 2 1; decide
    · exact True.intro
    · exact True.intro
    · change edge g14 1 0; decide
    · change edge g14 2 1; decide
    · change edge g14 2 3; decide
    · change edge g14 3 4; decide
    · change edge leftBase3 0 3; decide
    · change edge leftBase3 0 4; decide
    · change edge leftBase3 5 2; decide
    · change edge g14 5 2; decide
    · change edge g14 6 4; decide
  · exact h.elim
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim

end SumnerLocal.ThreeArmBounds.Pivot.Round84
