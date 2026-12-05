import Sumner_ArmBudgets85
import Mathlib.Tactic.FinCases

namespace SumnerLocal.ThreeArmBounds.Pivot.Round85
open Finset MixedBrooms SinkExtension LeafTransfer
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

abbrev Nodes (r s : ℕ) := Fin 14 ⊕ (Fin (r+1) ⊕ Fin (s+2))

def fixed : Edges 14 := [(1,0), (2,1), (2,3), (4,3), (5,4), (6,5), (6,7), (7,8), (0,9), (0,10), (11,2), (12,6), (13,8)]

def whole (r s : ℕ) : Nodes r s → Nodes r s → Prop
  | .inl i,.inl j => edge fixed i j
  | .inr (.inl _),.inl j => j=0
  | .inl i,.inr (.inr _) => i=8
  | _,_ => False

theorem only_reversed (i j : Fin 14) : edge fixed i j ↔
    (i=4 ∧ j=3) ∨ (edge Round84.fixed i j ∧ ¬(i=3 ∧ j=4)) :=
  (by decide : ∀ i j : Fin 14, edge fixed i j ↔
      (i=4 ∧ j=3) ∨ (edge Round84.fixed i j ∧ ¬(i=3 ∧ j=4))) i j

theorem whole_reversal (r s : ℕ) (i j : Nodes r s) :
    whole r s i j ↔ (i=.inl 4 ∧ j=.inl 3) ∨
      (Round84.whole r s i j ∧ ¬(i=.inl 3 ∧ j=.inl 4)) := by
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · simpa only [whole,Round84.whole,Sum.inl.injEq] using only_reversed i j
  all_goals simp [whole,Round84.whole]

theorem nodes_order (r s : ℕ) : Fintype.card (Nodes r s)=17+r+s := by
  simp only [Nodes,Fintype.card_sum,Fintype.card_fin]; omega

open Round84 (empty_fin)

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
    · change edge g0 3 2; decide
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
  apply from_forests (D:=right1 s) (E:=Round84.left1 r) ⟨pivot1Code r s,pivot1Inj r s⟩ _ (2*s+15) (2*r+5)
    (by exact @right1_sharp s) (by exact @Round84.left1_bound r)
  rintro (x|x|x) (y|y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact True.intro
    · exact True.intro
    · change edge g24 0 1; decide
    · change edge g24 2 1; decide
    · change edge g24 3 2; decide
    · change edge g24 4 3; decide
    · change edge g24 4 5; decide
    · change edge g24 5 6; decide
    · change edge Round84.leftBase1 0 1; decide
    · change edge Round84.leftBase1 0 2; decide
    · change edge g24 7 0; decide
    · change edge g24 8 4; decide
    · change edge g24 9 6; decide
  · exact h.elim
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim

private def pivot4Code (r s : ℕ) : Nodes r s → (Fin 6 ⊕ Fin (s+2)) ⊕ ((Fin 7 ⊕ Fin (r+1)) ⊕ Unit)
  | .inl x => ([.inr (.inl (.inl (0))), .inr (.inl (.inl (1))), .inr (.inl (.inl (2))), .inr (.inl (.inl (3))), .inr (.inr (())), .inl (.inl (0)), .inl (.inl (1)), .inl (.inl (2)), .inl (.inl (3)), .inr (.inl (.inl (4))), .inr (.inl (.inl (5))), .inr (.inl (.inl (6))), .inl (.inl (4)), .inl (.inl (5))] : List ((Fin 6 ⊕ Fin (s+2)) ⊕ ((Fin 7 ⊕ Fin (r+1)) ⊕ Unit))).get x
  | .inr (.inl (i)) => .inr (.inl (.inr (i)))
  | .inr (.inr (i)) => .inl (.inr (i))

private def pivot4Back (r s : ℕ) : (Fin 6 ⊕ Fin (s+2)) ⊕ ((Fin 7 ⊕ Fin (r+1)) ⊕ Unit) → Nodes r s
  | .inl (.inl (i)) => .inl (([5, 6, 7, 8, 12, 13] : List (Fin 14)).get i)
  | .inr (.inl (.inl (i))) => .inl (([0, 1, 2, 3, 9, 10, 11] : List (Fin 14)).get i)
  | .inr (.inr ()) => .inl 4
  | .inr (.inl (.inr (i))) => .inr (.inl (i))
  | .inl (.inr (i)) => .inr (.inr (i))

private theorem pivot4Inj (r s : ℕ) : Function.Injective (pivot4Code r s) := by
  apply Function.LeftInverse.injective (g := pivot4Back r s)
  rintro (x|x|x)
  · fin_cases x <;> rfl
  · rfl
  · rfl

def pivot4 (r s : ℕ) : Rule (whole r s) := by
  apply from_forests (D:=right4 s) (E:=Round84.Pruned.leftPiece r) ⟨pivot4Code r s,pivot4Inj r s⟩ _ (max (2*s+11) (s+10)) (2*r+13)
    (by exact @right4_bound s) (by exact @Round84.Pruned.leftPiece_bound r)
  rintro (x|x|x) (y|y|y) h
  · change edge fixed x y at h
    simp only [edge, fixed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change edge Round84.Pruned.pathBase 1 0; decide
    · change edge Round84.Pruned.pathBase 2 1; decide
    · change edge Round84.Pruned.pathBase 2 3; decide
    · exact True.intro
    · exact True.intro
    · change edge g9 1 0; decide
    · change edge g9 1 2; decide
    · change edge g9 2 3; decide
    · change edge Round84.Pruned.pathBase 0 4; decide
    · change edge Round84.Pruned.pathBase 0 5; decide
    · change edge Round84.Pruned.pathBase 6 2; decide
    · change edge g9 4 1; decide
    · change edge g9 5 3; decide
  · exact h.elim
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · obtain rfl := h; exact ⟨rfl,rfl⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim

end SumnerLocal.ThreeArmBounds.Pivot.Round85
