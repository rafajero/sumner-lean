import Sumner_MarkedStarSink

namespace SumnerLocal.ThreeArmBounds.StarPacking
open MixedBrooms SinkExtension

private theorem pair_budget (a b : ℕ) (p q : Bool) (ha : a≤3) (hb : b≤3) :
    Universal (ForestBudget.Split (Arc a p) (Arc b q)) (a+b+3) := by
  intro V _ R ht N
  by_cases small : b≤2
  · apply ForestBudget.pack (D:=Arc a p) (E:=Arc b q) (a:=max 1 (2*a)) (b:=max 1 (2*b))
      (by exact @star_bound a p) (by exact @star_bound b q) R ht
    simp only [Fintype.card_option,Fintype.card_fin]; omega
  by_cases other : a≤2
  · obtain ⟨f,edge⟩ := ForestBudget.pack (D:=Arc b q) (E:=Arc a p) (a:=max 1 (2*b)) (b:=max 1 (2*a))
      (by exact @star_bound b q) (by exact @star_bound a p) R ht (by
        simp only [Fintype.card_option,Fintype.card_fin]; omega)
    refine ⟨(Equiv.sumComm _ _).toEmbedding.trans f,?_⟩
    rintro (u|u) (v|v) h
    · exact edge (.inr u) (.inr v) h
    · exact h.elim
    · exact h.elim
    · exact edge (.inl u) (.inl v) h
  have ea : a=3 := by omega
  have eb : b=3 := by omega
  subst a; subst b
  exact pair_in_nine p q R ht N

/-- A pure star with an arbitrary marked vertex, including an isolated vertex. -/
structure Arm where
  leaves : ℕ
  small : leaves≤3
  outward : Bool
  mark : Option (Fin leaves)

abbrev Arm.Node (a : Arm) := Option (Fin a.leaves)

/-- A labelled forest of two or more arms. Any list of length at least two
has this form, in its original order. -/
inductive Arms where
  | pair (a b : Arm)
  | cons (a : Arm) (rest : Arms)

def Arms.Node : Arms → Type
  | .pair a b => a.Node ⊕ b.Node
  | .cons a f => a.Node ⊕ f.Node

def Arms.finite : (f : Arms) → Fintype f.Node
  | .pair a b => inferInstanceAs (Fintype (a.Node ⊕ b.Node))
  | .cons a f => letI := f.finite; inferInstanceAs (Fintype (a.Node ⊕ f.Node))
attribute [instance] Arms.finite

def Arms.arc : (f : Arms) → f.Node → f.Node → Prop
  | .pair a b => ForestBudget.Split (Arc a.leaves a.outward) (Arc b.leaves b.outward)
  | .cons a f => ForestBudget.Split (Arc a.leaves a.outward) f.arc

def Arms.mark : (f : Arms) → f.Node → Prop
  | .pair a b => Sum.elim (fun v => v=a.mark) (fun v => v=b.mark)
  | .cons a f => Sum.elim (fun v => v=a.mark) f.mark

theorem Arms.two (f : Arms) : 2≤Fintype.card f.Node := by
  induction f with
  | pair a b =>
    change 2≤Fintype.card (a.Node ⊕ b.Node)
    simp [Arm.Node]; omega
  | cons a f ih =>
    change 2≤Fintype.card (a.Node ⊕ f.Node)
    rw [Fintype.card_sum]; omega

theorem Arms.budget (f : Arms) : Universal f.arc (Fintype.card f.Node+1) := by
  induction f with
  | pair a b =>
    intro V _ R ht N
    apply pair_budget a.leaves b.leaves a.outward b.outward a.small b.small R ht
    change Fintype.card (a.Node ⊕ b.Node)+1≤_ at N
    simp only [Arm.Node,Fintype.card_sum,Fintype.card_option,Fintype.card_fin] at N
    omega
  | cons a f ih =>
    intro V _ R ht N
    change Fintype.card (a.Node ⊕ f.Node)+1≤Fintype.card V at N
    rw [Fintype.card_sum] at N
    apply ForestBudget.pack (D:=Arc a.leaves a.outward) (E:=f.arc) (a:=max 1 (2*a.leaves))
      (b:=Fintype.card f.Node+1) (by exact @star_bound a.leaves a.outward) (by exact @ih) R ht
    change Fintype.card (Option (Fin a.leaves))+Fintype.card f.Node+1≤_ at N
    simp only [Fintype.card_option,Fintype.card_fin] at N ⊢
    have := f.two
    have := a.small
    omega

/-- At least three pure stars, one of largest size four, with a common sink
receiving one original arc from any marked vertex in each arm. -/
theorem family (f : Arms) (b : Bool) (j : Option (Fin 3)) :
    Universal (Tree f.arc f.mark 3 b j) (2*Fintype.card (Option (f.Node ⊕ Option (Fin 3)))-2) := by
  have count : 2*Fintype.card (Option (f.Node ⊕ Option (Fin 3)))-2=2*(Fintype.card f.Node+3+1) := by
    simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]; omega
  rw [count]
  exact @marked_star_sink _ _ f.arc f.mark 3 b j (by exact @Arms.budget f) (by decide) (by have := f.two; omega)

theorem family_reversed (f : Arms) (b : Bool) (j : Option (Fin 3)) :
    Universal (fun u v => Tree f.arc f.mark 3 b j v u)
      (2*Fintype.card (Option (f.Node ⊕ Option (Fin 3)))-2) := by
  intro V _ R ht size
  obtain ⟨g,h⟩ := family f b j (fun u v => R v u) (tournament_reverse ht) size
  exact ⟨g,fun u v uv => h v u uv⟩

end SumnerLocal.ThreeArmBounds.StarPacking
