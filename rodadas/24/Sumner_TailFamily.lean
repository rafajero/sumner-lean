import Sumner_OptimalTail

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Tail
open Finset Graft

private theorem base_rank {n : ℕ} (f : arm.Nodes ↪ Fin n)
    (arcs : ∀ i j, arm.arc i j → (f i).val < (f j).val) : 6 ≤ (f arm.root).val := by
  let l (i : Fin 7) := f (onSpine i)
  have get (i j : Fin 7) (h : arm.arc (onSpine i) (onSpine j)) : (l i).val < (l j).val := arcs _ _ h
  have h₀ := get 0 2 (by simp [arm])
  have h₁ := get 1 2 (by simp [arm])
  have h₂ := get 2 3 (by simp [arm])
  have h₃ := get 3 4 (by simp [arm])
  have h₄ := get 4 5 (by simp [arm])
  have h₆ := get 6 4 (by simp [arm])
  by_contra h
  have last : (l 5).val < 6 := Nat.lt_of_not_ge h
  have small (i : Fin 7) : (l i).val < 6 := by
    have cases7 : ∀ j : Fin 7, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by decide
    rcases cases7 i with e|e|e|e|e|e|e <;> rw [e] <;> omega
  let emb : Fin 7 ↪ Fin 6 := ⟨fun i => ⟨(l i).val,small i⟩,by
    intro i j eq; have h : l i = l j := Fin.ext (congrArg (fun z : Fin 6 => z.val) eq)
    exact Sum.inl.inj (f.injective h)⟩
  have bound := Fintype.card_le_of_injective _ emb.injective
  simp at bound

/-- The old tip precedes every new tip in a transitive host. -/
theorem rank (r n : ℕ) (f : (grow arm r).Nodes ↪ Fin n)
    (arcs : ∀ i j, (grow arm r).arc i j → (f i).val < (f j).val) :
    r+6 ≤ (f (grow arm r).root).val := by
  induction r with
  | zero => exact base_rank f arcs
  | succ r ih =>
    let A := grow arm r
    let old : A.Nodes ↪ Fin n := ⟨fun i => f (.inr i),fun _ _ eq => Sum.inr.inj (f.injective eq)⟩
    have prev := ih old (fun i j h => arcs _ _ (Or.inl ⟨i,j,rfl,rfl,h⟩))
    have step := arcs (.inr A.root) (.inl ()) (Or.inr ⟨rfl,rfl⟩)
    change r+6 ≤ (f (.inr A.root)).val at prev
    change r+1+6 ≤ (f (.inl ())).val; omega

theorem lower (r : ℕ) {m N : ℕ} (good : Guaranteed (Copy (grow arm r)) m N) : r+7 ≤ m := by
  classical
  by_contra hm
  let V := Fin (N+r+7)
  let R (a b : V) := a.val < b.val
  have law : Tournament R := by
    intro a b; change a.val < b.val ↔ a ≠ b ∧ ¬ b.val < a.val; rw [← Fin.val_ne_iff]; omega
  let inc : Fin (r+6) ↪ V := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ e => Fin.ext (congrArg (fun z : V => z.val) e)⟩
  obtain ⟨u,um,f,root,arcs⟩ := good _ R law (univ.map inc) (by simp; omega) (by simp [V]; omega)
  obtain ⟨j,_,eq⟩ := mem_map.mp um
  have late := rank r _ f arcs
  rw [root,← eq] at late
  exact (Nat.not_le_of_lt j.isLt) late

theorem exact_marks (r m N : ℕ) (room : 2*r+16 ≤ N) :
    Guaranteed (Copy (grow arm r)) m N ↔ r+7 ≤ m := by
  refine ⟨lower r,?_⟩
  intro count V _ R ht M hm hn
  exact marked_tail r V R ht M (count.trans hm) (room.trans hn)

noncomputable abbrev tree (r t u : ℕ) := shape true (grow arm r) t u

theorem order (r t u : ℕ) : Fintype.card (HubNodes (tree r t u) 4 0) = r+t+u+18 := by
  simp [tree,HubNodes,shape,extend,size,arm,Labels]; omega

theorem one_out {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t : ℕ) (space : 2*r+t+24 ≤ Fintype.card V) (degree : 2*r+2*t+22 ≤ Fintype.card V) :
    HubCopy R true (tree r t 1) 4 0 := by
  let K := max (2*r+t+19) (2*r+2*t+17)
  have cert := marked (marked_tail r) true t 1 (fewer (r+7+t+1) (by omega)) (K := K)
    (by dsimp [K]; omega) (by dsimp [K]; omega)
  apply hub R ht true cert 4 0 <;> dsimp [K] <;> omega

theorem mixed_leaves {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t u : ℕ) (room : 2*r+2*t+26+(2*u-1) ≤ Fintype.card V) :
    HubCopy R true (tree r t u) 4 0 := by
  apply bend_first (marked_tail r) R ht <;> omega

theorem twentyone_in_twentyseven {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 27 ≤ Fintype.card V) : HubCopy R true (tree 1 1 1) 4 0 :=
  one_out R ht 1 1 room (by omega)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Tail
