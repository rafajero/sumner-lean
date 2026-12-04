import Sumner_LeafResults

namespace SumnerLocal.ThreeArmBounds.LeafStep.MixedAtZero
open MixedBrooms SinkExtension
abbrev Labels (r s : ℕ) := (Fin 16 ⊕ Fin r) ⊕ Fin s

/-- All old arcs, r new leaves pointing to zero, and s new leaves reached from zero. -/
def Mixed (r s : ℕ) : Labels r s → Labels r s → Prop
  | .inl (.inl i), .inl (.inl j) => Pivot.edge Iterated.seed i j
  | .inl (.inr _), .inl (.inl j) => j=0
  | .inl (.inl i), .inr _ => i=0
  | _, _ => False

private instance (r s : ℕ) : DecidableRel (Mixed r s) := by
  rintro ((i|i)|i) ((j|j)|j) <;> unfold Mixed <;> infer_instance

private def empty (n : ℕ) : Fin n → Fin n → Prop := fun _ _ => False

private theorem empty_bound (n : ℕ) : Universal (empty n) n := by
  intro V _ R _ room
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin n)≤Fintype.card V by simpa)
  exact ⟨f,fun _ _ h => h.elim⟩

private abbrev Earlier (r : ℕ) := Fin 15 ⊕ Fin r
private def forest (r : ℕ) := ForestBudget.Split (Pivot.edge Pivot.LeafTrials.g1) (empty r)

theorem forest_bound (r : ℕ) : Universal (forest r) (max 16 (15+r)) := by
  intro V _ R ht room
  exact ForestBudget.pack (D:=Pivot.edge Pivot.LeafTrials.g1) (E:=empty r) (a:=16) (b:=r)
    (by exact @Pivot.LeafTrials.boundg1) (by exact @empty_bound r) R ht (by simpa using room)

private abbrev Target (r s : ℕ) := Earlier r ⊕ (Fin s ⊕ Unit)
private def code (r s : ℕ) : Labels r s → Target r s
  | .inl (.inl i) => Fin.cases (.inr (.inr ())) (fun j => .inl (.inl j)) i
  | .inl (.inr i) => .inl (.inr i)
  | .inr i => .inr (.inl i)

private def decode (r s : ℕ) : Target r s → Labels r s
  | .inl (.inl i) => .inl (.inl i.succ)
  | .inl (.inr i) => .inl (.inr i)
  | .inr (.inl i) => .inr i
  | .inr (.inr _) => .inl (.inl 0)

private theorem inject (r s : ℕ) : Function.Injective (code r s) := by
  apply Function.LeftInverse.injective (g:=decode r s)
  rintro ((i|i)|i)
  · induction i using Fin.cases <;> rfl
  · rfl
  · rfl

private theorem zero_sink : ∀ i,¬Pivot.edge Iterated.seed 0 i := by decide
private theorem old_edges : ∀ i j : Fin 15, Pivot.edge Iterated.seed i.succ j.succ ↔
    Pivot.edge Pivot.LeafTrials.g1 i j := by decide

theorem preserved (r s : ℕ) (u v : Labels r s) (h : Mixed r s u v) :
    Pivot.Arc (forest r) (empty s) (code r s u) (code r s v) := by
  rcases u with (i|i)|i <;> rcases v with (j|j)|j
  · cases i using Fin.cases with
    | zero => exact False.elim (zero_sink j h)
    | succ a =>
      cases j using Fin.cases with
      | zero => exact True.intro
      | succ b => exact (old_edges a b).mp h
  · exact h.elim
  · change i=0 at h; cases h; exact True.intro
  · change j=0 at h; cases h; exact True.intro
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim

/-- With nonempty groups on both sides, one pivot gives 2n−3. -/
theorem both_positive (r s : ℕ) (hr : 0<r) (hs : 0<s) :
    Universal (Mixed r s) (2*(16+r+s)-3) := by
  let P := Pivot.from_forests (D:=forest r) (E:=empty s) (T:=Mixed r s)
    ⟨code r s,inject r s⟩ (preserved r s) (15+r) s
    (by intro V _ R ht room; exact forest_bound r R ht (by omega))
    (by exact @empty_bound s)
  intro V _ R ht room
  apply Pivot.single P R ht
  change (2*(15+r)-1)+(2*s-1)+1≤Fintype.card V
  omega

private def atZero : Labels 0 1 → Fin 17
  | .inl (.inl i) => i.castSucc
  | .inl (.inr i) => i.elim0
  | .inr _ => 16

private theorem base : Universal (Mixed 0 1) 32 := by
  intro V _ R ht room
  exact ForestBudget.transport (D:=Mixed 0 1) (E:=Pivot.edge Pivot.LeafTrials.g17)
    ⟨atZero,by decide⟩ (by decide) (by exact @Pivot.LeafTrials.stage1rep0Out) R ht room

/-- The requested opposite leaf, for every number of incoming leaves, including zero. -/
theorem one_opposite (r : ℕ) : Universal (Mixed r 1) (2*(17+r)-2) := by
  cases r with
  | zero => exact @base
  | succ k =>
    intro V _ R ht room
    exact both_positive (k+1) 1 (by omega) (by decide) R ht (by omega)

end SumnerLocal.ThreeArmBounds.LeafStep.MixedAtZero
