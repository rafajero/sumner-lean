import Sumner_PureLeafTransfer

namespace SumnerLocal.ThreeArmBounds.LeafTransfer
open SinkExtension

private noncomputable def distribute {U L : Type} : Option U ⊕ L ↪ Option (U ⊕ L) :=
  ⟨fun x => match x with
    | .inl none => none
    | .inl (some i) => some (.inl i)
    | .inr j => some (.inr j),
   by rintro ((_ | a) | a) ((_ | b) | b) h <;> simp_all⟩

/-- A cut at p survives the addition of leaves at another vertex q. -/
noncomputable def Cut.lift {X U : Type} {D : X → X → Prop} {p b} {F : U → U → Prop}
    (c : Cut D p b F) (q : X) (q' : U) (hq : c.label q=some q') (d : Bool) (t : ℕ) :
    Cut (Add D q d t) (.inl p) b (Add F q' d t) where
  label := (Function.Embedding.sumMap c.label (Function.Embedding.refl _)).trans distribute
  root := by change distribute (.inl (c.label p))=none; rw [c.root]; rfl
  arrows := by
    rintro (i|i) (j|j) h
    · have a := c.arrows i j h
      change Model (Add F q' d t) b (distribute (.inl (c.label i))) (distribute (.inl (c.label j)))
      cases hi : c.label i <;> cases hj : c.label j <;> simp only [hi,hj] at a <;> exact a
    · obtain ⟨rfl,rfl⟩ := h
      change Model _ _ (distribute (.inl (c.label i))) (some (.inr j))
      rw [hq]; exact ⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := h
      change Model _ _ (some (.inr i)) (distribute (.inl (c.label j)))
      rw [hq]; exact ⟨rfl,rfl⟩
    · exact h.elim

/-- Attach leaves to the first component of a disjoint union and pack that
component before the second. -/
private noncomputable def exchange {X Y Z : Type} : (X ⊕ Y) ⊕ Z ↪ (X ⊕ Z) ⊕ Y :=
  ⟨fun x => match x with
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr j) => .inr j
    | .inr k => .inl (.inr k),
   by rintro ((i|i)|i) ((j|j)|j) h <;> simp_all⟩

theorem pack_add {X Y : Type} [Fintype X] {D : X → X → Prop} {E : Y → Y → Prop}
    (p : X) (b : Bool) (t : ℕ) {A B : ℕ} (first : Universal (Add D p b t) A)
    (second : Universal E B) : Universal (Add (ForestBudget.Split D E) (.inl p) b t)
      (max A (Fintype.card X+t+B)) := by
  intro V _ R ht room
  obtain ⟨f,arcs⟩ := ForestBudget.pack (D:=Add D p b t) (E:=E)
    (by exact @first) (by exact @second) R ht (by simpa only [Fintype.card_sum,Fintype.card_fin] using room)
  refine ⟨exchange.trans f,?_⟩
  rintro ((i|i)|i) ((j|j)|j) h <;>
    apply arcs <;> simp [Add,ForestBudget.Split,exchange] at h ⊢ <;> exact h

/-- The order in which two distinct labelled sets of leaves are adjoined
can be exchanged without relabelling the core or reversing any arc. -/
theorem swap {X : Type} (D : X → X → Prop) (p q : X) (b d : Bool) (r s : ℕ) {M : ℕ}
    (other : Universal (Add (Add D q d s) (.inl p) b r) M) :
    Universal (Add (Add D p b r) (.inl q) d s) M := by
  intro V _ R ht room
  obtain ⟨f,arcs⟩ := other R ht room
  refine ⟨exchange.trans f,?_⟩
  rintro ((i|i)|i) ((j|j)|j) h <;>
    apply arcs <;> simp [exchange,Add] at h ⊢ <;> exact h

end SumnerLocal.ThreeArmBounds.LeafTransfer
