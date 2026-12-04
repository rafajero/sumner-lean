import Sumner_LeafCertificates

namespace SumnerLocal.ThreeArmBounds.Pivot.MixedBranch
open Finset MixedBrooms SinkExtension LeafTransfer
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

private noncomputable def growRight {U W Z : Type} : (U ⊕ (W ⊕ Unit)) ⊕ Z ↪ U ⊕ ((W ⊕ Z) ⊕ Unit) :=
  ⟨fun a => match a with
    | .inl (.inl x) => .inl x
    | .inl (.inr (.inl y)) => .inr (.inl (.inl y))
    | .inl (.inr (.inr z)) => .inr (.inr z)
    | .inr j => .inr (.inl (.inr j)),
   by rintro ((i|i|i)|i) ((j|j|j)|j) eq <;> simp_all⟩

private theorem grown_edges {U W : Type} (L : U → U → Prop) (F : W → W → Prop) (t : ℕ)
    (u v : (U ⊕ (W ⊕ Unit)) ⊕ Fin t) (h : Add (Arc L F) (.inr (.inr ())) true t u v) :
    Arc L (ForestBudget.Split F (Empty (Fin t))) (growRight u) (growRight v) := by
  rcases u with ((i|i|i)|i) <;> rcases v with ((j|j|j)|j) <;>
    simp_all [growRight,LeafTransfer.Add,Arc,ForestBudget.Split,LeafTransfer.Empty]

/-- Keep the complete forest on the leaf side, embed it first, then use
unoccupied labels for the new leaves. Old branches may have arbitrary shape. -/
theorem grow {X U W : Type} [Fintype W] {D : X → X → Prop} {p : X}
    {L : U → U → Prop} {F : W → W → Prop}
    (label : X ↪ U ⊕ (W ⊕ Unit)) (root : label p=.inr (.inr ()))
    (arrows : ∀ u v,D u v → Arc L F (label u) (label v))
    {A B : ℕ} (left : Universal L A) (right : Universal F B) (t : ℕ) :
    Universal (Add D p true t) ((2*A-1)+(2*max B (Fintype.card W+t)-1)+1) := by
  let z := Function.Embedding.sumMap label (Function.Embedding.refl (Fin t))
  have right' : Universal (ForestBudget.Split F (Empty (Fin t))) (max B (Fintype.card W+t)) := by
    intro V _ R law room
    apply ForestBudget.pack (D:=F) (E:=Empty (Fin t)) (b:=t) (by exact @right) _ R law room
    simpa only [Fintype.card_fin] using @empty_bound (Fin t) _
  let r := from_forests (z.trans growRight)
    (fun u v h => grown_edges L F t _ _ (map_arrows label root arrows true t u v h))
    A (max B (Fintype.card W+t)) (by exact @left) (by exact @right')
  exact @single _ _ r

theorem reverse_add {X : Type} {D E : X → X → Prop} (p : X) (t M : ℕ)
    (flip : ∀ u v,D u v → E v u) (h : Universal (Add E p true t) M) :
    Universal (Add D p false t) M := by
  intro V _ R ht room
  obtain ⟨f,hf⟩ := h (rev R) (tournament_reverse ht) room
  refine ⟨f,?_⟩
  rintro (u|u) (v|v) a
  · exact hf _ _ (flip _ _ a)
  · exact False.elim (by exact Bool.noConfusion a.2)
  · obtain ⟨rfl,_⟩ := a
    exact hf _ _ (show Add E _ true t _ _ from ⟨rfl,rfl⟩)
  · exact a.elim

structure Entry where
  id : String
  G : Edges 16
  pivot : Fin 16
  outgoing : Bool
  threshold : ℕ
  strong : ∀ t,threshold≤t → Universal (Add (edge G) pivot outgoing t) (29+2*t)
  sumner : ∀ t,(t=0 ∨ threshold≤t) → Universal (Add (edge G) pivot outgoing t) (30+2*t)

end SumnerLocal.ThreeArmBounds.Pivot.MixedBranch
