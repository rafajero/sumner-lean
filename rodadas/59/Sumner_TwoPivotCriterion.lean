import Sumner_LeafAtSecondPivot

namespace SumnerLocal.ThreeArmBounds.LeafTransfer
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

private theorem lift_safe {X : Type} {D : X → X → Prop} {p q : X} {b d : Bool}
    (keep : Finset X) (safe : ∀ i∈keep,i=p ∨ orient D (!b) p i) (s : ℕ) :
    ∀ i∈keep.map (Function.Embedding.inl : X ↪ X ⊕ Fin s),
    i=Sum.inl p ∨ orient (Add D q d s) (!b) (.inl p) i := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  rcases safe j hj with rfl|a
  · exact Or.inl rfl
  · cases b <;> exact Or.inr a

/-- Choose which parent to extend last, using the budget of each deleted
forest with the other leaves already attached. The two counts are independent. -/
theorem two_pivots {X U W : Type} [Fintype X] {D : X → X → Prop}
    {F : U → U → Prop} {H : W → W → Prop} {p q : X} {b d : Bool}
    (cp : Cut D p b F) (cq : Cut D q d H) (q' : U) (p' : W)
    (hq : cp.label q=some q') (hp : cq.label p=some p')
    (P Q : Finset X) (sp : ∀ i∈P,i=p ∨ orient D (!b) p i)
    (sq : ∀ i∈Q,i=q ∨ orient D (!d) q i)
    (r s M Kp Kq Bp Bq : ℕ)
    (paxis : Universal (Add D p b r) Kp) (qaxis : Universal (Add D q d s) Kq)
    (fp : Universal (Add F q' d s) Bp) (fq : Universal (Add H p' b r) Bq)
    (choice : (Kp+2*s≤M ∧ Bq+s+(Fintype.card X+r-Q.card)≤M) ∨
              (Kq+2*r≤M ∧ Bp+r+(Fintype.card X+s-P.card)≤M)) :
    Universal (Add (Add D p b r) (.inl q) d s) M := by
  intro V _ R law room
  rcases choice with ⟨old,forest⟩ | ⟨old,forest⟩
  · apply transfer (cq.lift p p' hp b r) (by exact @paxis) (by exact @fq)
      (Q.map Function.Embedding.inl) (lift_safe Q sq r) s M old _ R law room
    simpa only [Fintype.card_sum,Fintype.card_fin,card_map] using forest
  · apply swap D p q b d r s (M:=M) _ R law room
    intro V' _ R' law' room'
    apply transfer (cp.lift q q' hq d s) (by exact @qaxis) (by exact @fp)
      (P.map Function.Embedding.inl) (lift_safe P sp s) r M old _ R' law' room'
    simpa only [Fintype.card_sum,Fintype.card_fin,card_map] using forest

/-- A component containing the surviving pivot is embedded before the rest
of the forest. Its bound grows with slope two only until the packing term dominates. -/
theorem surviving_component {X U W : Type} [Fintype X] {D : X → X → Prop}
    {F : U → U → Prop} {H : W → W → Prop} {q d} (c : Cut D q d F)
    (P : Finset X) (sp : ∀ i∈P,i=q ∨ orient D (!d) q i)
    {A B C : ℕ} (component : Universal D A) (deleted : Universal F B) (rest : Universal H C)
    (s : ℕ) : Universal (Add (ForestBudget.Split D H) (.inl q) d s)
       (max (A+2*s) (max (B+(Fintype.card X-P.card)) (Fintype.card X+C)+s)) := by
  intro V _ R law room
  apply pack_add q d s (A:=max (A+2*s) (B+s+(Fintype.card X-P.card))) (B:=C)
    _ (by exact @rest) R law (by omega)
  intro V' _ R' law' size
  apply transfer c (by exact @component) (by exact @deleted) P sp s _ (by omega) _ R' law' size
  omega

end SumnerLocal.ThreeArmBounds.LeafTransfer
