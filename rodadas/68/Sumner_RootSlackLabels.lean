import Sumner_RootSlack

namespace SumnerLocal.ThreeArmBounds.Pivot.RootSlack
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

private def moveOldLeaves (Z : Type) (a t : ℕ) : (Z ⊕ Fin a) ⊕ Fin t ≃ (Z ⊕ Fin t) ⊕ Fin a :=
  (Equiv.sumAssoc Z (Fin a) (Fin t)).trans <|
    (Equiv.sumCongr (Equiv.refl Z) (Equiv.sumComm (Fin a) (Fin t))).trans <|
      (Equiv.sumAssoc Z (Fin t) (Fin a)).symm

private def joinLeaves (a r : ℕ) : Fin a ⊕ Fin r ↪ Fin (a+r) :=
  ⟨Sum.elim (Fin.castAdd r) (Fin.natAdd a), by
    rintro (i|k) (j|l) eq <;> have val := congrArg Fin.val eq <;>
      simp only [Sum.elim_inl,Sum.elim_inr,Fin.castAdd,Fin.natAdd] at val
    · exact congrArg Sum.inl (Fin.ext val)
    · change i.val=a+l.val at val; have := i.isLt; omega
    · change a+k.val=j.val at val; have := j.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))⟩

private def orderLabels (Z : Type) (a r t : ℕ) :
    ((Z ⊕ Fin a) ⊕ Fin t) ⊕ Fin r ↪ (Z ⊕ Fin t) ⊕ Fin (a+r) :=
  ((Equiv.sumCongr (moveOldLeaves Z a t) (Equiv.refl (Fin r))).trans
    (Equiv.sumAssoc (Z ⊕ Fin t) (Fin a) (Fin r))).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl _) (joinLeaves a r))

private theorem regroup {W : Type} (F : W → W → Prop) (x : W) (a r t : ℕ) (u v)
    (e : PendantPivot.Growth (LeafTransfer.Add (PendantPivot.Trunk F {x}) none false a)
      (.inl none) true r t u v) :
    PendantPivot.Family F {x} (a+r) t
      (orderLabels (Option W) a r t u) (orderLabels (Option W) a r t v) := by
  rcases u with (((u|i)|j)|l) <;> rcases v with (((v|i')|j')|l') <;>
    simp_all [orderLabels,moveOldLeaves,PendantPivot.Growth,PendantPivot.Family,PendantPivot.Forward,LeafTransfer.Add,
      Equiv.sumAssoc,Equiv.sumComm,Equiv.sumCongr,Equiv.trans]

/-- Transport the choices to a labelled family, keeping the original pivot
and original branch root as the two distinguished labels. -/
theorem labelled {X W V : Type} {D : X → X → Prop} {p z : X} (F : W → W → Prop)
    (x : W) (a : ℕ) (i : X ↪ Option W ⊕ Fin a)
    (ip : i p = .inl none) (iz : i z = .inl (some x))
    (arcs : ∀ u v, D u v → LeafTransfer.Add (PendantPivot.Trunk F {x}) none false a (i u) (i v))
    {r t k : ℕ} {R : V → V → Prop}
    (h : RootOptions (PendantPivot.Family F {x} (a+r) t) (.inl (.inl none)) (.inl (.inl (some x))) R k) :
    RootOptions (PendantPivot.Growth D p true r t) (.inl (.inl p)) (.inl (.inl z)) R k := by
  let j := Function.Embedding.sumMap i (Function.Embedding.refl (Fin t))
  let m := Function.Embedding.sumMap j (Function.Embedding.refl (Fin r))
  let e := m.trans (orderLabels (Option W) a r t)
  have jp : j (.inl p) = .inl (.inl none) := congrArg Sum.inl ip
  have ep : e (.inl (.inl p)) = .inl (.inl none) := by
    change orderLabels (Option W) a r t (.inl (.inl (i p))) = _
    rw [ip]
    rfl
  have ez : e (.inl (.inl z)) = .inl (.inl (some x)) := by
    change orderLabels (Option W) a r t (.inl (.inl (i z))) = _
    rw [iz]
    rfl
  obtain ⟨v,h⟩ := h
  refine ⟨v,fun S small => ?_⟩
  obtain ⟨f,fe,fp,fz⟩ := h S small
  refine ⟨e.trans f,?_,by simpa only [Function.Embedding.trans_apply,ep] using fp,
    by simpa only [Function.Embedding.trans_apply,ez] using fz⟩
  intro u v edge
  exact fe _ _ (regroup F x a r t _ _
    (LeafTransfer.map_arrows j jp (LeafTransfer.map_arrows i ip arcs true t) false r u v edge))

private theorem mirror {X : Type} {D E : X → X → Prop} (flip : ∀ u v, D u v → E v u)
    (p : X) (b : Bool) (t : ℕ) (u v) (e : LeafTransfer.Add D p b t u v) : LeafTransfer.Add E p (!b) t v u := by
  rcases u with i|i <;> rcases v with j|j <;> cases b <;> simp_all [LeafTransfer.Add]

theorem reversed {X V : Type} (D : X → X → Prop) (p z : X) (R : V → V → Prop)
    (r t k : ℕ) (h : RootOptions (PendantPivot.Growth (rev D) p true r t)
      (.inl (.inl p)) (.inl (.inl z)) (rev R) k) :
    RootOptions (PendantPivot.Growth D p false r t) (.inl (.inl p)) (.inl (.inl z)) R k := by
  obtain ⟨v,h⟩ := h
  refine ⟨v,fun S small => ?_⟩
  obtain ⟨f,fe,fp,fz⟩ := h S small
  exact ⟨f,fun u v e => fe v u (mirror (mirror (D:=D) (E:=rev D) (fun _ _ h => h) p false t)
    (.inl p) true r u v e),fp,fz⟩

theorem without_certificate {n m B : ℕ} (F : Edges n) (w : Fin n) (E : Edges m)
    (i : Fin n → Fin m) (inj : Function.Injective (fun u : {v : Fin n // v ≠ w} => i u.val))
    (arcs : ∀ (u v : Fin n), u ≠ w → v ≠ w → edge F u v → edge E (i u) (i v))
    (bound : Universal (edge E) B) : Universal (Without (edge F) w) B :=
  ForestBudget.transport ⟨_,inj⟩ (fun u v h => arcs u.val v.val u.property v.property h) (by exact @bound)

structure Site where
  id : String
  tree : Edges 16
  pivot : Fin 16
  root : Fin 16
  outgoing : Bool
  minimum : ℕ
  certified : ∀ {V : Type} [Fintype V] (R : V → V → Prop), Tournament R →
    ∀ (r t q : ℕ), minimum+q ≤ t → 28+2*r+2*t ≤ Fintype.card V →
    RootOptions (PendantPivot.Growth (edge tree) pivot outgoing r t)
      (.inl (.inl pivot)) (.inl (.inl root)) R (q+1)

end SumnerLocal.ThreeArmBounds.Pivot.RootSlack
