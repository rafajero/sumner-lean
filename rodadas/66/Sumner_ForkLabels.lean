import Sumner_ThreeFork

namespace SumnerLocal.ThreeArmBounds.Pivot.ThreeFork
open MixedBrooms SinkExtension Attachment.Graft LeafTransfer
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open PendantPivot

/-- Reorder the three interchangeable labels, leaving the pivot and the
original branch fixed. -/
def reindex {W : Type} (s : Equiv.Perm (Fin 3)) : Option W ⊕ Fin 3 ↪ Option W ⊕ Fin 3 :=
  Function.Embedding.sumMap (.refl _) s.symm.toEmbedding

private theorem fork_labels {X W : Type} [DecidableEq W] {D : X → X → Prop}
    {F : W → W → Prop} {x : W} (i : X ↪ Option W ⊕ Fin 3) (l : Fin 3 ↪ X)
    (hl : ∀ k,i (l k)=.inr k)
    (arcs : ∀ u v,D u v → Add (Trunk F {x}) none false 3 (i u) (i v))
    (q : Equiv.Perm (Fin 3)) (s : Bool) : ∀ u v,
    ForkExchange.Fork D (l (q 0)) (l (q 1)) (l (q 2)) s u v →
    Attach (Trunk F {x}) none s (reindex q (i u)) (reindex q (i v)) := by
  have two : ∀ k : Fin 3,k≠1 → k≠2 → k=0 := by decide
  have tip {z : X} (h1 : z≠l (q 1)) (h2 : z≠l (q 2)) {a : Fin 3} (iz : i z=.inr a) :
      q.symm a=0 := by
    have avoid (j : Fin 3) (nz : z≠l (q j)) : q.symm a≠j := by
      intro eq
      apply nz
      apply i.injective
      rw [iz,hl,←eq,q.apply_symm_apply]
    exact two _ (avoid 1 h1) (avoid 2 h2)
  intro u v e
  rcases e with ⟨uv,u1,_,u2,_⟩|new
  · have a := arcs u v uv
    generalize hu : i u=iu at a ⊢
    generalize hv : i v=iv at a ⊢
    rcases iu with k|k <;> rcases iv with m|m
    · exact a
    · exact (Bool.noConfusion a.2)
    · exact ⟨tip u1 u2 hu,a.1⟩
    · exact a.elim
  · cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at new <;>
      rcases new with ⟨rfl,rfl|rfl⟩ <;> simp [hl,reindex,Attach,Tips]

private def growMap {X W : Type} (i : X ↪ Option W ⊕ Fin 3) (t : ℕ) :
    (X ⊕ Fin t) ⊕ Fin 0 ↪ (Option W ⊕ Fin t) ⊕ Fin 3 :=
  let f : (Option W ⊕ Fin 3) ⊕ Fin t ↪ (Option W ⊕ Fin t) ⊕ Fin 3 :=
    ⟨fun v => match v with
      | .inl (.inl u) => .inl (.inl u) | .inl (.inr j) => .inr j | .inr k => .inl (.inr k),
      by rintro ((u|u)|u) ((v|v)|v) h <;> simp_all⟩
  let skip : (X ⊕ Fin t) ⊕ Fin 0 ↪ X ⊕ Fin t := ⟨Sum.elim id Fin.elim0,by
    rintro (u|u) (v|v) h
    exacts [congrArg Sum.inl h,Fin.elim0 v,Fin.elim0 u,Fin.elim0 u]⟩
  (skip.trans (Function.Embedding.sumMap i (.refl _))).trans f

theorem growth {X W : Type} [DecidableEq W] {F : W → W → Prop} {x : W} {D : X → X → Prop}
    {p : X} {s : Bool} (i : X ↪ Option W ⊕ Fin 3) (hp : i p=.inl none)
    (old : ∀ u v,D u v → Attach (Trunk F {x}) none s (i u) (i v)) (t M : ℕ)
    (cert : Universal (Proto F x t s) M) : Universal (Growth D p true 0 t) M := by
  intro V _ R law size
  apply ForestBudget.transport (D:=Growth D p true 0 t) (E:=Proto F x t s) (growMap i t) _ (by exact @cert) R law size
  rintro ((u|u)|u) ((v|v)|v) h
  all_goals try exact Fin.elim0 u
  all_goals try exact Fin.elim0 v
  · have a := old u v h
    generalize hu : i u=iu at a
    generalize hv : i v=iv at a
    rcases iu with k|k <;> rcases iv with w|w <;>
      simp_all [growMap,Proto,Attach,Forward,LeafTransfer.Add]
  · obtain ⟨rfl,_⟩ := h
    simp [growMap,hp,Proto,Attach,Forward,LeafTransfer.Add]
  · exact Bool.noConfusion h.2
  · exact h.elim

/-- Both signs and every permutation of the three original labels. The site
is normalized by reversing all arcs when its branch points into the pivot. -/
theorem catalogue_map {X W : Type} [DecidableEq W] (D : X → X → Prop) (p : X)
    (dir : Bool) (F : W → W → Prop) (x : W) (i : X ↪ Option W ⊕ Fin 3) (l : Fin 3 ↪ X)
    (hp : i p=.inl none) (hl : ∀ k,i (l k)=.inr k)
    (arcs : ∀ u v,orient D dir u v → Add (Trunk F {x}) none false 3 (i u) (i v))
    (q : Equiv.Perm (Fin 3)) (s : Bool) (t M : ℕ) (cert : ∀ sign,Universal (Proto F x t sign) M) :
    Universal (Growth (ForkExchange.Fork D (l (q 0)) (l (q 1)) (l (q 2)) s) p dir 0 t) M := by
  have mapped := fork_labels i l hl arcs q
  have rp : (i.trans (reindex q)) p=.inl none := by simp [reindex,hp]
  cases dir
  · apply PendantPivot.reversed
    intro V _ R law size
    apply growth (i.trans (reindex q)) rp _ t M (by exact @cert (!s)) R law size
    intro u v h
    apply mapped (!s) u v
    change ForkExchange.Fork D _ _ _ s v u at h
    cases s <;> simp_all [ForkExchange.Fork,orient] <;> tauto
  · intro V _ R law size
    exact growth (i.trans (reindex q)) rp (mapped s) t M (by exact @cert s) R law size

end SumnerLocal.ThreeArmBounds.Pivot.ThreeFork
