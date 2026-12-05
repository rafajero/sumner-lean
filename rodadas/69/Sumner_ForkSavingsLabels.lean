import Sumner_ForkSavings

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavings
open MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

/-- The round-65 rewiring, with the original vertex labels left in place. -/
def Rewire {X : Type} (D : X → X → Prop) (a b c : X) (s : Bool) (u v : X) : Prop :=
  (D u v ∧ u ≠ b ∧ v ≠ b ∧ u ≠ c ∧ v ≠ c) ∨
    (if s then u=a ∧ (v=b ∨ v=c) else v=a ∧ (u=b ∨ u=c))

abbrev Labelled {X : Type} (D : X → X → Prop) (p : X) (dir : Bool) (l : Fin 3 ↪ X)
    (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) :=
  PendantPivot.Growth (Rewire D (l (q 0)) (l (q 1)) (l (q 2)) s) p dir 0 t

private def reindex {W : Type} (q : Equiv.Perm (Fin 3)) : Option W ⊕ Fin 3 ↪ Option W ⊕ Fin 3 :=
  Function.Embedding.sumMap (.refl _) q.symm.toEmbedding

private theorem base_map {X W : Type} {D : X → X → Prop} {F : W → W → Prop} {x : W}
    (i : X ↪ Option W ⊕ Fin 3) (l : Fin 3 ↪ X) (hl : ∀ k,i (l k)=.inr k)
    (arcs : ∀ u v,D u v → LeafTransfer.Add (PendantPivot.Trunk F {x}) none false 3 (i u) (i v))
    (q : Equiv.Perm (Fin 3)) (s : Bool) : ∀ u v,
    Rewire D (l (q 0)) (l (q 1)) (l (q 2)) s u v →
    Attach (PendantPivot.Trunk F {x}) none s (reindex q (i u)) (reindex q (i v)) := by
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
    · exact Bool.noConfusion a.2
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

private theorem grow_on_labels {X W : Type} {F : W → W → Prop} {x : W} {D : X → X → Prop}
    {p : X} {s : Bool} (i : X ↪ Option W ⊕ Fin 3) (hp : i p=.inl none)
    (old : ∀ u v,D u v → Attach (PendantPivot.Trunk F {x}) none s (i u) (i v)) (t M : ℕ)
    (cert : Universal (Tree F x t s) M) : Universal (PendantPivot.Growth D p true 0 t) M := by
  intro V _ R ht size
  apply ForestBudget.transport (D:=PendantPivot.Growth D p true 0 t) (E:=Tree F x t s)
    (growMap i t) _ (by exact @cert) R ht size
  rintro ((u|u)|u) ((v|v)|v) h
  all_goals try exact Fin.elim0 u
  all_goals try exact Fin.elim0 v
  · have a := old u v h
    generalize hu : i u=iu at a
    generalize hv : i v=iv at a
    rcases iu with k|k <;> rcases iv with w|w <;>
      simp_all [growMap,Tree,Attach,PendantPivot.Forward,LeafTransfer.Add]
  · obtain ⟨rfl,_⟩ := h
    simp [growMap,hp,Tree,Attach,PendantPivot.Forward,LeafTransfer.Add]
  · exact Bool.noConfusion h.2
  · exact h.elim

/-- Permute the original three leaf labels and reverse the graph if needed. -/
theorem catalogue_map {X W : Type} (D : X → X → Prop) (p : X)
    (dir : Bool) (F : W → W → Prop) (x : W) (i : X ↪ Option W ⊕ Fin 3) (l : Fin 3 ↪ X)
    (hp : i p=.inl none) (hl : ∀ k,i (l k)=.inr k)
    (arcs : ∀ u v,orient D dir u v → LeafTransfer.Add (PendantPivot.Trunk F {x}) none false 3 (i u) (i v))
    (q : Equiv.Perm (Fin 3)) (s : Bool) (t M : ℕ)
    (cert : Universal (Tree F x t (if dir then s else !s)) M) :
    Universal (Labelled D p dir l q s t) M := by
  have mapped := base_map i l hl arcs q
  have rp : (i.trans (reindex q)) p=.inl none := by simp [reindex,hp]
  cases dir
  · apply PendantPivot.reversed
    intro V _ R ht size
    apply grow_on_labels (i.trans (reindex q)) rp _ t M (by exact @cert) R ht size
    intro u v e
    apply mapped (!s) u v
    change Rewire D _ _ _ s v u at e
    cases s <;> simp_all [Rewire,orient] <;> tauto
  · intro V _ R ht size
    exact grow_on_labels (i.trans (reindex q)) rp (mapped s) t M (by exact @cert) R ht size

structure Site where
  id : String
  base : Edges 16
  pivot : Fin 16
  outgoing : Bool
  leaves : Fin 3 ↪ Fin 16
  first : ℕ
  improved : ℕ
  saveTwo : ∀ q s t, first ≤ t → Universal (Labelled (edge base) pivot outgoing leaves q s t) (28+2*t)
  saveFour : ∀ q s t, improved ≤ t → Universal (Labelled (edge base) pivot outgoing leaves q s t) (26+2*t)

def siteFrom (id : String) (G : Edges 16) (p : Fin 16) (dir : Bool) (l : Fin 3 ↪ Fin 16)
    (F : Edges 12) (x w : Fin 12) (i : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3)
    (hp : i p=.inl none) (hl : ∀ k,i (l k)=.inr k)
    (arcs : ∀ u v,orient (edge G) dir u v →
      LeafTransfer.Add (PendantPivot.Trunk (edge F) {x}) none false 3 (i u) (i v))
    (nx : x ≠ w) (source : ∀ u, ¬edge F u w) {B C : ℕ}
    (whole : Universal (edge F) B) (cut : Universal (RootSlack.Without (edge F) w) C) : Site := by
  refine ⟨id,G,p,dir,l,B-12,max B (C+2)-12,?_,?_⟩
  · intro q s t h V _ R ht size
    apply catalogue_map (edge G) p dir (edge F) x i l hp hl arcs q s t _ _ R ht size
    intro U _ S law room
    exact two_saved (edge F) x _ (by exact @whole) (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega) S law (by rw [Fintype.card_fin]; omega)
  · intro q s t h V _ R ht size
    apply catalogue_map (edge G) p dir (edge F) x i l hp hl arcs q s t _ _ R ht size
    intro U _ S law room
    exact four_saved (edge F) x w nx source _ (by exact @whole) (by exact @cut)
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega) S law (by rw [Fintype.card_fin]; omega)

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavings
