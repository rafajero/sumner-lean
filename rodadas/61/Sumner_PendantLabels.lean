import Sumner_PendantPivot

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantPivot
open Finset MixedBrooms SinkExtension LeafTransfer
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

/-- Keep the old labels and add r leaves in the opposite direction and t
in the chosen direction at the same original vertex. -/
abbrev Growth {X : Type} (D : X → X → Prop) (p : X) (b : Bool) (r t : ℕ) :=
  LeafTransfer.Add (LeafTransfer.Add D p b t) (.inl p) (!b) r

private def join (a r : ℕ) : Fin a ⊕ Fin r ↪ Fin (a+r) :=
  ⟨Sum.elim (Fin.castAdd r) (Fin.natAdd a), by
    rintro (i|k) (j|l) eq <;> have h := congrArg Fin.val eq <;>
      simp only [Sum.elim_inl,Sum.elim_inr,Fin.castAdd,Fin.natAdd] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · change i.val=a+l.val at h; have := i.isLt; omega
    · change a+k.val=j.val at h; have := j.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))⟩

private def reindex {Z : Type} (a r t : ℕ) :
    ((Z ⊕ Fin a) ⊕ Fin t) ⊕ Fin r ↪ (Z ⊕ Fin t) ⊕ Fin (a+r) :=
  ⟨fun z => match z with
    | .inl (.inl (.inl x)) => .inl (.inl x)
    | .inl (.inl (.inr i)) => .inr (join a r (.inl i))
    | .inl (.inr j) => .inl (.inr j)
    | .inr k => .inr (join a r (.inr k)),
   by rintro (((x|i)|j)|k) (((y|h)|l)|v) eq <;> simp_all⟩

private theorem regroup {W : Type} (F : W → W → Prop) (roots : Finset W) (a r t : ℕ)
    (x y) (h : Growth (LeafTransfer.Add (Trunk F roots) none false a) (.inl none) true r t x y) :
    Family F roots (a+r) t (reindex a r t x) (reindex a r t y) := by
  rcases x with (((x|i)|j)|k) <;> rcases y with (((y|u)|v)|w) <;>
    simp_all [Growth,Family,Forward,LeafTransfer.Add,reindex]

/-- The template may be applied to any injectively labelled subgraph preserving its arrows. -/
theorem labelled {X W : Type} {D : X → X → Prop} {p : X} (F : W → W → Prop)
    (roots : Finset W) (a : ℕ) (i : X ↪ Option W ⊕ Fin a) (hp : i p=.inl none)
    (old : ∀ u v,D u v → LeafTransfer.Add (Trunk F roots) none false a (i u) (i v))
    {r t M : ℕ} (h : Universal (Family F roots (a+r) t) M) :
    Universal (Growth D p true r t) M := by
  let j := Function.Embedding.sumMap i (Function.Embedding.refl (Fin t))
  let k := Function.Embedding.sumMap j (Function.Embedding.refl (Fin r))
  have jp : j (.inl p)=.inl (.inl none) := congrArg Sum.inl hp
  intro V _ R ht size
  obtain ⟨f,arcs⟩ := h R ht size
  refine ⟨(k.trans (reindex a r t)).trans f,?_⟩
  intro x y xy
  apply arcs
  apply regroup F roots
  exact map_arrows j jp (map_arrows i hp old true t) false r x y xy

private theorem mirror {X : Type} {D E : X → X → Prop} (old : ∀ u v, D u v → E v u)
    (p : X) (b : Bool) (t : ℕ) (x y) (h : LeafTransfer.Add D p b t x y) :
    LeafTransfer.Add E p (!b) t y x := by
  rcases x with i|i <;> rcases y with j|j <;> cases b <;> simp_all [LeafTransfer.Add]

theorem reversed {X : Type} (D : X → X → Prop) (p : X) (r t M : ℕ)
    (h : Universal (Growth (rev D) p true r t) M) : Universal (Growth D p false r t) M := by
  intro V _ R ht size
  obtain ⟨f,arcs⟩ := h (rev R) (tournament_reverse ht) size
  refine ⟨f,?_⟩
  intro x y xy
  exact arcs y x (mirror (mirror (D:=D) (E:=rev D) (fun _ _ z => z) p false t)
    (.inl p) true r x y xy)

/-- An explicit finite labelling certifies the pruned tree in all tournaments
of the stated order, preserving every forest arc and the marked branch roots. -/
theorem pruned_certificate {W : Type} {n j M : ℕ} (F : W → W → Prop) (roots : Finset W)
    (H : Edges n) (i : Option W ⊕ Fin j → Fin n) (inj : Function.Injective i)
    (arcs : ∀ u v, Forward F roots j u v → edge H (i u) (i v))
    (h : Universal (edge H) M) : Universal (Forward F roots j) M :=
  ForestBudget.transport ⟨i,inj⟩ arcs (by exact @h)

structure Record where
  id : String
  tree : Edges 16
  pivot : Fin 16
  outgoing : Bool
  margin : ℕ
  prunedExtra : ℕ → ℕ
  certified : ∀ r t extra, margin≤r+2*t+extra → prunedExtra t≤extra →
    Universal (Growth (edge tree) pivot outgoing r t) (29+2*r+2*t+extra)

end SumnerLocal.ThreeArmBounds.Pivot.PendantPivot
