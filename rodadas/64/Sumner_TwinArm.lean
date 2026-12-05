import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.TwinArm
open MixedBrooms SinkExtension LeafTransfer
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open PendantPivot

/-- Demand one additional directed edge from u to v. -/
def WithArc {X : Type} (D : X → X → Prop) (u v : X) (i j : X) : Prop :=
  D i j ∨ (i=u ∧ j=v)

/-- An automorphism swapping u and v lets a copy realize either direction
between them in a tournament. This argument does not spend a host vertex. -/
theorem orient_twins {X : Type} (D : X → X → Prop) (u v : X) (ne : u≠v)
    (s : X ↪ X) (su : s u=v) (sv : s v=u) (auto : ∀ i j,D i j → D (s i) (s j))
    {M : ℕ} (old : Universal D M) : Universal (WithArc D u v) M := by
  intro V _ R ht room
  obtain ⟨f,fa⟩ := old R ht room
  by_cases e : R (f u) (f v)
  · refine ⟨f,?_⟩
    rintro i j (h|⟨rfl,rfl⟩)
    · exact fa _ _ h
    · exact e
  · refine ⟨s.trans f,?_⟩
    rintro i j (h|⟨rfl,rfl⟩)
    · exact fa _ _ (auto _ _ h)
    · change R (f (s i)) (f (s j))
      rw [su,sv]
      exact (ht _ _).mpr ⟨fun eq => ne (f.injective eq.symm),e⟩

/-- Replace the p--v attachment with u--v. true directs the new edge u to v.
The p--u edge and every other old edge are retained. -/
def Arm {X : Type} (D : X → X → Prop) (p u v : X) (forward : Bool) (i j : X) : Prop :=
  (D i j ∧ ¬ ((i=v ∧ j=p) ∨ (i=p ∧ j=v))) ∨
    (if forward then i=u ∧ j=v else i=v ∧ j=u)

private def oldLabel {X : Type} (r t : ℕ) (x : X) : (X ⊕ Fin t) ⊕ Fin r := .inl (.inl x)

private theorem forget_arm {X : Type} (D : X → X → Prop) (p u v : X) (b sign : Bool)
    (r t : ℕ) (i j) (h : Growth (Arm D p u v sign) p b r t i j) :
    WithArc (Growth D p b r t) (oldLabel r t (if sign then u else v))
      (oldLabel r t (if sign then v else u)) i j := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> cases sign <;>
    simp_all [WithArc,Arm,Growth,LeafTransfer.Add,oldLabel] <;> tauto

/-- Grow independent leaf sets at p, then transform two original twin leaves
into an arm using the very same bound. Both orientations of the interior edge
and both orientations of the original leaf side are allowed. -/
theorem growth {X : Type} (D : X → X → Prop) (p u v : X) (ne : u≠v)
    (s : X ↪ X) (sp : s p=p) (su : s u=v) (sv : s v=u)
    (auto : ∀ i j,D i j → D (s i) (s j)) (b sign : Bool) (r t M : ℕ)
    (old : Universal (Growth D p b r t) M) :
    Universal (Growth (Arm D p u v sign) p b r t) M := by
  let first := Function.Embedding.sumMap s (Function.Embedding.refl (Fin t))
  let lift := Function.Embedding.sumMap first (Function.Embedding.refl (Fin r))
  have rp : first (.inl p)=.inl p := congrArg Sum.inl sp
  have ar (i j) (h : Growth D p b r t i j) : Growth D p b r t (lift i) (lift j) :=
    map_arrows first rp (map_arrows s sp auto b t) (!b) r i j h
  have moved (x : X) : lift (oldLabel r t x)=oldLabel r t (s x) := rfl
  let l := if sign then u else v
  let h := if sign then v else u
  have diff : oldLabel r t l ≠ oldLabel r t h := by
    cases sign
    · simpa [l,h,oldLabel] using ne.symm
    · simpa [l,h,oldLabel] using ne
  have lh : lift (oldLabel r t l)=oldLabel r t h := by cases sign <;> simp [l,h,moved,su,sv]
  have hl : lift (oldLabel r t h)=oldLabel r t l := by cases sign <;> simp [l,h,moved,su,sv]
  have cert : Universal (WithArc (Growth D p b r t) (oldLabel r t l) (oldLabel r t h)) M :=
    orient_twins _ _ _ diff lift lh hl ar (by exact @old)
  intro V _ R law room
  obtain ⟨f,fa⟩ := cert R law room
  exact ⟨f,fun i j h => fa i j (forget_arm D p u v b sign r t i j h)⟩

/-- Finite labels suffice to certify a particular pair of original leaves. -/
theorem labelled {n : ℕ} (G : Edges n) (p u v : Fin n) (ne : u≠v) (pu : p≠u) (pv : p≠v)
    (pres : G.all (fun e => decide (edge G (Equiv.swap u v e.1) (Equiv.swap u v e.2)))=true)
    (b sign : Bool) (r t M : ℕ) (old : Universal (Growth (edge G) p b r t) M) :
    Universal (Growth (Arm (edge G) p u v sign) p b r t) M :=
  growth (edge G) p u v ne (Equiv.swap u v).toEmbedding (Equiv.swap_apply_of_ne_of_ne pu pv)
    (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
    (fun i j h => of_decide_eq_true (List.all_eq_true.mp pres (i,j) h)) b sign r t M (by exact @old)

end SumnerLocal.ThreeArmBounds.Pivot.TwinArm
