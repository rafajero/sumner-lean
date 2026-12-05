import Sumner_ForkExchange

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSites
open MixedBrooms SinkExtension LeafTransfer Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open PendantPivot ForkExchange

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

structure Pendant {X : Type} (D : X → X → Prop) (p : X) (side : Bool) (v : X) : Prop where
  apart : p≠v
  present : orient D side p v
  only : ∀ x y,D x y → (x=v ∨ y=v) → if side then x=p ∧ y=v else x=v ∧ y=p

theorem original {G : Edges 16} {p v : Fin 16} {dir : Bool}
    (mark : TwinLeaves.leafOn G p dir v=true) : Pendant (edge G) p (!dir) v := by
  cases dir <;> simp [TwinLeaves.leafOn] at mark
  all_goals
    rcases mark with ⟨⟨vp,e⟩,every⟩
    refine ⟨Ne.symm vp,e,?_⟩
    intro x y xy hit
    have h := every x y xy
    simp
    tauto

theorem keep {X : Type} {D : X → X → Prop} {p v : X} {side : Bool}
    (h : Pendant D p side v) (dir : Bool) (m : ℕ) :
    Pendant (LeafTransfer.Add D p dir m) (.inl p) side (.inl v) := by
  refine ⟨fun eq => h.apart (Sum.inl.inj eq),?_,?_⟩
  · cases side <;> exact h.present
  · rintro (x|x) (y|y) xy hit
    · have old := h.only x y xy (by simpa using hit)
      cases side <;> simpa using old
    · have xv : x=v := by simpa using hit
      exact (h.apart (xy.1.symm.trans xv)).elim
    · have yv : y=v := by simpa using hit
      exact (h.apart (xy.1.symm.trans yv)).elim
    · exact xy.elim

theorem new_leaf {X : Type} (D : X → X → Prop) (p : X) (side : Bool) {m : ℕ} (j : Fin m) :
    Pendant (LeafTransfer.Add D p side m) (.inl p) side (.inr j) := by
  refine ⟨Sum.noConfusion,?_,?_⟩
  · cases side <;> exact ⟨rfl,rfl⟩
  · rintro (x|x) (y|y) xy hit <;> cases side <;> simp_all [LeafTransfer.Add]

def old {X : Type} (r t : ℕ) (x : X) : (X ⊕ Fin t) ⊕ Fin r := .inl (.inl x)

def fourLabels {X : Type} (l : Fin 3 ↪ X) (r t : ℕ) :
    Fin 4 ↪ ((X ⊕ Fin t) ⊕ Fin (r+1)) where
  toFun := Fin.lastCases (.inr 0) (fun i => old (r+1) t (l i))
  inj' := by
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [old,l.injective.eq_iff]

theorem four_marks {X : Type} {D : X → X → Prop} {p : X} {b : Bool} (l : Fin 3 ↪ X)
    (h : ∀ i,Pendant D p (!b) (l i)) (r t : ℕ) :
    Leaves (Growth D p b (r+1) t) (old (r+1) t p) (!b) (fourLabels l r t) := by
  have each (i : Fin 4) : Pendant (Growth D p b (r+1) t) (old (r+1) t p) (!b) (fourLabels l r t i) := by
    cases i using Fin.lastCases with
    | last => simpa [fourLabels,old,Growth] using new_leaf (LeafTransfer.Add D p b t) (.inl p) (!b) (0 : Fin (r+1))
    | cast i => simpa [fourLabels,old,Growth] using keep (keep (h i) b t) (!b) (r+1)
  exact ⟨fun i => (each i).apart,fun i => (each i).present,fun i => (each i).only⟩

theorem lift_fork {X : Type} (D : X → X → Prop) (p a b c : X) (dir sign : Bool) (r t : ℕ)
    (pb : p≠b) (pc : p≠c) (x y) (h : Growth (Fork D a b c sign) p dir r t x y) :
    Fork (Growth D p dir r t) (old r t a) (old r t b) (old r t c) sign x y := by
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> cases sign <;>
    simp_all [ForkExchange.Fork,Growth,LeafTransfer.Add,old]

/-- The numerical certificate is inherited with its full pointwise saving. -/
theorem labelled {X : Type} {D : X → X → Prop} {p : X} {dir : Bool} (l : Fin 3 ↪ X)
    (h : ∀ i,Pendant D p (!dir) (l i)) (sign : Bool) (r t M : ℕ)
    (base : Universal (Growth D p dir (r+1) t) M) :
    Universal (Growth (Fork D (l 0) (l 1) (l 2) sign) p dir (r+1) t) M := by
  intro V _ R ht room
  obtain ⟨f,fa⟩ := exchange (four_marks l h r t) sign (by exact @base) R ht room
  refine ⟨f,fun x y e => ?_⟩
  exact fa x y (lift_fork D p (l 0) (l 1) (l 2) dir sign (r+1) t (h 1).apart (h 2).apart x y e)

noncomputable abbrev site (i : Fin 121) := TwinSites.catalog.get i
noncomputable def triple (i : Fin 121) (s : Equiv.Perm (Fin 3)) : Fin 3 ↪ Fin 16 :=
  s.toEmbedding.trans ⟨(site i).data.leaves,(site i).data.inj⟩
noncomputable def tree (i : Fin 121) (s : Equiv.Perm (Fin 3)) (sign : Bool) :=
  Fork (edge (site i).site.G) (triple i s 0) (triple i s 1) (triple i s 2) sign

theorem marks (i : Fin 121) (s : Equiv.Perm (Fin 3)) (j : Fin 3) :
    Pendant (edge (site i).site.G) (site i).site.p (!(site i).site.outgoing) (triple i s j) :=
  original ((site i).data.pendant (s j))

theorem at_cost (i : Fin 121) (s : Equiv.Perm (Fin 3)) (sign : Bool) (r t : ℕ) :
    Universal (Growth (tree i s sign) (site i).site.p (site i).site.outgoing (r+1) t)
      (29+2*(r+1)+2*t+(site i).site.cost (r+1) t) :=
  labelled (triple i s) (marks i s) sign r t _ (by intro V _ R ht room; exact (site i).site.proved _ _ R ht room)

theorem ordinary (i : Fin 121) (s : Equiv.Perm (Fin 3)) (sign : Bool) (r t : ℕ) :
    Universal (Growth (tree i s sign) (site i).site.p (site i).site.outgoing (r+1) t)
      (30+2*(r+1)+2*t) := by
  have cap : ∀ j : Fin 121,(site j).site.cap≤1 := by decide
  intro V _ R ht room
  exact at_cost i s sign r t R ht (by have := (site i).site.bounded (r+1) t; have := cap i; omega)

theorem strong (i : Fin 121) (s : Equiv.Perm (Fin 3)) (sign : Bool) (r t : ℕ)
    (h : (site i).site.cap=0) :
    Universal (Growth (tree i s sign) (site i).site.p (site i).site.outgoing (r+1) t)
      (29+2*(r+1)+2*t) := by
  intro V _ R ht room
  exact at_cost i s sign r t R ht (by have := (site i).site.bounded (r+1) t; omega)

end SumnerLocal.ThreeArmBounds.Pivot.ForkSites
