import Sumner_BilateralFork

namespace SumnerLocal.ThreeArmBounds.Pivot.BilateralFork
open MixedBrooms SinkExtension Attachment.Graft BranchJoin ForkSavings
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

abbrev Label {X : Type} (D : X → X → Prop) (p : X) (dir : Bool) (l : Fin 3 ↪ X)
    (q : Equiv.Perm (Fin 3)) (s : Bool) (r t : ℕ) :=
  PendantPivot.Growth (Rewire D (l (q 0)) (l (q 1)) (l (q 2)) s) p dir r t

private def sides {W : Type} (q : Equiv.Perm (Fin 3)) :
    Option W ⊕ Fin 3 ↪ Fin 3 ⊕ (W ⊕ Unit) where
  toFun
    | .inl none => .inr (.inr ())
    | .inl (some w) => .inr (.inl w)
    | .inr j => .inl (q.symm j)
  inj' := by rintro ((_|u)|i) ((_|v)|j) h <;> simp_all

private theorem normalize {X W : Type} {D : X → X → Prop} {F : W → W → Prop} {x : W}
    (i : X ↪ Option W ⊕ Fin 3) (l : Fin 3 ↪ X) (hl : ∀ j, i (l j)=.inr j)
    (arc : ∀ u v,D u v → LeafTransfer.Add (PendantPivot.Trunk F {x}) none false 3 (i u) (i v))
    (q : Equiv.Perm (Fin 3)) (s : Bool) : ∀ u v, Rewire D (l (q 0)) (l (q 1)) (l (q 2)) s u v →
      BranchJoin.Arc (Tips s) F (·=0) (·=x) (sides q (i u)) (sides q (i v)) := by
  have only : ∀ j : Fin 3, j≠1 → j≠2 → j=0 := by decide
  have centre {u : X} (h1 : u≠l (q 1)) (h2 : u≠l (q 2)) {k : Fin 3} (iu : i u=.inr k) :
      q.symm k=0 := by
    apply only
    all_goals
      intro eq
      first | apply h1; apply i.injective; rw [iu,hl,←eq,q.apply_symm_apply]
            | apply h2; apply i.injective; rw [iu,hl,←eq,q.apply_symm_apply]
  intro u v h
  rcases h with ⟨uv,u1,_,u2,_⟩|new
  · have edge := arc u v uv
    generalize hu : i u=iu at edge ⊢
    generalize hv : i v=iv at edge ⊢
    rcases iu with (_|u')|j <;> rcases iv with (_|v')|k
    all_goals first | exact edge.elim | exact Bool.noConfusion edge.2 | exact Option.noConfusion edge.1 | exact edge | exact Finset.mem_singleton.mp edge | exact centre u1 u2 hu
  · cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at new <;>
      rcases new with ⟨rfl,rfl|rfl⟩ <;> simp [hl,sides,BranchJoin.Arc,Tips]

private def lifted {X A W : Type} (i : X ↪ A ⊕ (W ⊕ Unit)) (r t : ℕ) :
    (X ⊕ Fin t) ⊕ Fin r ↪ (A ⊕ Fin r) ⊕ ((W ⊕ Fin t) ⊕ Unit) :=
  let old : ((A ⊕ (W ⊕ Unit)) ⊕ Fin t) ⊕ Fin r ↪ (A ⊕ Fin r) ⊕ ((W ⊕ Fin t) ⊕ Unit) :=
    ⟨fun v => match v with
      | .inl (.inl (.inl a)) => .inl (.inl a)
      | .inl (.inl (.inr (.inl w))) => .inr (.inl (.inl w))
      | .inl (.inl (.inr (.inr u))) => .inr (.inr u)
      | .inl (.inr j) => .inr (.inl (.inr j))
      | .inr j => .inl (.inr j),by
        rintro (((a|w|u)|t)|r) (((b|z|v)|j)|k) h <;> simp_all⟩
  (Function.Embedding.sumMap (Function.Embedding.sumMap i (.refl _)) (.refl _)).trans old

private theorem grow {X A W : Type} {D : X → X → Prop} {L : A → A → Prop} {F : W → W → Prop}
    {p : X} {z : A} {x : W} (i : X ↪ A ⊕ (W ⊕ Unit)) (hp : i p=.inr (.inr ()))
    (arc : ∀ u v, D u v → BranchJoin.Arc L F (·=z) (·=x) (i u) (i v)) (r t M : ℕ)
    (bound : Universal (BranchJoin.Family L z F x r t) M) : Universal (PendantPivot.Growth D p true r t) M := by
  intro V _ R ht size
  apply ForestBudget.transport (D:=PendantPivot.Growth D p true r t) (E:=BranchJoin.Family L z F x r t)
    (lifted i r t) _ (by exact @bound) R ht size
  rintro ((u|u)|u) ((v|v)|v) edge
  all_goals try exact edge.elim
  · have e := arc u v edge
    generalize hu : i u=iu at e
    generalize hv : i v=iv at e
    rcases iu with a|w|k <;> rcases iv with b|z|j <;>
      first | exact e.elim | simpa [lifted,hu,hv,BranchJoin.Family,BranchJoin.Arc,Padded,ForestBudget.Split,roots] using e
  · obtain ⟨rfl,_⟩ := edge
    simp [lifted,hp,BranchJoin.Family,BranchJoin.Arc,roots]
  · exact Bool.noConfusion edge.2
  · exact Bool.noConfusion edge.2
  · exact Bool.noConfusion edge.2
  · have e : Sum.inl v=Sum.inl p := edge.1
    cases Sum.inl.inj e
    simp [lifted,hp,BranchJoin.Family,BranchJoin.Arc,roots]
  · exact Sum.noConfusion edge.1

structure Extension (site : ForkSavings.Site) : Prop where
  bound : ∀ q s r t, site.improved ≤ t →
    Universal (Label (edge site.base) site.pivot site.outgoing site.leaves q s r t) (26+2*r+2*t)

theorem extendSite (id : String) (G : Edges 16) (p : Fin 16) (dir : Bool) (l : Fin 3 ↪ Fin 16)
    (F : Edges 12) (x w : Fin 12) (i : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3)
    (hp : i p=.inl none) (hl : ∀ k,i (l k)=.inr k)
    (arcs : ∀ u v,orient (edge G) dir u v →
      LeafTransfer.Add (PendantPivot.Trunk (edge F) {x}) none false 3 (i u) (i v))
    (nx : x ≠ w) (src : ∀ u, ¬edge F u w) {B C : ℕ}
    (whole : Universal (edge F) B) (cut : Universal (RootSlack.Without (edge F) w) C) :
    Extension (siteFrom id G p dir l F x w i hp hl arcs nx src (by exact @whole) (by exact @cut)) := by
  constructor
  intro q s r t h V _ R ht size
  let site := siteFrom id G p dir l F x w i hp hl arcs nx src (by exact @whole) (by exact @cut)
  cases r with
  | zero => exact site.saveFour q s t h R ht size
  | succ r =>
    change max B (C+2)-12 ≤ t at h
    have normal (sign : Bool) : Universal (BranchJoin.Family (Tips sign) 0 (edge F) x (r+1) t) (26+2*(r+1)+2*t) := by
      intro U _ S law cap
      exact positive (edge F) x w nx src sign (by omega : 0<r+1) (by exact @whole) (by exact @cut)
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin]; omega) S law (by rw [Fintype.card_fin]; omega)
    have pos : (i.trans (sides q)) p=.inr (.inr ()) := by simp [hp,sides]
    have norm := normalize i l hl arcs q
    cases dir
    · apply PendantPivot.reversed _ p _ _ _ _ R ht size
      intro U _ S law cap
      apply grow (i.trans (sides q)) pos _ _ _ _ (by exact @normal (!s)) S law cap
      intro u v e
      apply norm (!s) u v
      change Rewire (edge G) _ _ _ s v u at e
      cases s <;> simp_all [Rewire,orient] <;> tauto
    · exact grow (i.trans (sides q)) pos (norm s) _ _ _ (by exact @normal s) R ht size

end SumnerLocal.ThreeArmBounds.Pivot.BilateralFork
