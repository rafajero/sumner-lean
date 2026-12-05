import Sumner_SingleCatalog
import Sumner_StarAnchors

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleCatalog
open Finset MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

/-- In an even host, if one-pivot rules exclude all scores strictly below
h-1 (or strictly above h), there is an arc whose two endpoints have the
same remaining extremal score. The rooted forests can use all four ports. -/
theorem equal_score {X I : Type} {D : X → X → Prop} (P : I → Pivot.Rule D)
    (A : PortOrder.Rule D) (h : ℕ) (incoming : Bool) (large : 2≤h)
    (cover : ∀ z : Fin (2*h),
      (if incoming then h-1≤z.val else z.val≤h) ∨
        ∃ k,(P k).outgoing≤z.val ∧ z.val+(P k).incoming<2*h)
    (rooms : ∀ p,A.need p≤PortOrder.limits (2*h) (if incoming then h-1 else h)
      (if incoming then h-1 else h) p) : Universal D (2*h) := by
  classical
  apply of_exact
  intro R ht
  have total (v) := RootDegrees.degree_total R ht v
  simp only [Fintype.card_fin] at total
  by_cases escape : ∃ v k,(P k).outgoing≤(nb R v).card ∧ (nb R v).card+(P k).incoming<2*h
  · obtain ⟨v,k,out,inc⟩ := escape
    exact (P k).realize R ht v (by have := total v; omega) out
  have cap (v : Fin (2*h)) : if incoming then h-1≤(nb R v).card else (nb R v).card≤h := by
    rcases cover ⟨(nb R v).card,by have := total v; omega⟩ with cut|⟨j,out,inc⟩
    · exact cut
    · exact False.elim (escape ⟨v,j,out,inc⟩)
  have finish (x y : Fin (2*h)) (xy : R x y)
      (dx : (nb R x).card=(if incoming then h-1 else h))
      (dy : (nb R y).card=(if incoming then h-1 else h)) : Embeds D R := by
    apply A.realize R ht x y xy
    intro p
    simpa only [PortOrder.pool_card ht xy,dx,dy] using rooms p
  cases incoming
  · obtain ⟨x,y,xy,dx,dy⟩ := StarPacking.two_high R ht h large (Fintype.card_fin _) cap
    exact finish x y xy (le_antisymm (cap x) dx) (le_antisymm (cap y) dy)
  · have upper (v : Fin (2*h)) : (nb (rev R) v).card≤h := by
      have low : h-1≤(nb R v).card := cap v
      have := total v; omega
    obtain ⟨y,x,xy,dy,dx⟩ := StarPacking.two_high (rev R) (tournament_reverse ht) h large (Fintype.card_fin _) upper
    apply finish x y xy
    · change (nb R x).card=h-1; have := total x; have := upper x; omega
    · change (nb R y).card=h-1; have := total y; have := upper y; omega

/-- Interpret a finite labelled tree in a pendant template, with optional
global reversal. Used when a different pivot reduces a finite exception. -/
theorem finite_family {n f a t M : ℕ} (G : Edges n) (F : Edges f) (roots : Finset (Fin f))
    (i : Fin n → ((Option (Fin f) ⊕ Fin t) ⊕ Fin a)) (flip : Bool) (inj : Function.Injective i)
    (arcs : G.all (fun e => decide (LeafCertificates.reflect flip (PendantPivot.Family (edge F) roots a t) (i e.1) (i e.2)))=true)
    (cert : Universal (PendantPivot.Family (edge F) roots a t) M) : Universal (edge G) M := by
  intro V _ R ht room
  have ar (u v) (h : edge G u v) := of_decide_eq_true (List.all_eq_true.mp arcs (u,v) h)
  cases flip
  · obtain ⟨g,ga⟩ := cert R ht room
    exact ⟨(⟨i,inj⟩ : _ ↪ _).trans g,fun u v h => ga _ _ (ar u v h)⟩
  · obtain ⟨g,ga⟩ := cert (rev R) (tournament_reverse ht) room
    exact ⟨(⟨i,inj⟩ : _ ↪ _).trans g,fun u v h => ga _ _ (ar u v h)⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleCatalog
