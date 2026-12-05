import Sumner_PendantSharp

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleCatalog
open MixedBrooms SinkExtension LeafTransfer
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open PendantPivot

/-- Transport a lifted labelled relation, allowing reversal of all its arcs. -/
theorem placed {X : Type} {n M K : ℕ} (D : X → X → Prop) (H : Edges n) (i : X → Fin n)
    (b : Bool) (inj : Function.Injective i)
    (pres : ∀ u v, D u v → LeafCertificates.reflect b (edge H) (i u) (i v))
    (cert : Universal (edge H) K) (room : K≤M) : Universal D M := by
  intro V _ R law size
  cases b
  · obtain ⟨f,fa⟩ := cert R law (room.trans size)
    exact ⟨(⟨i,inj⟩ : X ↪ Fin n).trans f,fun u v h => fa _ _ (pres u v h)⟩
  · obtain ⟨f,fa⟩ := cert (rev R) (tournament_reverse law) (room.trans size)
    exact ⟨(⟨i,inj⟩ : X ↪ Fin n).trans f,fun u v h => fa _ _ (pres u v h)⟩

structure Site where
  id : String
  G : Edges 16
  p : Fin 16
  outgoing : Bool
  cost : ℕ → ℕ → ℕ
  cap : ℕ
  bounded : ∀ r t,cost r t≤cap
  proved : ∀ r t,Universal (Growth (edge G) p outgoing r t) (29+2*r+2*t+cost r t)

end SumnerLocal.ThreeArmBounds.Pivot.SingleCatalog
