import Sumner_PortTables

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
open MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

structure Entry where
  id : String
  tree : Pivot.Edges 16
  left : Fin 16
  right : Fin 16
  size : Adjacent.Port → ℕ
  budget : Adjacent.Port → ℕ
  pieces : ∀ p,Pivot.Edges (size p)
  marked : (∀ p,Universal (Pivot.edge (pieces p)) (budget p)) →
    ∀ (R : Fin 30 → Fin 30 → Prop),Tournament R → ∀ x y,R x y →
    (nb R x).card=15 → (nb R y).card=14 →
    ∃ f : Fin 16 ↪ Fin 30,f left=x ∧ f right=y ∧ ∀ u v,Pivot.edge tree u v → R (f u) (f v)
  universal : Universal (Pivot.edge tree) 30

end SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
