import Sumner_PortPilotPieces

namespace SumnerLocal.ThreeArmBounds.Pivot.PortPilot
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

abbrev seed := g0

theorem marked (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 0=x ∧ f 8=y ∧ ∀ u v,edge seed u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a0 0 8 rfl rfl (by decide) R ht x y xy dx dy

theorem pilot : Universal (edge seed) 30 :=
  PortOrder.balanced ([g0p1, g0p2, g0p3, g0p6] : List (Rule (edge g0))).get a0 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortPilot
