import Sumner_PortCases17

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def catalog : List PortOrder.Entry :=
  [entry013945478, entry013956359, entry016043136, entry016043139, entry025938378, entry028385210, entry028385211, entry028385212, entry028385219, entry028385220, entry028385221, entry028385228, entry028385229, entry028385236, entry028387620, entry028387621, entry028387622, entry028388366, entry028388367, entry028388368, entry117865175, entry124415525, entry124415537, entry124415561, entry125393888, entry125393889, entry125393898, entry125394024, entry125394025, entry125394034, entry125394296, entry125394297, entry125394306, entry125432633, entry125432669, entry206679362, entry206683162, entry214468140, entry215010824, entry215011848, entry215330812, entry215330815, entry223998902, entry224619413, entry224619416, entry224681309, entry224681313, entry303733016, entry303733019, entry313765118, entry313775104, entry314065084, entry314128340, entry314131412, entry314892748, entry318015378, entry320019001, entry320019028, entry320019029, entry320113264, entry320113268, entry320113304, entry320113308, entry324186650, entry326495930, entry326495956, entry326495960, entry327143148, entry329254634, entry329254946, entry329254970, entry329255004]

theorem all_universal (i : Fin 72) : Universal (edge (catalog.get i).tree) 30 := by
  intro V inst R ht h
  exact (catalog.get i).universal R ht h

theorem all_marked (i : Fin 72) (body : ∀ p,Universal (edge ((catalog.get i).pieces p)) ((catalog.get i).budget p))
    (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30) (xy : R x y)
    (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f (catalog.get i).left=x ∧ f (catalog.get i).right=y ∧
      ∀ u v,edge (catalog.get i).tree u v → R (f u) (f v) :=
  (catalog.get i).marked body R ht x y xy dx dy

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
