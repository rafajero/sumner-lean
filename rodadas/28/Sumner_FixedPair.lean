import Sumner_MarkedBlocks
import Sumner_JoinedArms

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired
open Graft Bridge.Blocks
variable {V : Type} [Fintype V]

/-- The two eleven-vertex models, distinguished by the direction of the private leaf. -/
noncomputable def shortArm (outLeaf : Bool) : Arm :=
  if outLeaf then .outward else .inward 0 0

theorem short_extra (outLeaf : Bool) : extra (shortArm outLeaf) = 0 := by
  cases outLeaf <;> rfl

theorem short_guarantee (outLeaf : Bool) : Guaranteed (Copy (model (shortArm outLeaf))) 7 16 := by
  simpa only [short_extra,Nat.zero_add,Nat.mul_zero] using arm_marks (shortArm outLeaf)

/-- The same marked set contains both tips in the same embedding. -/
theorem short_both (R : V → V → Prop) (ht : Tournament R) (leafA leafB d : Bool) (M : Finset V)
    (marks : 26 ≤ M.card) (room : 32 ≤ Fintype.card V) :
    Both R (model (shortArm leafA)) (model (shortArm leafB)) d M :=
  both_marked (k:=13) (n:=16) (short_guarantee leafA) (short_guarantee leafB)
    (by decide) (by decide) (by decide) (by decide) R ht d M marks room

noncomputable def shortPair (leafA leafB d rightRoot : Bool) : Shape :=
  rootedAt (model (shortArm leafA)) (model (shortArm leafB)) d rightRoot

theorem short_pair_order (a b d side : Bool) : Fintype.card (shortPair a b d side).Nodes = 22 := by
  change Fintype.card (Bridge.joined (model (shortArm a)) (model (shortArm b)) d).Nodes = 22
  rw [Bridge.order,arm_order,arm_order,short_extra,short_extra]

/-- The endpoint to be the root is specified before seeing the tournament or its marks. -/
theorem short_fixed (a b d side : Bool) : Guaranteed (Copy (shortPair a b d side)) 26 32 := by
  intro U _ R ht M hm hv
  exact fixed_endpoint (short_both R ht a b d M hm hv) side

/-- Precisely the cutoff requested for the next application. -/
theorem fixed_at_53 (a b d side : Bool) : Guaranteed (Copy (shortPair a b d side)) 26 53 := by
  intro U _ R ht M hm hv
  exact short_fixed a b d side U R ht M hm (by omega)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired
