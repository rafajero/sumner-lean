import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners60
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,9), (8,10), (8,11), (8,12), (8,13), (14,8), (15,0)]

def rootfixed60r0t0e1 : Rooting (edge g0) :=
  ⟨7,([1, 7, 1, 1, 1, 1, 1, 7, 0, 8, 8, 8, 8, 8, 8, 0]).get,([2, 1, 2, 2, 2, 2, 2, 0, 3, 4, 4, 4, 4, 4, 4, 3]).get,rfl,by decide,by decide,by decide⟩

theorem fixed60r0t0e1 : Universal (edge g0) 30 := by
  intro V _ R ht size
  exact rootfixed60r0t0e1.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem corner60r0t0e1 : Universal (PendantPivot.Growth (edge g0) 0 true 0 0) 30 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed60r0t0e1)

def g1 : Edges 17 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,9), (8,10), (8,11), (8,12), (8,13), (14,8), (15,0), (16,0)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners60
