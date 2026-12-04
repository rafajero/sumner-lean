import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer19x01
import Sumner_PendantPiecesLayer21x01
import Sumner_PendantPiecesLayer28x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem short226798820v0o (j ext : ℕ) (h : 14+j<18) (ok : prunedExtra226798820v0o j≤ext) :
    Universal (PendantPivot.Forward (edge g659) roots226798820v0o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798820v0on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798820v0on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798820v0on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798820v0on3 R ht (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
