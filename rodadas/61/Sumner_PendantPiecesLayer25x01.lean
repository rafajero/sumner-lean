import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer14x01
import Sumner_PendantPiecesLayer19x01
import Sumner_PendantPiecesLayer22x01
import Sumner_PendantPiecesLayer24x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg708 : Universal (edge g708) 29 :=
  ScoreSeed.by_scores ([g708p0, g708p1, g708p8, g708p9] : List (Rule (edge g708))).get 29 14 15 (by decide) middle42

theorem short226798826v0o (j ext : ℕ) (h : 14+j<18) (ok : prunedExtra226798826v0o j≤ext) :
    Universal (PendantPivot.Forward (edge g758) roots226798826v0o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798826v0on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798826v0on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798826v0on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798826v0on3 R ht (by omega)

theorem short226798831v0o (j ext : ℕ) (h : 14+j<18) (ok : prunedExtra226798831v0o j≤ext) :
    Universal (PendantPivot.Forward (edge g856) roots226798831v0o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798831v0on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798831v0on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798831v0on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned226798831v0on3 R ht (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
