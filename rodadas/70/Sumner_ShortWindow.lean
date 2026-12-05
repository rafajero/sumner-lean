import Sumner_ForkSavingsCatalogue
import Sumner_SingleCatalog

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortWindow
open MixedBrooms SinkExtension ForkSavings
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

/-- The sign here is on the original labelled tree, before any global reversal. -/
structure Cell where
  index : Fin 121
  leaves : Fin 3
  sign : Bool
  bound : ∀ q : Equiv.Perm (Fin 3),
    Universal (Labelled (edge (catalogue.get index).base) (catalogue.get index).pivot
      (catalogue.get index).outgoing (catalogue.get index).leaves q sign leaves) (28+2*leaves.val)

end SumnerLocal.ThreeArmBounds.Pivot.ShortWindow
