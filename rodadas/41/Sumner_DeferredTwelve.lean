import Sumner_DeferredLeaves
import Sumner_PivotPieces

namespace SumnerLocal.ThreeArmBounds.Deferred
open Finset MixedBrooms SinkExtension Attachment.Graft

/-- Three designated leaves and two one-sided pivot rules of cost at most 14
cover all 22-vertex tournaments. The original vertex labels are retained. -/
theorem twelve {D : Fin 12 → Fin 12 → Prop} (t : Rooting D) (L : Finset (Fin 12))
    (b : Bool) (three : L.card=3) (nr : t.root∉L) (parents : ∀ i∈L, t.parent i=t.root)
    (dirs : ∀ i∈L, orient D b t.root i) (closed : ∀ i∉L, t.parent i∉L)
    (sink source : Pivot.Rule D) (si : sink.incoming≤14) (so : sink.outgoing=0)
    (ti : source.incoming=0) (to' : source.outgoing≤14) : Universal D 22 := by
  apply extremes 22 8 sink source si so ti to'
  intro R ht semi
  apply leaves t L b nr parents dirs closed (by decide) R ht (by decide)
  rwa [Fintype.card_fin,three]

end SumnerLocal.ThreeArmBounds.Deferred
