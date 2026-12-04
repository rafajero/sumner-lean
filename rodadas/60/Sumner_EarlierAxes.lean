import Sumner_PortBatch
import Sumner_TwoPivotFamily
import Sumner_PilotIncoming

namespace SumnerLocal.ThreeArmBounds.Pivot.AllSeventy
open MixedBrooms SinkExtension

theorem earlier_eight (t : ℕ) :
    Universal (LeafTransfer.Add (edge (PortBatch.catalog.get (8 : Fin 72)).tree) 0 false t) (30+2*t) := by
  intro V _ R law room
  have same : (PortBatch.catalog.get (8 : Fin 72)).tree=PortPilot.seed := by decide
  rw [same]
  exact PilotIncoming.all_counts t R law (by omega)

theorem earlier_fortytwo (t : ℕ) :
    Universal (LeafTransfer.Add (edge (PortBatch.catalog.get (42 : Fin 72)).tree) 0 false t) (30+2*t) := by
  intro V _ R law room
  have same : (PortBatch.catalog.get (42 : Fin 72)).tree=AdaptiveReserve.MatCase.seed := by decide
  rw [same]
  obtain ⟨f,h⟩ := AdaptiveReserve.OppositePivots.all_counts t 0 R law (by omega)
  refine ⟨(Function.Embedding.inl : (Fin 16 ⊕ Fin t) ↪ (Fin 16 ⊕ Fin t) ⊕ Fin 0).trans f,?_⟩
  intro u v e
  exact h (.inl u) (.inl v) e

end SumnerLocal.ThreeArmBounds.Pivot.AllSeventy
