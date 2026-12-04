import Sumner_AlternatingSpine
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.AlternatingSpine
open SinkExtension

/-- The labels used for residual 03 in the order-twelve census. -/
def labels12 : Fin 12 → Nodes 3 3 :=
  ([.inl .tip, .inl .joint, .inl (.leaf 0), .inl (.leaf 1), .inl (.leaf 2),
    .inr .joint, .inl .mark, .inr .tip, .inr .mark,
    .inr (.leaf 0), .inr (.leaf 1), .inr (.leaf 2)] : List (Nodes 3 3)).get

theorem census03_labels : Function.Bijective labels12 := by
  constructor
  · exact (by decide : ∀ u v, labels12 u = labels12 v → u = v)
  · exact (by decide : ∀ v : Nodes 3 3, ∃ u : Fin 12, labels12 u = v)

theorem census03_edges : ∀ u v, Pivot.edge Pivot.DeferredCases.g0 u v ↔
    Arc (labels12 u) (labels12 v) := by decide

theorem census03_from_family : Universal (Pivot.edge Pivot.DeferredCases.g0) 22 := by
  intro V _ R ht room
  obtain ⟨f,h⟩ := at_sumner 3 3 R ht (by omega)
  let e : Fin 12 ↪ Nodes 3 3 := ⟨labels12,census03_labels.1⟩
  exact ⟨e.trans f,fun u v uv => h _ _ ((census03_edges u v).mp uv)⟩

end SumnerLocal.ThreeArmBounds.AlternatingSpine
