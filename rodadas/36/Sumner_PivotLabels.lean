import Sumner_PivotCases
import Sumner_SubdividedLabels
import Sumner_FourCaterpillars

namespace SumnerLocal.ThreeArmBounds.Pivot.Ledger
open SinkExtension

theorem seven_in_nine : Universal SubdividedStar.Seven 9 := by
  have ident : ∀ u v, SubdividedStar.Seven u v ↔ edge g2 u v := by decide
  intro V _ R ht room
  exact ForestBudget.transport (Function.Embedding.refl _) (fun u v => (ident u v).mp)
    (by exact @case02) R ht room

private def oldRow (k : Fin 4) : Edges 10 := [g81,g87,g97,g101].get k

/-- The four labelled trees certified at eighteen in round 33 now fit at sixteen. -/
theorem four_in_sixteen (k : Fin 4) : Universal (FourCaterpillars.Ten k) 16 := by
  have allRows : ∀ j : Fin 4, Universal (edge (oldRow j)) 16 := by
    intro j
    rcases j with ⟨j,h⟩
    match j with
    | 0 => exact @case31
    | 1 => exact @case32
    | 2 => exact @case36
    | 3 => exact @case37
    | j+4 => omega
  have ident : ∀ (j : Fin 4) u v, FourCaterpillars.Ten j u v ↔ edge (oldRow j) u v := by decide
  intro V _ R ht room
  exact ForestBudget.transport (Function.Embedding.refl _) (fun u v => (ident k u v).mp)
    (by exact @allRows k) R ht room

end SumnerLocal.ThreeArmBounds.Pivot.Ledger
