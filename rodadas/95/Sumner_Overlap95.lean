import Sumner_TwoLeafPools

namespace SumnerLocal.Round95
open Finset
/-- If every candidate of each feasible chain belongs to one of its tight
rows, overlapping candidate sets force repeated obstruction at a site. -/
theorem repeated_blockers {V : Type*} [DecidableEq V]
    (C D U W : Finset V) (left : C ⊆ U) (right : D ⊆ W) :
    C.card + D.card ≤ (C ∪ D).card + (U ∩ W).card := by
  rw [← card_union_add_card_inter C D]
  exact Nat.add_le_add_left (card_le_card (inter_subset_inter left right)) _
set_option linter.hashCommand false
#print axioms repeated_blockers
end SumnerLocal.Round95
