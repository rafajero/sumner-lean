import Sumner_AllSeventy
import Sumner_EarlierAxes

namespace SumnerLocal.ThreeArmBounds.Pivot.AllSeventy
open MixedBrooms SinkExtension

/-- For each of the original 72 labelled Mat seeds there is one fixed
attachment site and direction for which all leaf counts satisfy Sumner's bound. -/
theorem all_seed_families (j : Fin 72) :
    ∃ (p : Fin 16) (b : Bool),∀ t,Universal
      (LeafTransfer.Add (edge (PortBatch.catalog.get j).tree) p b t) (30+2*t) := by
  by_cases a : j.val=8
  · have e : j=8 := Fin.ext a
    subst j; exact ⟨0,false,fun t => by exact @earlier_eight t⟩
  by_cases b : j.val=42
  · have e : j=42 := Fin.ext b
    subst j; exact ⟨0,false,fun t => by exact @earlier_fortytwo t⟩
  exact one_site_per_seed j a b

end SumnerLocal.ThreeArmBounds.Pivot.AllSeventy
