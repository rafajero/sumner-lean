import Sumner_BilateralLabels
import Sumner_ForkSavingsCatalogue

namespace SumnerLocal.ThreeArmBounds.Pivot.BilateralFork
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open MixedBrooms SinkExtension ForkSavings

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem catalogue_extended (site : Site) (h : site ∈ catalogue) : Extension site := by
  unfold catalogue at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' first | apply extendSite | (rcases h with rfl|h)

/-- The original threshold of each site works for every number of extra incoming leaves. -/
theorem all_121 (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (r t : ℕ)
    (fit : (catalogue.get i).improved ≤ t) :
    Universal (Label (edge (catalogue.get i).base) (catalogue.get i).pivot
      (catalogue.get i).outgoing (catalogue.get i).leaves q s r t) (26+2*r+2*t) :=
  (catalogue_extended _ (List.get_mem catalogue i.val i.isLt)).bound q s r t fit

theorem uniform (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (r t : ℕ) (fit : 10≤t) :
    Universal (Label (edge (catalogue.get i).base) (catalogue.get i).pivot
      (catalogue.get i).outgoing (catalogue.get i).leaves q s r t) (26+2*r+2*t) :=
  all_121 i q s r t ((maximum_threshold i).trans fit)

end SumnerLocal.ThreeArmBounds.Pivot.BilateralFork
