import Sumner_PathSavingsLabels
import Sumner_ForkSavingsCatalogue

namespace SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
open MixedBrooms SinkExtension ForkSavings
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem catalogue_savings (site : ForkSavings.Site) (member : site ∈ catalogue) : Savings site := by
  unfold catalogue at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  repeat' first | apply savingsAt | (rcases member with rfl|member)

/-- The same individual threshold as for the fork gives the bound 2n−6
for all eight rooted path orientations and all numbers of leaves on its side. -/
theorem at_threshold (i : Fin 121) (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word) (r t : ℕ)
    (fit : (catalogue.get i).improved≤t) :
    Universal (GrowthPath (edge (catalogue.get i).base) (catalogue.get i).pivot (catalogue.get i).outgoing
      (catalogue.get i).leaves q root word r t) (28+2*r+2*t) :=
  (catalogue_savings _ (List.get_mem catalogue i.val i.isLt)).bound q root word r t fit

theorem uniform_threshold (i : Fin 121) (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word)
    (r t : ℕ) (fit : 10≤t) :
    Universal (GrowthPath (edge (catalogue.get i).base) (catalogue.get i).pivot (catalogue.get i).outgoing
      (catalogue.get i).leaves q root word r t) (28+2*r+2*t) :=
  at_threshold i q root word r t ((maximum_threshold i).trans fit)

end SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
