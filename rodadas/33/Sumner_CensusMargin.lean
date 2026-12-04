import Sumner_SharedParents

namespace SumnerLocal.ThreeArmBounds.SignedTree.Order
open MixedBrooms

/-- Each unit of surplus in the shared-parent test saves one host vertex. -/
theorem with_savings {T : SignedTree} (o : Order T) (s : T.Source) (k : ℕ)
    (budget : 2*o.total s+1+k ≤ T.supports.card)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 2*Fintype.card T.X-2-k ≤ Fintype.card V) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  apply o.embed_original s R ht
  let P := o.padding s
  have tips := P.tip_count s
  have extras : Fintype.card P.Extra=o.total s := o.extra_count s
  change Fintype.card (T.X ⊕ P.Extra)+(P.flat s).tips.card ≤ Fintype.card V+1
  rw [Fintype.card_sum]
  omega

end SumnerLocal.ThreeArmBounds.SignedTree.Order
