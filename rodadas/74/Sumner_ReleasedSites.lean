import Sumner_RouteSearch

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
open Finset SinkExtension
open scoped Classical

/-- If all new choices are contained in W, only leaves assigned to W can
prevent an optimal new matching from being reused on the old board. -/
theorem additional_sites_bound {L V : Type} [Fintype L] (old new : L → Finset V) (W : Finset V)
    (kept : ∀ l v, v ∈ new l → v ∉ W → v ∈ old l) : rank new ≤ rank old + W.card := by
  classical
  obtain ⟨idx,sites,good⟩ := realizes new
  let K := univ.filter (fun j : Fin (rank new) => sites j ∉ W)
  let rest := (univ : Finset (Fin (rank new))) \ K
  let sub := labels K rfl
  have before : Matches old K.card := ⟨sub.trans idx,sub.trans sites,fun j =>
    kept _ _ (good (sub j)) (mem_filter.mp (labels_mem K rfl j)).2⟩
  have outside : rest.map sites ⊆ W := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    by_contra missed
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,missed⟩)
  have bound := card_le_card outside
  rw [card_map] at bound
  have sum : rest.card+K.card=rank new := by
    simpa [rest] using card_sdiff_add_card_eq_card (show K ⊆ univ from subset_univ _)
  have oldBound := (matches_iff _ _).mp before
  omega

/-- For arbitrary rearrangements with fixed leaf parents, rank gain is
bounded by the number of distinct previously occupied sites released. -/
theorem fixed_parents_bound {H L V : Type} [Fintype H] [Fintype L] [Fintype V]
    (R : V → V → Prop) (p : L → H) (s : L → Bool) (f g : H ↪ V)
    (parents : ∀ l, g (p l)=f (p l)) :
    rank (board R p s g) ≤ rank (board R p s f)+(free g \ free f).card := by
  classical
  apply additional_sites_bound
  intro l v hv outside
  obtain ⟨available,arc⟩ := (mem_candidates _ _ _ _ _).mp hv
  have before : v ∈ free f := by by_contra h; exact outside (mem_sdiff.mpr ⟨available,h⟩)
  exact (mem_candidates _ _ _ _ _).mpr ⟨before,parents l ▸ arc⟩

/-- Any single parent-preserving displacement chain has a one-leaf gain
budget, independently of the length of the chain. -/
theorem chain_rank_bound {H L V : Type} [Fintype H] [DecidableEq H] [Fintype L] [Fintype V]
    (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f g : H ↪ V) (q : H) (path : List H) (z : V) (site : z ∈ free f)
    (first : ∀ l, p l ≠ q) (safe : ∀ w ∈ path, ∀ l, p l ≠ w)
    (images : ∀ i, g i=place f q path z i) (edges : ∀ i j, D i j → R (g i) (g j)) :
    rank (board R p s g) ≤ rank (board R p s f)+1 := by
  obtain ⟨g',assigned,_,boardEq⟩ := place_core D R p s f q path z site first safe
    (fun i j ij => by rw [← images,← images]; exact edges i j ij)
  have same : g'=g := Function.Embedding.ext (fun i => (assigned i).trans (images i).symm)
  rw [same] at boardEq
  rw [boardEq]
  apply (delete_bounds _ _).2.trans
  apply one_site_bound
  intro l h
  exact ((mem_free _ _).mp ((mem_candidates _ _ _ _ _).mp h).1 q) rfl

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
