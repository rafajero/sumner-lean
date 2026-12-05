import Sumner_UsefulSites

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Blocks
open Finset Sites
open scoped Classical
variable {L V : Type} [Fintype L]

/-- A minimum leaf/site cover attaining the partial matching rank.
The construction reuses the alternating search for a maximum matching. -/
theorem tight_cover (t : L → Finset V) :
    ∃ (X : Finset L) (Y : Finset V), (∀ l, l ∉ X → t l ⊆ Y) ∧ Y.card + X.card = rank t := by
  classical
  obtain ⟨a,b,ok⟩ := realizes t
  let J := univ.filter (fun j : Fin (rank t) => Alternates t a b (a j))
  let K := (univ : Finset (Fin (rank t))) \ J
  refine ⟨K.map a,J.map b,?_,?_⟩
  · intro l outside v edge
    have hit : Alternates t a b l := by
      by_contra h
      have used : ∃ j, a j = l := by by_contra! absent; exact h (.root absent)
      obtain ⟨j,rfl⟩ := used
      exact outside (mem_map.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hj => h (mem_filter.mp hj).2⟩,rfl⟩)
    obtain ⟨j,rfl⟩ := neighbor_matched t a b ok rfl hit edge
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,.step hit j edge⟩,rfl⟩
  · have split : K.card + J.card = rank t := by
      simpa [K] using card_sdiff_add_card_eq_card (show J ⊆ univ from subset_univ _)
    simp only [card_map]
    omega

/-- Keep the other rows with their original labels. -/
noncomputable def omit (t : L → Finset V) (C : Finset L) (l : L) : Finset V :=
  if l ∈ C then ∅ else t l

/-- Delete a whole set of sites from every row. -/
noncomputable def avoid (t : L → Finset V) (A : Finset V) (l : L) : Finset V := t l \ A

/-- The two possible cover costs of a block of identical rows. -/
theorem one_block (t : L → Finset V) (C : Finset L) (A : Finset V)
    (same : ∀ l ∈ C, t l = A) :
    rank t = min (C.card + rank (omit t C)) (A.card + rank (avoid (omit t C) A)) := by
  classical
  apply le_antisymm
  · apply le_min
    · obtain ⟨X,Y,cov,cost⟩ := tight_cover (omit t C)
      have ub := cover_bound t (X ∪ C) Y (by
        intro l hl
        have hc : l ∉ C := fun h => hl (mem_union_right _ h)
        simpa [omit,hc] using cov l (fun h => hl (mem_union_left _ h)))
      have := card_union_le X C
      omega
    · obtain ⟨X,Y,cov,cost⟩ := tight_cover (avoid (omit t C) A)
      have ub := cover_bound t X (Y ∪ A) (by
        intro l hl v hv
        by_cases ha : v ∈ A
        · exact mem_union_right _ ha
        · have hc : l ∉ C := fun h => ha (same l h ▸ hv)
          apply mem_union_left
          apply cov l hl
          exact mem_sdiff.mpr ⟨by simpa [omit,hc] using hv,ha⟩)
      have := card_union_le Y A
      omega
  · obtain ⟨X,Y,cov,cost⟩ := tight_cover t
    by_cases all : C ⊆ X
    · apply le_trans (min_le_left _ _)
      have ub := cover_bound (omit t C) (X \ C) Y (by
        intro l hl
        by_cases hc : l ∈ C
        · simp [omit,hc]
        · simpa [omit,hc] using cov l (fun hx => hl (mem_sdiff.mpr ⟨hx,hc⟩)))
      have := card_sdiff_add_card_eq_card all
      omega
    · obtain ⟨l,hl,hx⟩ := not_subset.mp all
      have sub : A ⊆ Y := same l hl ▸ cov l hx
      apply le_trans (min_le_right _ _)
      have ub := cover_bound (avoid (omit t C) A) X (Y \ A) (by
        intro i hi v hv
        obtain ⟨old,absent⟩ := mem_sdiff.mp hv
        by_cases hc : i ∈ C
        · simp [omit,hc] at old
        · exact mem_sdiff.mpr ⟨cov i hi (by simpa [omit,hc] using old),absent⟩)
      have := card_sdiff_add_card_eq_card sub
      omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Blocks
