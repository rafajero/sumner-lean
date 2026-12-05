import Sumner_DirectionExamples

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns
open Finset
open scoped Classical
variable {L V : Type} [Fintype L]

/-- Equality in the partial Hall bound; unsigned form valid on every subset. -/
def Tight (t : L → Finset V) (J : Finset L) : Prop :=
  (J.biUnion t).card + Fintype.card L = J.card + rank t

theorem hall_bound (t : L → Finset V) (J : Finset L) :
    J.card + rank t ≤ (J.biUnion t).card + Fintype.card L := by
  by_contra! bad
  exact (Nat.lt_irrefl _) ((DirectedHall.deficiency_iff t (rank t)).mpr ⟨J,bad⟩)

private theorem exists_tight (t : L → Finset V) : ∃ J, Tight t J := by
  obtain ⟨J,h⟩ := (DirectedHall.deficiency_iff t (rank t+1)).mp (Nat.lt_succ_self _)
  have := hall_bound t J
  exact ⟨J,by unfold Tight; omega⟩

theorem union_tight (t : L → Finset V) {J K : Finset L} (hJ : Tight t J) (hK : Tight t K) :
    Tight t (J ∪ K) := by
  classical
  have join : (J ∪ K).biUnion t = J.biUnion t ∪ K.biUnion t := by
    ext v
    simp only [mem_biUnion,mem_union]
    aesop
  have meet : (J ∩ K).biUnion t ⊆ J.biUnion t ∩ K.biUnion t := by
    intro v h
    obtain ⟨i,hi,edge⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,edge⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,edge⟩⟩
  have := card_le_card meet
  have := card_union_add_card_inter J K
  have := card_union_add_card_inter (J.biUnion t) (K.biUnion t)
  have := hall_bound t (J ∩ K)
  have low := hall_bound t (J ∪ K)
  unfold Tight at *
  rw [join] at low ⊢
  omega

private theorem largest_exists (t : L → Finset V) :
    ∃ J, Tight t J ∧ ∀ K, Tight t K → K ⊆ J := by
  classical
  let S := univ.filter (Tight t)
  have mem (K : Finset L) : K ∈ S ↔ Tight t K := by simp [S]
  obtain ⟨K,hK⟩ := exists_tight t
  obtain ⟨J,hJ,best⟩ := exists_max_image S Finset.card ⟨K,(mem K).mpr hK⟩
  refine ⟨J,(mem J).mp hJ,fun A ha => ?_⟩
  have size := best _ ((mem _).mpr (union_tight t ((mem J).mp hJ) ha))
  have eq : J = J ∪ A := eq_of_subset_of_card_le (subset_union_left _ _) size
  exact eq.symm ▸ subset_union_right J A

noncomputable def largest (t : L → Finset V) := Classical.choose (largest_exists t)
noncomputable def forced (t : L → Finset V) := (largest t).biUnion t

theorem largest_spec (t : L → Finset V) :
    Tight t (largest t) ∧ ∀ J, Tight t J → J ⊆ largest t := Classical.choose_spec (largest_exists t)

theorem forced_card (t : L → Finset V) : (forced t).card ≤ rank t := by
  have h := (largest_spec t).1
  have s := card_le_card (subset_univ (largest t))
  rw [card_univ] at s
  change (forced t).card + Fintype.card L = _ at h
  omega

private theorem erase_neighbors (t : L → Finset V) (y : V) (J : Finset L) :
    J.biUnion (drop t y) = (J.biUnion t).erase y := by
  classical
  ext v
  simp only [mem_biUnion,mem_drop,mem_erase]
  aesop

/-- The single canonical set works simultaneously for all choices of the removed site. -/
theorem loss_iff (t : L → Finset V) (y : V) :
    rank (drop t y) < rank t ↔ y ∈ forced t := by
  classical
  rw [DirectedHall.deficiency_iff]
  constructor
  · rintro ⟨J,small⟩
    rw [erase_neighbors] at small
    have low := hall_bound t J
    by_cases hy : y∈J.biUnion t
    · have positive := card_pos.mpr (show (J.biUnion t).Nonempty from ⟨y,hy⟩)
      rw [card_erase_of_mem hy] at small
      have tight : Tight t J := by unfold Tight; omega
      obtain ⟨i,hi,edge⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨i,(largest_spec t).2 J tight hi,edge⟩
    · rw [erase_eq_of_not_mem hy] at small
      omega
  · intro hy
    have tight := (largest_spec t).1
    change y∈(largest t).biUnion t at hy
    have positive := card_pos.mpr (show ((largest t).biUnion t).Nonempty from ⟨y,hy⟩)
    refine ⟨largest t,?_⟩
    rw [erase_neighbors,card_erase_of_mem hy]
    unfold Tight at tight
    omega

theorem threshold (t : L → Finset V) (y : V) (k : ℕ) :
    k ≤ rank (drop t y) ↔ k ≤ rank t ∧ (k < rank t ∨ y ∉ forced t) := by
  rw [← loss_iff]
  obtain ⟨lower,upper⟩ := delete_bounds t y
  omega

/-- At a one-unit provisional gain, inability to complete at any exit is exactly
one inclusion for the original labels, with no choice of a maximum matching. -/
theorem all_blocked (t : L → Finset V) (Y : Finset V) (m : ℕ) (nonempty : Y.Nonempty) :
    (∀ y∈Y, rank (drop t y) ≤ m) ↔
      rank t≤m+1 ∧ (rank t=m+1 → Y⊆forced t) := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := nonempty
    have cap := h y hy
    have := (delete_bounds t y).1
    exact ⟨by omega,fun e v hv => (loss_iff t v).mp (by have := h v hv; omega)⟩
  · rintro ⟨b,incl⟩ y hy
    by_cases e : rank t=m+1
    · have := (loss_iff t y).mpr (incl e hy)
      omega
    · have := (delete_bounds t y).2
      omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns
