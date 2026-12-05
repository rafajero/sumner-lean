import Sumner_SevenSiteColumns

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SingleRow
open Finset CriticalColumns
open scoped Classical
variable {L V : Type} [Fintype L]

/-- Keep all other labelled rows and replace the exceptional leaf's list. -/
noncomputable def write (t : L → Finset V) (a : L) (A : Finset V) (i : L) :=
  if i=a then A else t i

theorem neighbors_mono {t u : L → Finset V} (h : ∀ i, t i⊆u i) (J : Finset L) :
    J.biUnion t ⊆ J.biUnion u := by
  intro v hv
  obtain ⟨i,hi,ok⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨i,hi,h i ok⟩

theorem rank_mono {t u : L → Finset V} (h : ∀ i, t i⊆u i) : rank t≤rank u := by
  obtain ⟨a,b,ok⟩ := realizes t
  exact (matches_iff u _).mp ⟨a,b,fun i => h _ (ok i)⟩

theorem blank_mem {t : L → Finset V} {a : L} (empty : t a=∅) {J : Finset L}
    (tight : Tight t J) : a∈J := by
  classical
  by_contra miss
  have h := hall_bound t (insert a J)
  rw [card_insert_of_not_mem miss,biUnion_insert,empty,empty_union] at h
  unfold Tight at tight
  omega

theorem incl_write {t : L → Finset V} {a : L} (empty : t a=∅) (A : Finset V) :
    ∀ l, t l⊆write t a A l := by
  intro l
  by_cases e : l=a <;> simp [write,e,empty]

/-- On a board with one blank row, filling it fails to raise rank exactly when
every new candidate is a critical column of the old board. -/
theorem blocked_iff {t : L → Finset V} {a : L} (empty : t a=∅) (A : Finset V) :
    rank (write t a A)≤rank t ↔ A⊆forced t := by
  classical
  let u := write t a A
  change rank u≤rank t ↔ _
  have sub (J : Finset L) : J.biUnion t⊆J.biUnion u := neighbors_mono (incl_write empty A) J
  constructor
  · intro low
    obtain ⟨J,bad⟩ := (DirectedHall.deficiency_iff u (rank t+1)).mp (by omega)
    have bound := hall_bound t J
    have sz : (J.biUnion t).card≤(J.biUnion u).card := card_le_card (sub J)
    have tight : Tight t J := by unfold Tight; omega
    have eq : J.biUnion t=J.biUnion u := eq_of_subset_of_card_le (sub J) (by omega)
    have has := blank_mem empty tight
    intro y hy
    have h : y∈J.biUnion u := mem_biUnion.mpr ⟨a,has,by simpa [u,write] using hy⟩
    obtain ⟨i,hi,edge⟩ := mem_biUnion.mp (eq.symm ▸ h)
    exact mem_biUnion.mpr ⟨i,(largest_spec t).2 J tight hi,edge⟩
  · intro inside
    let J := largest t
    have eq : J.biUnion u=forced t := by
      apply Subset.antisymm _ (sub J)
      intro v hv
      obtain ⟨i,hi,edge⟩ := mem_biUnion.mp hv
      by_cases e : i=a
      · exact inside (by simpa [u,write,e] using edge)
      · exact mem_biUnion.mpr ⟨i,hi,by simpa [u,write,e] using edge⟩
    have tight := (largest_spec t).1
    change (forced t).card+Fintype.card L=J.card+rank t at tight
    have small := (DirectedHall.deficiency_iff u (rank t+1)).mpr
      ⟨J,by rw [eq]; omega⟩
    omega

theorem threshold {t : L → Finset V} {a : L} (empty : t a=∅) (A : Finset V) (k : ℕ) :
    k≤rank (write t a A) ↔ k≤rank t ∨ (k=rank t+1 ∧ ∃ y∈A, y∉forced t) := by
  classical
  let u := write t a A
  have omit : Blocks.omit u {a}=t := by
    funext i
    by_cases e : i=a <;> simp [Blocks.omit,u,write,e,empty]
  have block := Blocks.one_block u {a} A (by intro i hi; simp [u,write,mem_singleton.mp hi] )
  rw [card_singleton,omit] at block
  have high : rank u≤rank t+1 := by omega
  have low : rank t≤rank u := rank_mono (incl_write empty A)
  have esc : rank t<rank u ↔ ∃ y∈A, y∉forced t := by
    rw [← not_le,blocked_iff empty,Finset.not_subset]
  change k≤rank u ↔ _
  rw [← esc]
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SingleRow
