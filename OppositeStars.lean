import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset

namespace SumnerLocal
open Finset
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The two centres stay in their respective blocks. L and R are the leaves exchanged
between the blocks. All remaining noncentres are leaves of their original centre. -/
def Packs (A : α → α → Prop) (B : β → β → Prop) (C : α → β → Prop) : Prop :=
  ∃ (a : α) (b : β) (L : Finset α) (R : Finset β),
    a ∉ L ∧ b ∉ R ∧ L.card = R.card ∧
    (∀ i, i ≠ a → i ∉ L → A a i) ∧ (∀ i ∈ L, C i b) ∧
    (∀ j ∈ R, C a j) ∧ (∀ j, j ≠ b → j ∉ R → B j b)


omit [DecidableEq β] in
/-- At most one fewer missing entry than rows guarantees a complete row. -/
theorem full_row (C : α → β → Prop) [DecidableRel C]
    (h : (univ.filter (fun p : α × β => ¬ C p.1 p.2)).card < Fintype.card α) :
    ∃ a, ∀ b, C a b := by
  classical
  by_contra! hn
  let bad := univ.filter (fun p : α × β => ¬ C p.1 p.2)
  have covers : (univ : Finset α) ⊆ bad.image Prod.fst := by
    intro a _
    obtain ⟨b, hb⟩ := hn a
    exact mem_image.mpr ⟨(a,b), by simpa [bad] using hb, rfl⟩
  exact (Nat.not_lt_of_ge ((card_le_card covers).trans card_image_le)) h

/-- The density threshold for opposite stars of the same order. -/
theorem dense_pair (A : α → α → Prop) (B : β → β → Prop)
    (C : α → β → Prop) [DecidableRel C] (r : ℕ) (_hr : 3 ≤ r)
    (ha : Fintype.card α = r) (hb : Fintype.card β = r)
    (h : r*r-r+1 ≤ (univ.filter (fun p : α × β => C p.1 p.2)).card) :
    Packs A B C := by
  classical
  have total := card_filter_add_card_filter_not (s := (univ : Finset (α × β)))
    (fun p => C p.1 p.2)
  rw [card_univ, Fintype.card_prod, ha, hb] at total
  have bad : (univ.filter (fun p : α × β => ¬ C p.1 p.2)).card < r := by omega
  obtain ⟨a, hrow⟩ := full_row C (by simpa [ha] using bad)
  let failures := univ.filter (fun p : α × β => ¬ C p.1 p.2)
  have someCol : ∃ b, ∀ i, C i b := by
    by_contra! hn
    have covers : (univ : Finset β) ⊆ failures.image Prod.snd := by
      intro b _
      obtain ⟨i, hi⟩ := hn b
      exact mem_image.mpr ⟨(i,b), by simpa [failures] using hi, rfl⟩
    have hh := (card_le_card covers).trans card_image_le
    have : r ≤ failures.card := by simpa [hb] using hh
    exact (Nat.not_lt_of_ge this) bad
  obtain ⟨b, hcol⟩ := someCol
  refine ⟨a,b,univ.erase a,univ.erase b,by simp,by simp,by simp [ha,hb], ?_, ?_, ?_, ?_⟩
  · intro i hi hn
    simp [hi] at hn
  · exact fun i _ => hcol i
  · exact fun j _ => hrow j
  · intro j hj hn
    simp [hj] at hn

end SumnerLocal

#print axioms SumnerLocal.dense_pair
