import Sumner_UsefulSites

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
open Finset
variable {L V : Type} [Fintype L] [DecidableEq L] [DecidableEq V] {m : ℕ}
variable (t : L → Finset V) (a : Fin m ↪ L) (b : Fin m ↪ V)

/-- One expansion from leaves to matched sites and back to their owners. -/
def grow (S : Finset L) : Finset L :=
  S ∪ ((univ : Finset (Fin m)).filter (fun j => ∃ l ∈ S, b j ∈ t l)).map a

def layer : ℕ → Finset L
  | 0 => univ.filter (fun l => ∀ j, a j ≠ l)
  | n+1 => grow t a b (layer n)

theorem layer_sub (n : ℕ) : layer t a b n ⊆ layer t a b (n+1) :=
  subset_union_left _ _

theorem layer_stable : layer t a b (Fintype.card L)=layer t a b (Fintype.card L+1) := by
  let S := layer t a b
  have growth (n : ℕ) : S n=S (n+1) ∨ n+1 ≤ (S (n+1)).card := by
    induction n with
    | zero =>
      by_cases h : S 0=S 1
      · exact Or.inl h
      · have lt : (S 0).card < (S 1).card := card_lt_card (ssubset_of_subset_of_ne (layer_sub t a b 0) h)
        exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) lt))
    | succ n ih =>
      rcases ih with fixed | size
      · exact Or.inl (congrArg (grow t a b) fixed)
      · by_cases h : S (n+1)=S (n+1+1)
        · exact Or.inl h
        · have lt : (S (n+1)).card < (S (n+1+1)).card := card_lt_card (ssubset_of_subset_of_ne (layer_sub t a b (n+1)) h)
          exact Or.inr (by omega)
  rcases growth (Fintype.card L) with fixed | tooLarge
  · exact fixed
  · have cap := card_le_univ (S (Fintype.card L+1))
    omega

theorem mem_last_layer (l : L) :
    l ∈ layer t a b (Fintype.card L) ↔ Alternates t a b l := by
  constructor
  · have sound (n : ℕ) : ∀ u ∈ layer t a b n, Alternates t a b u := by
      induction n with
      | zero => exact fun _ h => .root (mem_filter.mp h).2
      | succ n ih =>
        intro u hu
        rcases mem_union.mp hu with seen | added
        · exact ih _ seen
        · obtain ⟨j,hj,rfl⟩ := mem_map.mp added
          obtain ⟨v,hv,edge⟩ := (mem_filter.mp hj).2
          exact .step (ih _ hv) j edge
    exact sound _ l
  · intro hit
    induction hit with
    | root unused =>
      have rootAll (n : ℕ) : _ ∈ layer t a b n := by
        induction n with
        | zero => exact mem_filter.mpr ⟨mem_univ _,unused⟩
        | succ n ih => exact layer_sub t a b n ih
      exact rootAll _
    | step _ j edge ih =>
      rw [layer_stable t a b]
      exact mem_union_right _ (mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,_,ih,edge⟩,rfl⟩)

/-- Compute once per maximum matching and test every fresh site against the last layer. -/
theorem useful_layer (maximum : rank t=m) (ok : ∀ j, b j ∈ t (a j))
    (x : V) (fresh : ∀ j, b j ≠ x) (allows : L → Prop) :
    m < rank (releaseSite t x allows) ↔ ∃ l ∈ layer t a b (Fintype.card L), allows l := by
  rw [useful_iff t a b ok maximum x fresh allows]
  simp only [mem_last_layer]

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites
