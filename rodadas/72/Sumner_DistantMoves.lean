import Sumner_LockedComponent

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

noncomputable def changes (f : State) : Finset (Fin 10) := univ.filter (fun i => f i ≠ straight i)

theorem rest_fixed {f : State} {i j : Fin 10} (ij : i ≠ j) (movedI : f i ≠ straight i)
    (movedJ : f j ≠ straight j) (budget : (changes f).card ≤ 2) :
    ∀ k, k ≠ i → k ≠ j → f k=straight k := by
  have incl : ({i,j} : Finset (Fin 10)) ⊆ changes f := by
    intro k hk; simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [changes,movedI,movedJ]
  have eq := eq_of_subset_of_card_le incl (budget.trans (by simp [ij]))
  intro k ki kj
  by_contra different
  have inside : k∈changes f := by simp [changes,different]
  rw [← eq] at inside; simp [ki,kj] at inside

def swap79 (i : Fin 10) : Fin 32 := if i=7 then 9 else if i=9 then 7 else straight i

theorem swap79_bound : rank (pools Deep swap79) ≤ 5 := by
  let E : Finset (Fin 7) := {5,6}
  let W : Finset (Fin 32) := {10,11,12}
  have data : ∀ i, i ∉ E → ∀ v, fits Deep swap79 i v → v ∈ W := by decide
  exact (cover_bound _ E W (fun i hi v hv => data i hi v ((in_pool _ _ _ _).mp hv))).trans (by decide)

/-- All improving changes of at most two labels from the identity are
exactly 7 -> 8 and 8 -> one of 26..31. The other eight labels stay fixed. -/
theorem only_distant_pair (f : State) (legal : Legal Deep f) (budget : (changes f).card ≤ 2)
    (gain : 5 < rank (pools Deep f)) :
    f 7=8 ∧ 26 ≤ (f 8).val ∧ ∀ i, i≠7 → i≠8 → f i=straight i := by
  have pred7 : ∀ v : Fin 32, Deep v 7 → v=6 ∨ v=8 := by decide
  have succ8 : ∀ v : Fin 32, Deep 8 v → v=7 ∨ v=9 := by decide
  have arc67 := legal.2 6 7 (by decide)
  have arc87 := legal.2 8 7 (by decide)
  have arc89 := legal.2 8 9 (by decide)
  have diff (i j : Fin 10) (h : i≠j) : f i≠f j := fun eq => h (legal.1 eq)
  have m8 : f 8≠8 := by
    intro fix8
    by_cases fix9 : f 9=9
    · exact (Nat.not_lt_of_ge (anchored_upper f legal fix8 fix9)) gain
    rw [fix8] at arc87 arc89
    have nine := (succ8 _ arc89).resolve_right fix9
    have seven := (succ8 _ arc87).resolve_left (fun e => diff 7 9 (by decide) (e.trans nine.symm))
    have other := rest_fixed (i:=7) (j:=9) (by decide)
      (show f 7≠straight 7 by rw [seven]; decide) (show f 9≠straight 9 from fix9) budget
    have eq : f=swap79 := by
      funext i; by_cases h7 : i=7
      · subst i; exact seven
      by_cases h9 : i=9
      · subst i; exact nine
      · simpa [swap79,h7,h9] using other _ h7 h9
    rw [eq] at gain; exact (Nat.not_lt_of_ge swap79_bound) gain
  have m7 : f 7≠7 := by
    intro fix7
    rw [fix7] at arc67 arc87
    have eight := (pred7 _ arc87).resolve_right m8
    have six := (pred7 _ arc67).resolve_left (fun e => diff 6 8 (by decide) (e.trans eight.symm))
    have other := rest_fixed (i:=6) (j:=8) (by decide)
      (show f 6≠straight 6 by rw [six]; decide) (show f 8≠straight 8 from m8) budget
    have five := other 5 (by decide) (by decide)
    have arc := legal.2 6 5 (by decide)
    rw [six,five] at arc
    exact (by decide : ¬Deep 8 (straight 5)) arc
  have rest := rest_fixed (i:=7) (j:=8) (by decide)
    (show f 7≠straight 7 from m7) (show f 8≠straight 8 from m8) budget
  have six := rest 6 (by decide) (by decide)
  have nine := rest 9 (by decide) (by decide)
  rw [six] at arc67; rw [nine] at arc89
  have possibilities : ∀ x y : Fin 32, x ≠ 7 → y ≠ 8 → x ≠ y →
      (∀ i : Fin 10, i ≠ 7 → i ≠ 8 → x ≠ straight i ∧ y ≠ straight i) →
      Deep (straight 6) x → Deep y x → Deep y (straight 9) → x=8 ∧ 26≤y.val := by decide
  have result := possibilities (f 7) (f 8) m7 m8 (diff _ _ (by decide))
    (by intro i h7 h8; rw [← rest i h7 h8]; exact ⟨diff _ _ h7.symm,diff _ _ h8.symm⟩)
    arc67 arc87 arc89
  exact ⟨result.1,result.2,rest⟩

def far (z : Fin 32) (i : Fin 10) : Fin 32 := if i=7 then 8 else if i=8 then z else straight i

theorem all_six_gain : ∀ z : Fin 32, 26≤z.val → Legal Deep (far z) ∧ rank (pools Deep (far z))=6 := by
  have legal : ∀ z : Fin 32, 26≤z.val → (∀ i j, far z i=far z j → i=j) ∧
      (∀ i j, edge i j → Deep (far z i) (far z j)) := by decide
  let E : Finset (Fin 7) := {5,6}
  let W : Finset (Fin 32) := {7,10,11,12}
  let ids : Fin 6 → Fin 7 := table [0,1,2,3,5,6]
  let loc : Fin 6 → Fin 32 := table [12,11,10,7,14,13]
  have upper : ∀ z : Fin 32, 26≤z.val → ∀ i, i ∉ E → ∀ v, fits Deep (far z) i v → v ∈ W := by decide
  have lower : ∀ z : Fin 32, 26≤z.val → ∀ i, fits Deep (far z) (ids i) (loc i) := by decide
  intro z hz
  refine ⟨legal z hz,le_antisymm ?_ (lower_of_data _ _ ids loc (by decide) (by decide) (lower z hz))⟩
  exact (cover_bound _ E W (fun i hi v hv =>
    upper z hz i hi v ((in_pool _ _ _ _).mp hv))).trans (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example
