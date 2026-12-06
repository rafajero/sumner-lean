import Sumner_TwoLeafPools
namespace SumnerLocal.Round102
open Finset
variable {V : Type*} [DecidableEq V]
/-- The exact check for inserting one exterior in a parent subset.
It includes both omitted parents and every other exterior. -/
theorem mixed_iff (T : V → V → Prop) [DecidableRel T] (I : Finset V)
    (w : V) (hw : w ∉ I) (j : Nat) :
    (∀ x ∉ insert w I, j ≤ ((insert w I).filter (T x)).card) ↔
    ∀ x ∉ I, x ≠ w →
      (j ≤ (I.filter (T x)).card ∨ ((I.filter (T x)).card + 1 = j ∧ T x w)) := by
  classical
  have row (x : V) : ((insert w I).filter (T x)).card =
      (I.filter (T x)).card + (decide (T x w)).toNat := by
    by_cases h : T x w
    · simp [filter_insert, h, hw]
    · simp [filter_insert, h]
  constructor
  · intro h x hx ne
    have a := h x (by simpa [ne] using hx)
    rw [row] at a
    by_cases s : T x w <;> (simp_all [Bool.toNat]; try omega)
  · intro h x hx
    have mem : x ≠ w ∧ x ∉ I := by simpa only [mem_insert, not_or] using hx
    have a := h x mem.2 mem.1
    rw [row]
    by_cases s : T x w <;> (simp_all [Bool.toNat]; try omega)

/-- A reserve of a finite active core extends to any enlargement whose
additional vertices point to all its selected parents, provided those parents
alone meet the quota. -/
theorem lift_reserve (T : V → V → Prop) [DecidableRel T] (core P Z : Finset V) (j : Nat)
    (enough : j ≤ (Z ∩ P).card)
    (inside : ∀ x ∈ core, x ∉ Z → j ≤ (Z.filter (T x)).card)
    (extra : ∀ x ∉ core, ∀ y ∈ P, T x y) :
    ∀ x ∉ Z, j ≤ (Z.filter (T x)).card := by
  intro x hx
  by_cases h : x ∈ core
  · exact inside x h hx
  · apply enough.trans (card_le_card ?_)
    intro y hy
    exact mem_filter.mpr ⟨(mem_inter.mp hy).1,extra x h y (mem_inter.mp hy).2⟩
set_option linter.hashCommand false
#print axioms mixed_iff
#print axioms lift_reserve
end SumnerLocal.Round102
