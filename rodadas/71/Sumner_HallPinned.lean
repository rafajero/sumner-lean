import Sumner_HallOrder17

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Order17
open MixedBrooms
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Reverse all still-outgoing arcs from 2 to the missed vertices 13..31. -/
def Pinned (x y : Fin 32) : Prop :=
  if x = 2 ∧ 13 ≤ y.val then False else if y = 2 ∧ 13 ≤ x.val then True else Host false x y
instance : DecidableRel Pinned := fun x y => by unfold Pinned; infer_instance

theorem pinned_tournament : Tournament Pinned := by
  change ∀ x y, Pinned x y ↔ x ≠ y ∧ ¬Pinned y x
  decide

theorem b_forced_by_neighbor : ∀ y, openSlot y → Pinned 2 y → y = 1 := by decide

/-- Here even allowing both deficient parents to move cannot work as long
as the remaining eight core images remain fixed. -/
theorem no_two_parent_embedding : ¬∃ g : Fin 17 ↪ Fin 32, Frozen g ∧
    ∀ i j, Arc false i j → Pinned (g i) (g j) := by
  rintro ⟨g,fr,edges⟩
  have two : g 2 = 2 := Fin.ext (fr 2 (by decide) (by decide))
  have cy := edges 2 1 (by decide)
  rw [two] at cy
  have one := b_forced_by_neighbor (g 1) (open_image g fr 1 (by decide)) cy
  apply no_one_parent_embedding
  refine ⟨g,fr,Or.inr one,?_⟩
  have noIn : ∀ i j : Fin 17, Arc false i j → j ≠ 2 := by decide
  intro i j ij
  have gj : g j ≠ 2 := fun eq => noIn i j ij (g.injective (eq.trans two.symm))
  have edge := edges i j ij
  unfold Pinned at edge
  split at edge
  · exact edge.elim
  · simpa only [gj,false_and,if_false] using edge

def pinnedCopy (i : Fin 17) : Fin 32 :=
  ([0, 2, 20, 3, 4, 5, 6, 7, 8, 9, 12, 1, 11, 15, 14, 13, 10] : List (Fin 32)).get! i.val

/-- Move b and its other core neighbour while keeping a and labels 3..9 fixed. -/
theorem pinned_embedding : Function.Injective pinnedCopy ∧
    (∀ i j, Arc false i j → Pinned (pinnedCopy i) (pinnedCopy j)) ∧
    (∀ i : Fin 17, i=0 ∨ (3 ≤ i.val ∧ i.val < 10) → (pinnedCopy i).val = i.val) := by
  change (∀ i j, pinnedCopy i = pinnedCopy j → i = j) ∧ _
  decide

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Order17
