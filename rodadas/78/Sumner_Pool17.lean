import Sumner_ReservedParent
import Sumner_FullRelocation
import Sumner_ParentMoves17

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.ParentMoves
open Finset Blocks MixedParent MixedBrooms.Attachment.Graft

def coreTree (i j : Fin 9) := Tree (coreLabel i) (coreLabel j)
private instance : DecidableRel coreTree := fun _ _ => inferInstanceAs (Decidable (Tree _ _))
private def gap : Gap (Fin 9) (Fin 32) := ⟨start,8⟩
private noncomputable def Z : Finset (Fin 32) := {12,13,14,15,16}
private noncomputable def plusLeaves : Finset (Fin 8) := {5,6}
private noncomputable def minusLeaves : Finset (Fin 8) := {7}

private theorem groups :
    (group parent sign gap.hole true).card = 2 ∧ (group parent sign gap.hole false).card = 1 := by
  have g (d) (l) : l ∈ group parent sign gap.hole d ↔ parent l = 8 ∧ sign l = d := by simp [group,gap]
  have pos : group parent sign gap.hole true = plusLeaves := by
    ext l; rw [g]
    exact (by decide : ∀ u, (parent u = 8 ∧ sign u = true) ↔ u ∈ plusLeaves) l
  have neg : group parent sign gap.hole false = minusLeaves := by
    ext l; rw [g]
    exact (by decide : ∀ u, (parent u = 8 ∧ sign u = false) ↔ u ∈ minusLeaves) l
  rw [pos,neg]; decide

private theorem legal : ∀ z ∈ Z, gap.CanClose coreTree Twin z := by
  intro z hz
  refine ⟨(gap.in_room z).mpr ?_,?_,?_⟩
  · exact (by decide : ∀ v ∈ Z, ∀ i : Fin 9, i ≠ 8 → start i ≠ v) z hz
  · exact (by decide : ∀ v ∈ Z, ∀ j : Fin 9, j ≠ 8 → coreTree 8 j → Twin v (start j)) z hz
  · exact (by decide : ∀ v ∈ Z, ∀ i : Fin 9, i ≠ 8 → coreTree i 8 → Twin (start i) v) z hz

private def label : Fin 5 ↪ Fin 8 := ⟨fun j => ⟨j.val,by omega⟩,by decide⟩
private def otherSite : Fin 5 ↪ Fin 32 := ⟨fun j => ([9,10,17,18,19] : List (Fin 32)).get! j.val,by decide⟩

private theorem in_avoid {I W : Type} (t : I → Finset W) (S : Finset W) (i : I) (v : W) :
    v ∈ avoid t S i ↔ v ∈ t i ∧ v ∉ S := by classical exact mem_sdiff

private theorem others_outside : 5 ≤ rank (avoid (other (gap.options Twin parent sign) parent gap.hole) Z) := by
  apply (matches_iff _ 5).mp
  refine ⟨label,otherSite,?_⟩
  intro j
  rw [in_avoid]
  refine ⟨?_,(by decide : ∀ i, otherSite i ∉ Z) j⟩
  have off := (by decide : ∀ i, parent (label i) ≠ 8) j
  simp only [other,show gap.hole = 8 from rfl,off,if_false,Gap.options,mem_candidates]
  refine ⟨(gap.in_room _).mpr ?_,?_⟩
  · exact (by decide : ∀ j i, i ≠ 8 → start i ≠ otherSite j) j
  · exact (by unfold orient; decide : ∀ j, orient Twin (sign (label j)) (start (parent (label j))) (otherSite j)) j

/-- Instantiate the general sufficient theorem on Twin with parent 8. The
other five leaves have a common placement outside the five legal sites. -/
theorem five_site_repair :
    ∃ z : Fin 32, 12 ≤ z.val ∧ z.val ≤ 16 ∧ ∃ g : Fin 9 ↪ Fin 32, g 8 = z ∧
      (∀ i, i ≠ 8 → g i = start i) ∧ Extends coreTree Twin parent sign g := by
  have irr : ∀ i, ¬coreTree i i := by decide
  have sound : gap.Sound coreTree Twin := fun i j _ _ arc => twin_start_legal i j arc
  have large : 2*(group parent sign gap.hole false).card-1 + (2*(group parent sign gap.hole true).card-1) < Z.card := by
    rw [groups.1,groups.2]; decide
  obtain ⟨z,hz,idx,ext⟩ := exists_reserved gap coreTree Twin twin_tournament parent sign irr sound Z legal large
  let g := gap.close z (legal z hz).1
  have edges := gap.close_edges coreTree Twin irr sound (legal z hz)
  have cap := (partial_iff coreTree Twin parent sign g edges _).mpr ⟨idx,ext⟩
  rw [groups.1,groups.2] at cap
  have full : Fintype.card (Fin 8) ≤ rank (board Twin parent sign g) := by
    rw [Fintype.card_fin]
    have := others_outside
    omega
  obtain ⟨lo,hi⟩ := (by decide : ∀ v ∈ Z, 12 ≤ v.val ∧ v.val ≤ 16) z hz
  exact ⟨z,lo,hi,g,gap.close_here _ _,fun i h => gap.close_there _ _ h,(full_rank_iff coreTree Twin parent sign g edges).mpr full⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.ParentMoves
