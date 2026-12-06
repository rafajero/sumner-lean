import Sumner_ReservedPair86
import Sumner_HallExample85
import Sumner_Family83

namespace SumnerLocal.ThreeArmBounds.Pivot.Round86
open Finset MixedBrooms SinkExtension Attachment.Graft
open Round85.LastLeaf

theorem opposite_true {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R] (v : V) :
    opposite R true v=univ.filter (fun x => R x v) := by
  ext x; simp [opposite,orient]

namespace PairExample
open Example LeafHall.Exchange
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem k_two : (opposite pruned true 8).card=2 := by rw [opposite_true]; decide

def pairAtZero : Siblings pruned 8 :=
  ⟨0,9,11,by decide,by decide,by decide,by unfold Pendant; decide,by unfold Pendant; decide⟩

/-- Independently known bound for this pruning. This supplies the two spare sites
without invoking Sumner at order sixteen. -/
theorem pruned26 : Universal pruned 26 := by
  intro V _ R tour size
  obtain ⟨f,ok⟩ := Family83.original26 R tour size
  let inc : Fin 16 ↪ Fin 17 := ⟨label,by decide⟩
  exact ⟨inc.trans f,fun i j h => ok (label i) (label j) h⟩

theorem separating_pair : (∀ v : Fin 32, ThreeMove.R 0 v → ThreeMove.R 3 v → v=5) ∧
    (opposite ThreeMove.R true 5).card=9 := by
  rw [opposite_true]; decide

/-- Completion by reserving 0 and 3, using an actual bound for the pruning. -/
theorem from_pair : Embeds (LeafTransfer.Add pruned 8 true 1) ThreeMove.R := by
  by_contra no
  have cover := pair_coverage ThreeMove.host_profile.1
    (avoids_of_universal (8 : Fin 16) ThreeMove.host_profile.1 pruned26 (by decide)) no
  obtain ⟨v,hv,av,bv⟩ := cover 0 3 (by decide)
  have eq := separating_pair.1 v av bv
  subst v
  have bound := (mem_filter.mp hv).2
  rw [k_two,separating_pair.2] at bound
  simp at bound

end PairExample
end SumnerLocal.ThreeArmBounds.Pivot.Round86
