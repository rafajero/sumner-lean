import Sumner_ForcedCut85
import Sumner_MoveMinimum

namespace SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.Example
open Finset MixedBrooms SinkExtension LeafHall.Exchange LeafHall.Exchange.Forced17
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- Original labels after deleting leaf 15, an out-leaf of vertex 8. -/
def label (i : Fin 16) : Fin 17 := ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16] : List (Fin 17)).get i
def pruned (i j : Fin 16) : Prop := Forced17.Tree (label i) (label j)
instance : DecidableRel pruned := fun i j => inferInstanceAs (Decidable (Forced17.Tree (label i) (label j)))

private def firstCode : Fin 16 → Fin 32 :=
  ([0,1,2,3,4,5,6,7,8,10,9,12,15,14,11,13] : List (Fin 32)).get
private def secondCode : Fin 16 → Fin 32 :=
  ([27,18,17,19,31,29,22,25,8,28,30,24,16,20,9,23] : List (Fin 32)).get
def first : Fin 16 ↪ Fin 32 := ⟨firstCode,by decide⟩
def second : Fin 16 ↪ Fin 32 := ⟨secondCode,by decide⟩

/-- All possible out-leaf positions are occupied in the initial pruned copy. -/
theorem initial_blocked : Rooted pruned ThreeMove.R 8 8 first ∧
    ∀ x, ThreeMove.R 8 x → x∈univ.map first := by
  change (_ ∧ ∀ i j, pruned i j → ThreeMove.R (first i) (first j)) ∧ _
  decide

/-- The parent and site 9 are the complete intersection of the two occupied sets. -/
theorem intersection : Rooted pruned ThreeMove.R 8 8 second ∧
    univ.map first ∩ univ.map second=({9,8} : Finset (Fin 32)) := by
  change (_ ∧ ∀ i j, pruned i j → ThreeMove.R (second i) (second j)) ∧ _
  decide

theorem from_cut : Embeds (LeafTransfer.Add pruned 8 true 1) ThreeMove.R := by
  apply gain_of_overlap_cut (D:=pruned) (R:=ThreeMove.R) (p:=(8 : Fin 16)) true ThreeMove.robust_cut ({9} : Finset (Fin 32)) {8}
    (by decide) (by decide) (by decide) (by decide)
  intro u hu
  have eq : u=8 := mem_singleton.mp hu
  subst u
  refine ⟨first,second,initial_blocked.1,intersection.1,?_⟩
  intro x hx _
  simpa only [intersection.2,mem_union,mem_singleton,mem_insert] using hx

private def toPruned : Fin 17 ↪ (Fin 16 ⊕ Fin 1) :=
  ⟨([.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,
     .inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0,.inl 15] : List (Fin 16 ⊕ Fin 1)).get,by decide⟩

private instance decidableAdd : DecidableRel (LeafTransfer.Add pruned 8 true 1) := by
  rintro (i|i) (j|j) <;> unfold LeafTransfer.Add <;> infer_instance

/-- The completed instance has exactly the original 17-vertex edge relation. -/
theorem original_from_cut : Embeds Forced17.Tree ThreeMove.R := by
  have same : ∀ i j, Forced17.Tree i j ↔ LeafTransfer.Add pruned 8 true 1 (toPruned i) (toPruned j) := by decide
  obtain ⟨f,ok⟩ := from_cut
  exact ⟨toPruned.trans f,fun i j h => ok _ _ ((same i j).mp h)⟩

end SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.Example
