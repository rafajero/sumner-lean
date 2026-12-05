import Sumner_DirectionData

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples
open Finset Forced17
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- Each model is a tournament of the required order with an exceptional degree. -/
theorem host_profile : (∀ m, MixedBrooms.Tournament (R m)) ∧
    (∀ m, (univ.filter (R m 0)).card≠17-1 ∧ (univ.filter (R m 0)).card≠17-2) ∧
    32=2*17-2 := by
  change (∀ m u v, R m u v ↔ u≠v ∧ ¬R m v u) ∧ _
  decide

private noncomputable def anchor (b : Bool) : Finset (Fin 32) := if b then {1,7,8,16} else {4,15,5}

private def hub (b : Bool) (i : Fin 4) : Fin 32 :=
  ((if b then [1,7,8,16] else [4,15,5,4]) : List (Fin 32)).get! i.val

private theorem anchors : Disjoint (anchor false) (anchor true) ∧
    (∀ b i, hub b i∈anchor b) ∧
    (∀ m b v, (∃ i, R m (hub b i) v) ∧ (∃ i, R m v (hub b i))) ∧
    (∀ m b (W : Finset (Fin 4)), W.Nonempty → W≠univ →
      ∃ i∈W, ∃ j, j∉W ∧ R m (hub b j) (hub b i)) := by decide

/-- Two disjoint strongly connected sets each send and receive an arc at every vertex.
At least one entire set survives each single-vertex deletion. -/
theorem robust_cut (m : Fin 4) (S U : Finset (Fin 32)) (small : S.card≤1)
    (_dis : Disjoint S U) (occupied : U.Nonempty) (proper : S∪U≠univ) :
    ∃ u∈U, ∃ v, v∉S ∧ v∉U ∧ R m v u := by
  classical
  have choose : ∃ b, Disjoint S (anchor b) := by
    by_cases h : Disjoint S (anchor false)
    · exact ⟨false,h⟩
    · refine ⟨true,disjoint_left.mpr ?_⟩
      obtain ⟨x,hS,hFalse⟩ := not_disjoint_iff.mp h
      intro y hy hTrue
      exact disjoint_left.mp anchors.1 hFalse ((card_le_one.mp small _ hy _ hS) ▸ hTrue)
  obtain ⟨b,live⟩ := choose
  obtain ⟨a,ha⟩ := occupied
  have exterior : ∃ x, x∉S ∧ x∉U := by
    by_contra! h
    exact proper (eq_univ_of_forall (fun x => by
      by_cases s : x∈S
      · exact mem_union_left _ s
      · exact mem_union_right _ (h x s)))
  obtain ⟨x,hxS,hxU⟩ := exterior
  let W := univ.filter (fun i : Fin 4 => hub b i∈U)
  have member (i) : i∈W ↔ hub b i∈U := by simp [W]
  have alive (i) : hub b i∉S := disjoint_left.mp live.symm (anchors.2.1 b i)
  by_cases nonempty : W.Nonempty
  · by_cases whole : W=univ
    · obtain ⟨i,edge⟩ := (anchors.2.2.1 m b x).2
      exact ⟨_,(member i).mp (whole.symm ▸ mem_univ i),x,hxS,hxU,edge⟩
    · obtain ⟨i,hi,j,hj,edge⟩ := anchors.2.2.2 m b W nonempty whole
      exact ⟨_,(member i).mp hi,_,alive j,fun h => hj ((member j).mpr h),edge⟩
  · obtain ⟨j,edge⟩ := (anchors.2.2.1 m b a).1
    exact ⟨a,ha,_,alive j,fun h => nonempty ⟨j,(member j).mpr h⟩,edge⟩

def full (m : Fin 4) (i : Fin 17) : Fin 32 := (copies.get! m.val).get! i.val

/-- Explicit full copies moving at most the terminal parent and its neighbour. -/
theorem full_copies : ∀ m, Function.Injective (full m) ∧
    (∀ i j, Forced17.Tree i j → R m (full m i) (full m j)) ∧
    (∀ i : Fin 9, 2≤i.val → full m (coreLabel i)=start i) := by
  change ∀ m, (∀ i j, full m i=full m j → i=j) ∧ _
  decide

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples
