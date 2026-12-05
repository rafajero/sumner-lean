import Sumner_CriticalColumns

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite
open Finset Forced17
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def hostRows : List ℕ := [1576, 681, 4043, 4294959216, 2097095, 4294963220, 4003, 3881, 3627, 3112, 2090, 43, 536866767, 1073729479, 2147454919, 4294905799, 4294840263, 4294709191, 4294447047, 4293922759, 4292874183, 4290777047, 4286582743, 4278194135, 4261416919, 4227862487, 4160753623, 4026535895, 3758100439, 3221233623, 2147499991, 32727]
def R (i j : Fin 32) := (hostRows.get! i.val).testBit j.val=true
instance : DecidableRel R := fun _ _ => inferInstanceAs (Decidable (_=true))

theorem host_profile : MixedBrooms.Tournament R ∧ (univ.filter (R 0)).card=4 ∧
    (univ.filter (R 0)).card≠17-1 ∧ (univ.filter (R 0)).card≠17-2 ∧ 32=2*17-2 := by
  change (∀ u v, R u v ↔ u≠v ∧ ¬R v u) ∧ _
  decide

private noncomputable def anchor (b : Bool) : Finset (Fin 32) := if b then {1,3,4} else {0,5,2}

private def hub (b : Bool) (i : Fin 3) : Fin 32 :=
  ((if b then [1,3,4] else [0,5,2]) : List (Fin 32)).get! i.val

private theorem anchors : Disjoint (anchor false) (anchor true) ∧
    (∀ b i, hub b i∈anchor b) ∧
    (∀ b v, (∃ i, R (hub b i) v) ∧ (∃ i, R v (hub b i))) ∧
    (∀ b (W : Finset (Fin 3)), W.Nonempty → W≠univ →
      ∃ i∈W, ∃ j, j∉W ∧ R (hub b j) (hub b i)) := by decide

/-- Two disjoint strongly connected sets each send and receive an arc at every vertex.
At least one entire set survives each single-vertex deletion. -/
theorem robust_cut (S U : Finset (Fin 32)) (small : S.card≤1)
    (_dis : Disjoint S U) (occupied : U.Nonempty) (proper : S∪U≠univ) :
    ∃ u∈U, ∃ v, v∉S ∧ v∉U ∧ R v u := by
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
  let W := univ.filter (fun i : Fin 3 => hub b i∈U)
  have member (i) : i∈W ↔ hub b i∈U := by simp [W]
  have alive (i) : hub b i∉S := disjoint_left.mp live.symm (anchors.2.1 b i)
  by_cases nonempty : W.Nonempty
  · by_cases whole : W=univ
    · obtain ⟨i,edge⟩ := (anchors.2.2.1 b x).2
      exact ⟨_,(member i).mp (whole.symm ▸ mem_univ i),x,hxS,hxU,edge⟩
    · obtain ⟨i,hi,j,hj,edge⟩ := anchors.2.2.2 b W nonempty whole
      exact ⟨_,(member i).mp hi,_,alive j,fun h => hj ((member j).mpr h),edge⟩
  · obtain ⟨j,edge⟩ := (anchors.2.2.1 b a).1
    exact ⟨a,ha,_,alive j,fun h => nonempty ⟨j,(member j).mpr h⟩,edge⟩


def copy (i : Fin 17) : Fin 32 := ([0, 2, 12, 3, 4, 5, 6, 7, 8, 10, 9, 13, 29, 15, 11, 1, 14] : List (Fin 32)).get! i.val

/-- The adjacent moves 1 to 2 and 2 to 12 suffice, with every other core image fixed. -/
theorem full_copy : Function.Injective copy ∧ (∀ i j, Forced17.Tree i j → R (copy i) (copy j)) ∧
    (∀ i : Fin 9, copy (coreLabel i)=start i ↔ i≠1 ∧ i≠2) ∧
    copy (coreLabel 1)=2 ∧ copy (coreLabel 2)=12 := by
  change (∀ i j, copy i=copy j → i=j) ∧ _
  decide

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite
