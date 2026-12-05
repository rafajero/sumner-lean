import Sumner_OneParentChain

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.ChainWitness
open Finset Forced17 MixedBrooms.Attachment.Graft OneParentChain
open scoped Classical

private def available (v : Fin 32) := v≠12 ∧ (v=1 ∨ ∀ i : Fin 9, start i≠v)
private instance (v) : Decidable (available v) := by unfold available; infer_instance
private theorem free_test (v : Fin 32) : v∈slots start 1 12 ↔ available v := by
  classical simp only [slots,mem_erase,mem_insert,mem_free,available]; rfl

noncomputable def others := residual SevenSite.R parent sign start 1 12 3
noncomputable def options := candidates SevenSite.R (slots start 1 12) (sign 3)
  (Sites.place start 1 [2] 12 (parent 3))

private def eligible (l : Fin 8) (v : Fin 32) := l≠3 ∧ available v ∧
  (if sign l then SevenSite.R (start (parent l)) v else SevenSite.R v (start (parent l)))
private instance (l v) : Decidable (eligible l v) := by unfold eligible; infer_instance

private theorem other_test (l v) : v∈others l ↔ eligible l v := by
  classical by_cases h : l=(3:Fin 8) <;> simp [others,residual,eligible,h,mem_candidates,orient,free_test]

theorem new_options : options=({29,30,31} : Finset (Fin 32)) := by
  classical
  ext v
  rw [options,mem_candidates,free_test]
  change (available v ∧ SevenSite.R v 12) ↔ _
  exact (by decide : ∀ y : Fin 32, (available y ∧ SevenSite.R y 12) ↔ y∈({29,30,31}:Finset (Fin 32))) v

private def left (i : Fin 7) := ([0,1,2,4,5,6,7]:List (Fin 8)).get! i.val
private def right (i : Fin 7) := ([10,9,13,15,11,1,14]:List (Fin 32)).get! i.val

theorem residual_seven : rank others=7 ∧ ∀ y∈options, y∉CriticalColumns.forced others := by
  classical
  have vals : (∀ i j, left i=left j → i=j) ∧ (∀ i j, right i=right j → i=j) ∧
      ∀ i, eligible (left i) (right i) ∧ (right i).val<29 := by decide
  let a : Fin 7 ↪ Fin 8 := ⟨left,vals.1⟩
  let b : Fin 7 ↪ Fin 32 := ⟨right,vals.2.1⟩
  have ok (i) : b i∈others (a i) := (other_test _ _).mpr (vals.2.2 i).1
  have low := (matches_iff others 7).mp ⟨a,b,ok⟩
  have empty : others 3=∅ := by simp [others,residual]
  have upper := CriticalColumns.hall_bound others ({3}:Finset (Fin 8))
  simp only [card_singleton,singleton_biUnion,empty,card_empty,zero_add,Fintype.card_fin] at upper
  have eq : rank others=7 := by omega
  refine ⟨eq,?_⟩
  intro y hy forced
  have size : 29≤y.val := by
    rw [new_options] at hy
    exact (by decide : ∀ v∈({29,30,31}:Finset (Fin 32)), 29≤v.val) y hy
  have kept := (matches_iff (drop others y) 7).mp ⟨a,b,fun i => (mem_drop _ _ _ _).mpr ⟨by
    intro same
    have small := (vals.2.2 i).2
    change right i=y at same
    rw [same] at small
    omega,ok i⟩⟩
  have loss := (CriticalColumns.loss_iff others y).mpr forced
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.ChainWitness
