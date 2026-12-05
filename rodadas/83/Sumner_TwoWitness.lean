import Sumner_TwoVacancies
import Sumner_ThreeMoveHost

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoWitness
open Finset Forced17 MixedBrooms.Attachment.Graft TwoVacancies
open scoped Classical

def finish : Fin 9 ↪ Fin 32 := restrictCore ⟨ThreeMove.copy,ThreeMove.full_copy.1⟩
noncomputable def releases : Finset (Fin 32) := {3,4}
noncomputable def arrivals : Finset (Fin 32) := {12,13}
noncomputable def O := others ThreeMove.R parent sign start releases arrivals 3
noncomputable def A := candidates ThreeMove.R (room start releases arrivals) (sign 3) (finish (parent 3))
def D (i j : Fin 9) := Forced17.Tree (coreLabel i) (coreLabel j)

theorem endpoints : lost start finish=releases ∧ lost finish start=arrivals :=
  by
    constructor
    · ext v
      simp only [lost,mem_sdiff,mem_map,mem_univ,true_and,releases,mem_insert,mem_singleton]
      exact (by decide : ∀ w : Fin 32, ((∃ i,start i=w) ∧ ¬∃ i,finish i=w) ↔ w=3 ∨ w=4) v
    · ext v
      simp only [lost,mem_sdiff,mem_map,mem_univ,true_and,arrivals,mem_insert,mem_singleton]
      exact (by decide : ∀ w : Fin 32, ((∃ i,finish i=w) ∧ ¬∃ i,start i=w) ↔ w=12 ∨ w=13) v

theorem fixed_rows : ∀ l : Fin 8, l≠3 → finish (parent l)=start (parent l) := by decide

private def available (v : Fin 32) := (9≤v.val ∨ v=3 ∨ v=4) ∧ v≠12 ∧ v≠13
private instance (v) : Decidable (available v) := by unfold available; infer_instance
private theorem vacant (v : Fin 32) : v∈room start releases arrivals ↔ available v := by
  rw [← endpoints.1,← endpoints.2,← free_after,mem_free]
  exact (by decide : ∀ w : Fin 32, (∀ i,finish i≠w) ↔ available w) v
private def eligible (l : Fin 8) (v : Fin 32) := l≠3 ∧ available v ∧
  (if sign l then ThreeMove.R (start (parent l)) v else ThreeMove.R v (start (parent l)))
private instance (l v) : Decidable (eligible l v) := by unfold eligible; infer_instance
private theorem mem_O (l v) : v∈O l ↔ eligible l v := by
  classical by_cases h : l=(3:Fin 8) <;> simp [O,others,eligible,h,mem_candidates,orient,vacant]

theorem options : A=({3,4,29,30,31} : Finset (Fin 32)) := by
  ext v
  rw [A,mem_candidates,vacant]
  change (available v ∧ ThreeMove.R v 12) ↔ _
  exact (by decide : ∀ w : Fin 32, (available w ∧ ThreeMove.R w 12) ↔ w∈({3,4,29,30,31}:Finset (Fin 32))) v

private def left (i : Fin 7) := ([0,1,2,4,5,6,7]:List (Fin 8)).get! i.val
private def right (i : Fin 7) := ([10,9,14,4,11,3,15]:List (Fin 32)).get! i.val

theorem seven_and_escape : rank O=7 ∧ (29:Fin 32)∈A ∧ (29:Fin 32)∉CriticalColumns.forced O := by
  classical
  have vals : (∀ i j, left i=left j → i=j) ∧ (∀ i j, right i=right j → i=j) ∧
      ∀ i, eligible (left i) (right i) ∧ right i≠29 := by decide
  let a : Fin 7 ↪ Fin 8 := ⟨left,vals.1⟩
  let b : Fin 7 ↪ Fin 32 := ⟨right,vals.2.1⟩
  have ok (i) : b i∈O (a i) := (mem_O _ _).mpr (vals.2.2 i).1
  have low := (matches_iff O 7).mp ⟨a,b,ok⟩
  have empty : O 3=∅ := by simp [O,others]
  have upper := CriticalColumns.hall_bound O ({3}:Finset (Fin 8))
  simp only [card_singleton,singleton_biUnion,empty,card_empty,zero_add,Fintype.card_fin] at upper
  refine ⟨by omega,by rw [options]; decide,?_⟩
  intro forced
  have keep := (matches_iff (drop O 29) 7).mp ⟨a,b,fun i => (mem_drop _ _ _ _).mpr ⟨(vals.2.2 i).2,ok _⟩⟩
  have loss := (CriticalColumns.loss_iff O 29).mpr forced
  omega

theorem gain_eight : TerminalPair.Legal D ThreeMove.R finish ∧
    ∃ idx : Fin 8 ↪ Fin 8, Extends D ThreeMove.R (parent ∘ idx) (sign ∘ idx) finish := by
  apply (gain_iff D ThreeMove.R parent sign start finish releases arrivals 3 8 endpoints.1 endpoints.2 fixed_rows).mpr
  exact ⟨fun i j h => ThreeMove.full_copy.2.1 _ _ h,Or.inr ⟨seven_and_escape.1.symm ▸ rfl,29,seven_and_escape.2⟩⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoWitness
