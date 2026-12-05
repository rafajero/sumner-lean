import Sumner_FixedParents

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.ParentMoves
open Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

/-- k indexes the four leaf parents in the order 0,2,6,8. Sites are indexed 9..31. -/
def root (k : Fin 4) : Fin 9 := ([0,2,6,8] : List (Fin 9)).get! k.val
def site (z : Fin 23) : Fin 32 := ⟨9+z.val,by omega⟩
def core (k : Fin 4) (z : Fin 23) (i : Fin 9) : Fin 32 :=
  if i = root k then site z else start i

def relation (twin : Bool) (u v : Fin 32) := if twin then Twin u v else Host u v
instance (twin : Bool) : DecidableRel (relation twin) := fun u v => by
  cases twin <;> simp only [relation,Bool.false_eq_true,if_false,if_true] <;> infer_instance

/-- Exactly the permitted host/parent/site triples. -/
def allowed (twin : Bool) (k : Fin 4) (z : Fin 23) : Bool :=
  match k.val with
  | 0 => !twin || decide (z.val < 3)
  | 1 => twin && decide (3 ≤ z.val)
  | 2 => false
  | _ => true

private def witnesses : List (List (Fin 32)) := [[0,28,13,31,30,10,11,12],
  [0,9,15,19,21,11,10,14],
  [0,15,30,21,18,10,9,20],
  [12,13,28,30,14,9,11,24],
  [12,14,27,25,18,10,11,16],
  [9,2,13,15,12,11,10,14],
  [2,9,15,31,21,10,11,17],
  [2,9,12,13,18,11,10,19],
  [10,9,14,30,31,8,28,11],
  [8,9,16,23,21,11,10,25],
  [8,9,19,20,13,18,22,31],
  [8,10,11,14,31,17,12,30]]
private def indexBySite : List (List ℕ) := [[4,3,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1],
  [0,0,0,6,6,6,7,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [11,10,10,8,8,10,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9]]

private def imageOf (k : Fin 4) (z : Fin 23) (i : Fin 17) : Fin 32 :=
  if hi : i.val < 9 then core k z ⟨i.val,hi⟩ else
    (witnesses.get! ((indexBySite.get! k.val).get! z.val)).get! (i.val-9)

private theorem core_image (k : Fin 4) (z : Fin 23) (i : Fin 9) :
    imageOf k z (coreLabel i) = core k z i := by
  simp [imageOf,coreLabel,i.isLt]

private def coreEdges : List (Fin 9 × Fin 9) :=
  [(1,0),(2,1),(2,3),(3,4),(5,4),(6,5),(6,7),(7,8)]

private theorem core_edges_tree : ∀ e ∈ coreEdges, Tree (coreLabel e.1) (coreLabel e.2) := by decide

private theorem core_test : ∀ (tw : Bool) (k : Fin 4) (z : Fin 23),
    coreEdges.all (fun e => decide (relation tw (core k z e.1) (core k z e.2))) =
      allowed tw k z := by decide

private theorem certificates : ∀ (tw : Bool) (k : Fin 4) (z : Fin 23), allowed tw k z = true →
    (List.ofFn (imageOf k z)).Nodup ∧ arcList.all
      (fun e => decide (relation tw (imageOf k z e.1) (imageOf k z e.2))) = true := by decide

/-- Exhaustive in both hosts, in the parent, in the new site and in all
possible leaf reassignments, with the other eight core labels fixed. -/
theorem complete_iff (tw : Bool) (k : Fin 4) (z : Fin 23) :
    (∃ h : Fin 17 ↪ Fin 32, (∀ i, h (coreLabel i) = core k z i) ∧
      ∀ i j, Tree i j → relation tw (h i) (h j)) ↔ allowed tw k z = true := by
  constructor
  · rintro ⟨h,fixes,edges⟩
    rw [← core_test]
    apply List.all_eq_true.mpr
    intro e he
    apply decide_eq_true
    simpa only [fixes] using edges _ _ (core_edges_tree e he)
  · intro yes
    obtain ⟨different,arcs⟩ := certificates tw k z yes
    refine ⟨⟨imageOf k z,List.nodup_ofFn.mp different⟩,core_image k z,?_⟩
    intro i j tree
    exact of_decide_eq_true (List.all_eq_true.mp arcs (i,j) ((arcs_exact i j).mp tree))

/-- Counts for parents 0,2,6,8 respectively. -/
theorem destination_counts :
    (∀ k : Fin 4, (univ.filter (fun z => allowed false k z = true)).card =
      ([23,0,0,23] : List ℕ).get! k.val) ∧
    (∀ k : Fin 4, (univ.filter (fun z => allowed true k z = true)).card =
      ([3,20,0,23] : List ℕ).get! k.val) := by decide

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.ParentMoves
