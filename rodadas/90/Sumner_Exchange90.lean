import Sumner_Cut90

namespace SumnerLocal.ThreeArmBounds.Pivot.Round90
open Finset
open scoped Classical

/-- Score after removing t and inserting w, including the score of the newly
external t. This identity gives the exact one-exchange test. -/
theorem swap_score {V : Type} (T : V → V → Prop) (Z : Finset V) {t w : V}
    (ht : t ∈ Z) (hw : w ∉ Z) (x : V) :
    ((insert w (Z.erase t)).filter (T x)).card + (if T x t then 1 else 0) =
    (Z.filter (T x)).card + (if T x w then 1 else 0) := by
  let S := Z.erase t
  have nw : w ∉ S := fun h => hw (mem_erase.mp h).2
  have nt : t ∉ S := not_mem_erase _ _
  have add (y : V) (hy : y ∉ S) :
      ((insert y S).filter (T x)).card = (S.filter (T x)).card + (if T x y then 1 else 0) := by
    have h : y ∉ S.filter (T x) := fun k => hy (mem_filter.mp k).1
    by_cases xy : T x y <;> simp [filter_insert,xy,h]
  have old := add t nt
  rw [show insert t S=Z from insert_erase ht] at old
  rw [add w nw,old]; omega

namespace Residual
def host (x y : Fin 42) : Bool := Id.run do
  let a := x.val / 6
  let b := x.val % 6
  let c := y.val / 6
  let d := y.val % 6
  if a != c then return [1,2,4].contains ((c+7-a)%7)
  if (b==0 && d==4) || (b==4 && d==0) then return b==0
  let delta := (d+6-b)%6
  return delta==1 || delta==2 || (delta==3 && b<d)

def tree (i j : Fin 22) : Bool :=
  (j.val < 11 && j.val%2==0 && i.val==j.val+1) ||
  (i.val < 11 && i.val%2==1 && j.val==i.val+1) ||
  (i.val==0 && 12≤j.val && j.val<17) || (i.val≥17 && j.val==11)

def full (k : Fin 7) (i : Fin 22) : Fin 42 :=
  (([4,20,2,38,18,23,33,25,30,22,34,6,17,8,15,27,9,0,39,40,28,26] : List ℕ).get! i.val + 6*k.val : ℕ)
set_option maxRecDepth 80000
set_option maxHeartbeats 10000000

theorem embeddings : ∀ k, Function.Injective (full k) ∧
    ∀ i j, tree i j=true → host (full k i) (full k j)=true := by decide

theorem degree_classes : ∀ x : Fin 42,
    (22 ≤ (univ.filter (fun y => host y x=true)).card ↔ x.val%6=4) ∧
    (22 ≤ (univ.filter (fun y => host x y=true)).card ↔ x.val%6=0) := by decide

theorem parent_images : ∀ x : Fin 42,
    (x.val%6=4 ↔ ∃ k, full k 0=x) ∧ (x.val%6=0 ↔ ∃ k, full k 11=x) := by decide

theorem covers_both : ∀ x y : Fin 42, x≠y →
    (∃ k, host x (full k 0)=true ∧ host y (full k 0)=true) ∧
    (∃ k, host (full k 11) x=true ∧ host (full k 11) y=true) := by decide

set_option linter.hashCommand false
#print axioms swap_score
#print axioms embeddings
#print axioms degree_classes
#print axioms parent_images
#print axioms covers_both
end Residual
end SumnerLocal.ThreeArmBounds.Pivot.Round90
