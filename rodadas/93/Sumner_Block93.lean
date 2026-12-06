import Sumner_TwoLeafPools

namespace SumnerLocal.ThreeArmBounds.Round93
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def fiber (x : Nat) : Nat :=
  if x < 4 then 0 else if x < 8 then 1 else if x < 11 then 2 else
  if x < 14 then 3 else if x < 18 then 4 else if x < 21 then 5 else 6

def arc (x y : Nat) : Bool := Id.run do
  let i := fiber x
  let j := fiber y
  if i != j then return [1,2,4].contains ((j+7-i)%7)
  let n := [4,4,3,3,4,3,21].get! i
  let d := (y+n-x)%n
  return d != 0 && (2*d<n || (2*d==n && x<y))

def sites := List.range 42
def base := [13,5,18,12,1,19,10,20,2,0,17,9]
def spine (h : List Nat) : Bool :=
  h.length == 12 && decide h.Nodup && h.all (· < 42) &&
  (List.range 11).all (fun i => if i%2==0 then arc (h.get! (i+1)) (h.get! i)
                                else arc (h.get! i) (h.get! (i+1)))
def score (h : List Nat) : Nat × Nat × Nat := Id.run do
  let f := sites.filter (fun x => !(h.contains x))
  let a := fun x => arc (h.get! 0) x
  let b := fun x => arc x (h.get! 11)
  return ((f.filter a).length,(f.filter b).length,(f.filter (fun x => a x || b x)).length)
def hall (h : List Nat) : Bool := Id.run do
  let (a,b,u) := score h
  return a>=5 && b>=5 && u>=10

theorem initial : spine base = true ∧ score base = (5,5,9) := by decide

/-- Quantifies over all 12 core positions and all 42 host vertices. -/
theorem no_single_repair : ∀ (i : Fin 12) (w : Fin 42),
    spine (base.set i.val w.val) = true → hall (base.set i.val w.val) = false := by decide

def complete (h a b : List Nat) : Bool :=
  spine h && a.length==5 && b.length==5 && decide (h++a++b).Nodup &&
  a.all (fun x => x<42 && arc (h.get! 0) x) &&
  b.all (fun x => x<42 && arc x (h.get! 11))

theorem interior_first :
    let h := base.set 6 21
    spine h = true ∧ score h = (5,5,9) ∧
    complete (h.set 0 10) [11,13,14,15,16] [3,4,6,7,8] = true := by decide

theorem parent_first :
    let h := base.set 0 8
    spine h = true ∧ score h = (26,4,30) ∧
    complete (h.set 2 13) [11,14,15,16,21] [3,4,6,7,18] = true := by decide

set_option linter.hashCommand false
#print axioms initial
#print axioms no_single_repair
#print axioms interior_first
#print axioms parent_first
end SumnerLocal.ThreeArmBounds.Round93
