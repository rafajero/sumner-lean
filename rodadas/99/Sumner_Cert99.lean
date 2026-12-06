import Sumner_Cert97
namespace SumnerLocal.Round99.Cert
open SumnerLocal.Round95.Cert SumnerLocal.Round97
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
def seeds : List (List (Nat × Nat)) :=
  [[(0,18),(17,18),(5,21)],[(3,17),(9,19),(5,21)],[(3,17),(9,20),(5,21)]]
theorem unique_repair : seeds.all (fun es =>
  let r := es.foldl turn first
  let g := initial.set 0 21
  core r initial && (signature r initial == (5,5,9)) &&
  ((children r initial).filter (full r) == [g]) &&
  (signature r g == (16,5,17))) = true := by decide

def critical (r : Rows) (inc : Bool) (z : List Nat) : List Nat :=
  sites.bind fun x =>
    let s := z.filter fun y => if inc then arc r y x else arc r x y
    if !(z.contains x) && 2*s.length == z.length then
      s.map fun y => 42 * max x y + min x y
    else []

def pairCheck (p : Nat) (za zb : List Nat) (inc : Bool) (na nb : Nat) :=
  let r := [(p,17),(0,18),(1,21)].foldl turn first
  let ca := critical r false za
  let cb := critical r inc zb
  uniform r false za (za.length/2) && uniform r inc zb (zb.length/2) &&
    ca.length == na && cb.length == nb && !(ca.any fun e => cb.contains e)
theorem disjoint_witnesses :
  pairCheck 1 [2,4,5,8,13,14,18,19] [2,3,4,5,8,9,12,16,17,20] true 124 135 = true ∧
  pairCheck 16 [2,6,8,13,16,19] [0,3,5,7,10,11,15,18,19,21] false 102 95 = true := by decide
set_option linter.hashCommand false
#print axioms unique_repair
#print axioms disjoint_witnesses
end SumnerLocal.Round99.Cert
