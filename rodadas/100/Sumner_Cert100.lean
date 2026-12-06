import Sumner_Repair98
namespace SumnerLocal.Round100.Cert
open SumnerLocal.Round95.Cert SumnerLocal.Round97 SumnerLocal.Round98
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
/-- The right pool is shared exactly; the replacement's only new spine edge
is already among the three reversed edges. -/
theorem shared_support : (repairs.all fun entry =>
  let r := entry.1.foldl turn first
  let g := entry.2.2
  let h := initial.set 0 g
  let n := incoming r 9
  entry.1.contains (5,g) && (signature r h == (16,5,17)) &&
    ((free initial &&& n) == (free h &&& n)) &&
    ((free h &&& n) == [3,4,6,7,8].foldl (fun m x => m ||| 2^x) 0)) = true := by decide

def flips : List (Nat × Nat) := [(0,10),(3,17),(5,9),(9,10)]
def preds : List (Nat × Bool × List Nat) := [(0, false, [0, 3, 6, 7, 9, 13, 14, 18, 19, 21]), (1, true, [2, 5, 8, 10, 11, 16, 17, 21]), (2, false, [0, 1, 5, 7, 8, 13, 14, 15, 18, 19]), (3, false, [1, 4, 6, 8, 10, 11, 13, 15, 18, 19])]
theorem covered_predecessors : preds.length = 4 ∧ (preds.all fun p =>
    let es := flips.erase (flips.get! p.1)
    uniform (es.foldl turn first) p.2.1 p.2.2 (p.2.2.length/2)) = true := by decide
theorem outside_repair :
    let r := flips.foldl turn first
    core r initial = true ∧ signature r initial = (5,5,9) ∧
      core r (initial.set 6 21) = true ∧ full r (initial.set 6 21) = true := by decide
set_option linter.hashCommand false
#print axioms shared_support
#print axioms covered_predecessors
#print axioms outside_repair
end SumnerLocal.Round100.Cert
