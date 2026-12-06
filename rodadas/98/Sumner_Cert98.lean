import Sumner_Cert97
namespace SumnerLocal.Round98
open SumnerLocal.Round95.Cert
open SumnerLocal.Round97
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def octet := [2,4,5,8,13,14,18,19]
def changed98 (p g : Nat) : Rows := [(p,17),(18,0),(g,1)].foldl turn SumnerLocal.Round97.first
theorem initial_deficit :
    sites.filter (fun x => !(octet.contains x) && decide ((octet.filter (arc SumnerLocal.Round97.first x)).length < 4)) = [0] ∧
    octet.filter (arc SumnerLocal.Round97.first 0) = [2,4,14] ∧
    uniform (turn SumnerLocal.Round97.first (18,0)) false octet 4 = true := by decide
theorem family_witnesses : ([1,16].all fun p => (List.range 21).all fun i =>
    let r := changed98 p (i+21)
    core r initial && (signature r initial == (5,5,9)) &&
    !(uniform r true quartet 2) && uniform r false octet 4) = true := by decide
theorem family_repair : ([1,16].all fun p => (List.range 21).all fun i =>
    let r := changed98 p (i+21)
    let h := initial.set 0 6
    let g := h.set 1 14
    core r h && core r g && complete r (g.set 0 15) [5,16,21,22,23] [3,4,6,7,8]) = true := by decide
set_option linter.hashCommand false
#print axioms initial_deficit
#print axioms family_witnesses
#print axioms family_repair
end SumnerLocal.Round98
