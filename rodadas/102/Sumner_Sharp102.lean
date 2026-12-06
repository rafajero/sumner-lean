import Sumner_Cert97
namespace SumnerLocal.Round102.Sharp
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
def first : List Nat := [790,8876,14424,6577,5858,9669,3851,12613,14358,4524,911,1715,11363,3673]
def second : List Nat := [12566,10796,13528,7473,4834,2501,1931,11787,1686,10285,10803,4437,2018,6520]
def sites := List.range 14
def wt (n : Nat) := (sites.filter n.testBit).length
def hostOK (r : List Nat) := sites.all fun x =>
  !(r.get! x).testBit x && sites.all fun y => x == y ||
    ((r.get! x).testBit y != (r.get! y).testBit x && (r.get! x &&& r.get! y &&& 127) != 0)
def cut (r : List Nat) := (List.range 7).foldl (fun k x => k + wt (r.get! x &&& 16256)) 0
def valid (r : List Nat) (z : Nat) := sites.all fun x =>
  z.testBit x || 2 * wt (r.get! x &&& z) ≥ wt z
def smalls (k : Nat) := (List.range 128).filter (fun z => wt z == k)
def fails (r : List Nat) (n : Nat) := [2,3].all fun j => (List.range (n+1)).all fun b =>
  (smalls b).all fun e => (smalls (2*j-b)).all fun p => !(valid r (p + 128*e))
theorem hypotheses : hostOK first = true ∧ cut first = 24 ∧
    hostOK second = true ∧ cut second = 24 := by decide
theorem first_minimum : fails first 1 = true ∧ wt 4613 = 4 ∧ wt (4613/128) = 2 ∧
    valid first 4613 = true := by decide
theorem second_minimum : fails second 2 = true ∧ wt 948 = 6 ∧ wt (948/128) = 3 ∧
    valid second 948 = true := by decide
theorem no_quartet : (List.range 5).all (fun b =>
    (smalls b).all fun e => (smalls (4-b)).all fun p => !(valid second (p+128*e))) = true := by decide
def firstCore := [0,1,2,4,8,12]
def nextCore := [0,1,3,4,8,12]
def legalCore (h : List Nat) := h.length == 6 && decide h.Nodup && h.all (· < 14) &&
  (List.range 5).all fun i =>
    ((second.get! (h.get! i)).testBit (h.get! (i+1))) == (i < 3)
def remaining (h : List Nat) := sites.filter fun x => !(h.contains x) &&
    (second.get! (h.get! 0)).testBit x
theorem two_leaf_exchange : legalCore firstCore = true ∧ legalCore nextCore = true ∧
    firstCore.set 2 3 = nextCore ∧ remaining firstCore = [13] ∧
    remaining nextCore = [2,13] := by decide
set_option linter.hashCommand false
#print axioms no_quartet
#print axioms two_leaf_exchange
#print axioms hypotheses
#print axioms first_minimum
#print axioms second_minimum
end SumnerLocal.Round102.Sharp
