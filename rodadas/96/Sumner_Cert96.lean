import Sumner_Cert95
namespace SumnerLocal.Round96.Cert
open SumnerLocal.Round95.Cert
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def modified : Rows := [246486, 182236, 247800, 116721, 1851232, 1849539, 1851264, 1851152, 4398044674593, 4398046247968, 4398044674337, 1953807, 2088975, 509967, 4398046347504, 4398046445808, 4398046380274, 4398046267640, 4398044940047, 4398045472015, 4398044685583, 4290787583, 8581560575, 17163106559, 34326198527, 68652382463, 137304750335, 274609486079, 549218957567, 1098437900543, 2196875786495, 4393751558399, 4389458688255, 4380872947967, 4363701467391, 4329358506239, 4260672583935, 4123300739327, 3848557050111, 3299069671679, 2200094914815, 2145401087]
theorem start : core modified initial = true ∧ signature modified initial = (5,5,9) := by decide
private def layer96 : List (List Nat) := [[6, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [7, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [11, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 4, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 6, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 7, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 11, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 16, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 12, 3, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 3, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 8, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 21, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 22, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 23, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 24, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 25, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 26, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 27, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 28, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 29, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 30, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 31, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 32, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 33, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 34, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 35, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 36, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 37, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 38, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 39, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 40, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 41, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 14, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 15, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 16, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 8], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 15], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 16]]
private theorem first : children modified initial = layer96 := by decide
private theorem check0 : blocked modified [6, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1 : blocked modified [7, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check2 : blocked modified [11, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check3 : blocked modified [13, 4, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check4 : blocked modified [13, 6, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check5 : blocked modified [13, 7, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check6 : blocked modified [13, 5, 18, 11, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check7 : blocked modified [13, 5, 18, 16, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check8 : blocked modified [13, 5, 18, 12, 3, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check9 : blocked modified [13, 5, 18, 12, 1, 19, 3, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check10 : blocked modified [13, 5, 18, 12, 1, 19, 8, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check11 : blocked modified [13, 5, 18, 12, 1, 19, 21, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check12 : blocked modified [13, 5, 18, 12, 1, 19, 22, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check13 : blocked modified [13, 5, 18, 12, 1, 19, 23, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check14 : blocked modified [13, 5, 18, 12, 1, 19, 24, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check15 : blocked modified [13, 5, 18, 12, 1, 19, 25, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16 : blocked modified [13, 5, 18, 12, 1, 19, 26, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check17 : blocked modified [13, 5, 18, 12, 1, 19, 27, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check18 : blocked modified [13, 5, 18, 12, 1, 19, 28, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check19 : blocked modified [13, 5, 18, 12, 1, 19, 29, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check20 : blocked modified [13, 5, 18, 12, 1, 19, 30, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check21 : blocked modified [13, 5, 18, 12, 1, 19, 31, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check22 : blocked modified [13, 5, 18, 12, 1, 19, 32, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check23 : blocked modified [13, 5, 18, 12, 1, 19, 33, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check24 : blocked modified [13, 5, 18, 12, 1, 19, 34, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check25 : blocked modified [13, 5, 18, 12, 1, 19, 35, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check26 : blocked modified [13, 5, 18, 12, 1, 19, 36, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check27 : blocked modified [13, 5, 18, 12, 1, 19, 37, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check28 : blocked modified [13, 5, 18, 12, 1, 19, 38, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check29 : blocked modified [13, 5, 18, 12, 1, 19, 39, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check30 : blocked modified [13, 5, 18, 12, 1, 19, 40, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check31 : blocked modified [13, 5, 18, 12, 1, 19, 41, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check32 : blocked modified [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 14, 9] 1 = true := by decide
private theorem check33 : blocked modified [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 15, 9] 1 = true := by decide
private theorem check34 : blocked modified [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 16, 9] 1 = true := by decide
private theorem check35 : blocked modified [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 8] 1 = true := by decide
private theorem check36 : blocked modified [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 15] 1 = true := by decide
private theorem check37 : blocked modified [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 16] 1 = true := by decide
theorem blocked_two : blocked modified initial 2 = true := by
  change (!(full modified initial) && (children modified initial).all _) = true
  rw [first]
  have h : full modified initial = false := by decide
  simp only [h, Bool.not_false, Bool.true_and, layer96, List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35, check36, check37, Bool.and_self]
theorem repair_three :
  let h0 := initial.set 0 6
  let h1 := h0.set 1 14
  let h2 := h1.set 0 15
  core modified h0 = true ∧ core modified h1 = true ∧ complete modified h2 [5, 16, 21, 22, 23] [3, 4, 6, 7, 8] = true := by decide
def uniform (r : Rows) (outgoing : Bool) (z : List Nat) (j : Nat) :=
  z.length == 2*j && decide z.Nodup && z.all (· < 42) &&
  sites.all (fun x => z.contains x || decide (j ≤ (z.filter
    (fun y => if outgoing then arc r x y else arc r y x)).length))
theorem ten_both : uniform modified true [0,1,4,5,8,10,11,15,18,19] 5 = true ∧
    uniform modified false [1,2,4,5,8,10,12,14,17,18] 5 = true := by decide
def family := [1,2].all fun a => [4,6,7].all fun b => [14,15,16].all fun c =>
  [19,20].all fun d => uniform host true [5,8,13,18,a,b,c,d] 4
theorem all_36 : family = true := by decide
set_option linter.hashCommand false
#print axioms start
#print axioms blocked_two
#print axioms repair_three
#print axioms ten_both
#print axioms all_36
end SumnerLocal.Round96.Cert
