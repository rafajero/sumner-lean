import Mathlib.Data.List.Basic

namespace SumnerLocal.Round95.Cert
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
abbrev Rows := List Nat
def host : Rows := [246518, 247772, 247800, 116721, 1851232, 1849538, 1851264, 1851152, 4398044674593, 4398046247968, 4398044674337, 1953807, 2088975, 509967, 4398046347504, 4398046445808, 4398046380272, 4398046267640, 4398044940047, 4398045472015, 4398044685583, 4290787583, 8581560575, 17163106559, 34326198527, 68652382463, 137304750335, 274609486079, 549218957567, 1098437900543, 2196875786495, 4393751558399, 4389458688255, 4380872947967, 4363701467391, 4329358506239, 4260672583935, 4123300739327, 3848557050111, 3299069671679, 2200094914815, 2145401087]
def initial := [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9]
def sites := List.range 42
def arc (R : Rows) (x y : Nat) := (R.get! x).testBit y
def core (R : Rows) (h : List Nat) : Bool :=
  h.length == 12 && decide h.Nodup && h.all (· < 42) &&
  (List.range 11).all (fun i => if i%2==0 then arc R (h.get! (i+1)) (h.get! i)
                                else arc R (h.get! i) (h.get! (i+1)))
def allBits : Nat := 2^42-1
def incoming (R : Rows) (x : Nat) := allBits ^^^ (R.get! x) ^^^ (2^x)
def free (h : List Nat) := allBits ^^^ h.foldl (fun m x => m ||| (2^x)) 0
def pop (m : Nat) := ((List.range 42).filter (fun x => m.testBit x)).length
def signature (R : Rows) (h : List Nat) : Nat × Nat × Nat := Id.run do
  let f := free h
  let a := f &&& R.get! (h.get! 0)
  let b := f &&& incoming R (h.get! 11)
  return (pop a,pop b,pop (a ||| b))
def full (R : Rows) (h : List Nat) : Bool := Id.run do
  let (a,b,u) := signature R h
  return 5≤a && 5≤b && 10≤u
def dest (R : Rows) (h : List Nat) (i : Nat) : List Nat := Id.run do
  let adj := if i%2==0 then R.get! else incoming R
  let left := if i==0 then allBits else adj (h.get! (i-1))
  let right := if i==11 then allBits else adj (h.get! (i+1))
  let mask := free h &&& left &&& right
  return sites.filter (fun w => mask.testBit w)
def children (R : Rows) (h : List Nat) :=
  (List.range 12).bind (fun i => (dest R h i).map (fun w => h.set i w))
def blocked (R : Rows) (h : List Nat) : Nat → Bool
  | 0 => !(full R h)
  | d+1 => !(full R h) && (children R h).all (fun g => blocked R g d)
def complete (R : Rows) (h a b : List Nat) : Bool :=
  core R h && a.length==5 && b.length==5 && decide (h++a++b).Nodup &&
  a.all (fun w => w<42 && arc R (h.get! 0) w) &&
  b.all (fun w => w<42 && arc R w (h.get! 11))
theorem start : core host initial = true ∧ signature host initial = (5,5,9) := by decide
private def layer : List (List Nat) := [[6, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [7, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [11, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 4, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 6, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 7, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 11, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 12, 3, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 3, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 8, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 21, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 22, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 23, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 24, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 25, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 26, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 27, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 28, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 29, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 30, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 31, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 32, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 33, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 34, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 35, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 36, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 37, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 38, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 39, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 40, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 41, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 14, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 15, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 16, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 8], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 15], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 16]]
private theorem first_layer : children host initial = layer := by decide
private theorem check_0 : blocked host [6, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_1 : blocked host [7, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_2 : blocked host [11, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_3 : blocked host [13, 4, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_4 : blocked host [13, 6, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_5 : blocked host [13, 7, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_6 : blocked host [13, 5, 18, 11, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_7 : blocked host [13, 5, 18, 12, 3, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_8 : blocked host [13, 5, 18, 12, 1, 19, 3, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_9 : blocked host [13, 5, 18, 12, 1, 19, 8, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_10 : blocked host [13, 5, 18, 12, 1, 19, 21, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_11 : blocked host [13, 5, 18, 12, 1, 19, 22, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_12 : blocked host [13, 5, 18, 12, 1, 19, 23, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_13 : blocked host [13, 5, 18, 12, 1, 19, 24, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_14 : blocked host [13, 5, 18, 12, 1, 19, 25, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_15 : blocked host [13, 5, 18, 12, 1, 19, 26, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_16 : blocked host [13, 5, 18, 12, 1, 19, 27, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_17 : blocked host [13, 5, 18, 12, 1, 19, 28, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_18 : blocked host [13, 5, 18, 12, 1, 19, 29, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_19 : blocked host [13, 5, 18, 12, 1, 19, 30, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_20 : blocked host [13, 5, 18, 12, 1, 19, 31, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_21 : blocked host [13, 5, 18, 12, 1, 19, 32, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_22 : blocked host [13, 5, 18, 12, 1, 19, 33, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_23 : blocked host [13, 5, 18, 12, 1, 19, 34, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_24 : blocked host [13, 5, 18, 12, 1, 19, 35, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_25 : blocked host [13, 5, 18, 12, 1, 19, 36, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_26 : blocked host [13, 5, 18, 12, 1, 19, 37, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_27 : blocked host [13, 5, 18, 12, 1, 19, 38, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_28 : blocked host [13, 5, 18, 12, 1, 19, 39, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_29 : blocked host [13, 5, 18, 12, 1, 19, 40, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_30 : blocked host [13, 5, 18, 12, 1, 19, 41, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check_31 : blocked host [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 14, 9] 1 = true := by decide
private theorem check_32 : blocked host [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 15, 9] 1 = true := by decide
private theorem check_33 : blocked host [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 16, 9] 1 = true := by decide
private theorem check_34 : blocked host [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 8] 1 = true := by decide
private theorem check_35 : blocked host [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 15] 1 = true := by decide
private theorem check_36 : blocked host [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 16] 1 = true := by decide
theorem deep_block : blocked host initial 2 = true := by
  change (!(full host initial) && (children host initial).all _) = true
  rw [first_layer]
  have start : full host initial = false := by decide
  simp only [start, Bool.not_false, Bool.true_and, layer, List.all_cons, List.all_nil, check_0, check_1, check_2, check_3, check_4, check_5, check_6, check_7, check_8, check_9, check_10, check_11, check_12, check_13, check_14, check_15, check_16, check_17, check_18, check_19, check_20, check_21, check_22, check_23, check_24, check_25, check_26, check_27, check_28, check_29, check_30, check_31, check_32, check_33, check_34, check_35, check_36, Bool.and_self]
theorem deep_repair :
    let a := initial.set 0 6
    let b := a.set 1 14
    core host a = true ∧ core host b = true ∧
    complete host (b.set 0 15) [5,16,21,22,23] [3,4,6,7,8] = true := by decide
def reserve (z : List Nat) (j : Nat) := z.length == 2*j && decide z.Nodup && z.all (· < 42) &&
  sites.all (fun x => z.contains x || decide (j ≤ (z.filter (arc host x)).length))
theorem large_reserves : reserve [0,2,6,8,11,16,19,20] 4 = true ∧
    reserve [0,1,2,5,7,8,11,16,19,20] 5 = true := by decide
/-- R94 tournament before the reversal 1 → 5. -/
def before : Rows := [246518, 247804, 247800, 116721, 1851232, 1849536, 1851264, 1851152, 4398044674593, 4398046247968, 4398044674337, 1953807, 2088975, 509967, 4398046347504, 4398046445808, 4398046380272, 4398046267640, 4398044940047, 4398045472015, 4398044685583, 4290787583, 8581560575, 17163106559, 34326198527, 68652382463, 137304750335, 274609486079, 549218957567, 1098437900543, 2196875786495, 4393751558399, 4389458688255, 4380872947967, 4363701467391, 4329358506239, 4260672583935, 4123300739327, 3848557050111, 3299069671679, 2200094914815, 2145401087]
def hallRows (R : Rows) (f a b : Nat) : List Nat :=
  let l := f &&& R.get! a
  let r := f &&& incoming R b
  [l,r,l ||| r]
/-- Record both arc-compatible destinations and all six Hall rows exactly. -/
def viableRecords (R : Rows) := ((List.range 10).map (·+1)).bind fun i =>
  [0,11].filterMap fun j =>
    let t := initial.get! i
    let p := initial.get! j
    let g := initial.set j t
    let rows := hallRows R (free initial ||| 2^t) (initial.get! 0) (initial.get! 11) ++
      hallRows R (free initial ||| 2^p) (g.get! 0) (g.get! 11)
    let c := (dest R initial i).filter fun w => (dest R (initial.set i w) j).contains t
    if !c.isEmpty && (rows.zip [4,4,9,5,5,10]).all (fun e => decide (e.2 ≤ pop e.1))
      then some (i,j,c,rows) else none
theorem identical_viable_chains :
    viableRecords before = viableRecords host ∧ (viableRecords host).length = 2 := by decide
set_option linter.hashCommand false
#print axioms identical_viable_chains
#print axioms start
#print axioms deep_block
#print axioms deep_repair
#print axioms large_reserves
end SumnerLocal.Round95.Cert
