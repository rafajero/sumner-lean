import Sumner_Cert95
namespace SumnerLocal.Round97
open SumnerLocal.Round95.Cert
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def first : Rows := [246486, 182236, 247800, 116721, 1851232, 1849539, 1851264, 1851152, 4398044674593, 4398046247968, 4398044674337, 1953807, 2088975, 509967, 4398046347504, 4398046445808, 4398046380274, 4398046267640, 4398044940047, 4398045472015, 4398044685583, 4290787583, 8581560575, 17163106559, 34326198527, 68652382463, 137304750335, 274609486079, 549218957567, 1098437900543, 2196875786495, 4393751558399, 4389458688255, 4380872947967, 4363701467391, 4329358506239, 4260672583935, 4123300739327, 3848557050111, 3299069671679, 2200094914815, 2145401087]
def second : Rows := [246486, 247772, 247800, 116721, 1851232, 1849539, 1851264, 1851152, 4398044674593, 4398046247968, 4398044674337, 1953807, 2088975, 509967, 4398046281968, 4398046445808, 4398046396656, 4398046267640, 4398044940047, 4398045472015, 4398044685583, 4290787583, 8581560575, 17163106559, 34326198527, 68652382463, 137304750335, 274609486079, 549218957567, 1098437900543, 2196875786495, 4393751558399, 4389458688255, 4380872947967, 4363701467391, 4329358506239, 4260672583935, 4123300739327, 3848557050111, 3299069671679, 2200094914815, 2145401087]
def turn (r : Rows) (e : Nat × Nat) : Rows :=
  (r.set e.1 ((r.get! e.1) ^^^ 2^e.2)).set e.2 ((r.get! e.2) ^^^ 2^e.1)
def uniform (r : Rows) (incoming : Bool) (z : List Nat) (k : Nat) :=
  decide z.Nodup && z.all (· < 42) && z.length == 2*k &&
    sites.all (fun x => z.contains x || decide (k ≤ (z.filter
      (fun y => if incoming then arc r y x else arc r x y)).length))
def quartet := [2,5,9,20]
def defects (r : Rows) := sites.filter (fun x => !(quartet.contains x) &&
    decide ((quartet.filter (fun y => arc r y x)).length < 2))
theorem one_defect : [first,second].all (fun r => defects r == [4] &&
    quartet.filter (fun y => arc r y 4) == [2] &&
    uniform (turn r (4,5)) true quartet 2) = true := by decide
def triples : List (List (Nat × Nat)) := [[(2, 5), (4, 5), (0, 18)], [(4, 5), (1, 8), (0, 12)], [(4, 5), (1, 8), (11, 17)], [(4, 5), (0, 12), (0, 18)], [(4, 5), (0, 12), (8, 18)], [(4, 5), (0, 12), (11, 19)], [(4, 5), (0, 12), (12, 19)], [(4, 5), (0, 12), (18, 19)], [(4, 5), (0, 12), (11, 20)], [(4, 5), (0, 12), (12, 20)], [(4, 5), (0, 13), (0, 18)], [(4, 5), (1, 13), (0, 18)], [(4, 5), (11, 17), (0, 18)], [(4, 5), (11, 17), (8, 18)], [(4, 5), (11, 17), (11, 19)], [(4, 5), (11, 17), (18, 19)], [(4, 5), (11, 17), (11, 20)], [(4, 5), (0, 18), (17, 18)], [(4, 5), (12, 19), (12, 20)]]
theorem replacement : triples.length = 19 ∧ triples.all (fun es =>
    uniform (es.foldl turn first) true quartet 2) = true ∧
    uniform ([(4,5),(0,18)].foldl turn second) true quartet 2 = true := by decide
theorem pair_repair : ((List.range 21).all fun i =>
    let g := i+21
    let r := turn (turn first (0,18)) (5,g)
    let h := initial.set 0 g
    core r initial && (signature r initial == (5,5,9)) && core r h && full r h) = true := by decide
theorem incoming_six : ([4,7].all fun a => [14,15,16].all fun b =>
    uniform first true [1,2,5,8,10,12,17,18,a,b] 5) = true := by decide
theorem twelve_representatives : ([2,3].all fun a => [14,15].all fun b =>
    [[4,6],[4,7],[6,7]].all fun pair =>
    uniform first false ([0,8,13,19,20,21,a,b] ++ pair) 5) = true := by decide
set_option linter.hashCommand false
#print axioms one_defect
#print axioms replacement
#print axioms pair_repair
#print axioms incoming_six
#print axioms twelve_representatives
end SumnerLocal.Round97
