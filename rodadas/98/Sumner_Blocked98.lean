import Sumner_Cert97
namespace SumnerLocal.Round98.Block
open SumnerLocal.Round95.Cert
open SumnerLocal.Round97
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
private def host1 : Rows := [508630, 2148316, 247800, 116721, 1851232, 1849539, 1851264, 1851152, 4398044674593, 4398046247968, 4398044674337, 1953807, 2088975, 509967, 4398046347504, 4398046445808, 4398046380274, 4398046267642, 4398044940046, 4398045472015, 4398044685583, 4290787581, 8581560575, 17163106559, 34326198527, 68652382463, 137304750335, 274609486079, 549218957567, 1098437900543, 2196875786495, 4393751558399, 4389458688255, 4380872947967, 4363701467391, 4329358506239, 4260672583935, 4123300739327, 3848557050111, 3299069671679, 2200094914815, 2145401087]
private theorem source1 : [( 1,17),(18,0),(21,1)].foldl turn SumnerLocal.Round97.first = host1 := by decide
private def layer1 : List (List Nat) := [[6, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [7, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [11, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 4, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 6, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 7, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 11, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 16, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 12, 3, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 3, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 8, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 21, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 22, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 23, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 24, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 25, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 26, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 27, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 28, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 29, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 30, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 31, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 32, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 33, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 34, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 35, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 36, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 37, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 38, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 39, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 40, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 41, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 14, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 15, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 16, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 8], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 15], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 16]]
private theorem children1 : children host1 initial = layer1 := by decide
private theorem check1_0 : blocked host1 [6, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_1 : blocked host1 [7, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_2 : blocked host1 [11, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_3 : blocked host1 [13, 4, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_4 : blocked host1 [13, 6, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_5 : blocked host1 [13, 7, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_6 : blocked host1 [13, 5, 18, 11, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_7 : blocked host1 [13, 5, 18, 16, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_8 : blocked host1 [13, 5, 18, 12, 3, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_9 : blocked host1 [13, 5, 18, 12, 1, 19, 3, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_10 : blocked host1 [13, 5, 18, 12, 1, 19, 8, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_11 : blocked host1 [13, 5, 18, 12, 1, 19, 21, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_12 : blocked host1 [13, 5, 18, 12, 1, 19, 22, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_13 : blocked host1 [13, 5, 18, 12, 1, 19, 23, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_14 : blocked host1 [13, 5, 18, 12, 1, 19, 24, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_15 : blocked host1 [13, 5, 18, 12, 1, 19, 25, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_16 : blocked host1 [13, 5, 18, 12, 1, 19, 26, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_17 : blocked host1 [13, 5, 18, 12, 1, 19, 27, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_18 : blocked host1 [13, 5, 18, 12, 1, 19, 28, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_19 : blocked host1 [13, 5, 18, 12, 1, 19, 29, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_20 : blocked host1 [13, 5, 18, 12, 1, 19, 30, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_21 : blocked host1 [13, 5, 18, 12, 1, 19, 31, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_22 : blocked host1 [13, 5, 18, 12, 1, 19, 32, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_23 : blocked host1 [13, 5, 18, 12, 1, 19, 33, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_24 : blocked host1 [13, 5, 18, 12, 1, 19, 34, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_25 : blocked host1 [13, 5, 18, 12, 1, 19, 35, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_26 : blocked host1 [13, 5, 18, 12, 1, 19, 36, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_27 : blocked host1 [13, 5, 18, 12, 1, 19, 37, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_28 : blocked host1 [13, 5, 18, 12, 1, 19, 38, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_29 : blocked host1 [13, 5, 18, 12, 1, 19, 39, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_30 : blocked host1 [13, 5, 18, 12, 1, 19, 40, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_31 : blocked host1 [13, 5, 18, 12, 1, 19, 41, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check1_32 : blocked host1 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 14, 9] 1 = true := by decide
private theorem check1_33 : blocked host1 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 15, 9] 1 = true := by decide
private theorem check1_34 : blocked host1 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 16, 9] 1 = true := by decide
private theorem check1_35 : blocked host1 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 8] 1 = true := by decide
private theorem check1_36 : blocked host1 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 15] 1 = true := by decide
private theorem check1_37 : blocked host1 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 16] 1 = true := by decide
theorem blocked_1 : blocked ([( 1,17),(18,0),(21,1)].foldl turn SumnerLocal.Round97.first) initial 2 = true := by
  rw [source1]
  change (!(full host1 initial) && (children host1 initial).all _) = true
  rw [children1]
  have hf : full host1 initial = false := by decide
  simp only [hf, Bool.not_false, Bool.true_and, layer1, List.all_cons, List.all_nil, check1_0, check1_1, check1_2, check1_3, check1_4, check1_5, check1_6, check1_7, check1_8, check1_9, check1_10, check1_11, check1_12, check1_13, check1_14, check1_15, check1_16, check1_17, check1_18, check1_19, check1_20, check1_21, check1_22, check1_23, check1_24, check1_25, check1_26, check1_27, check1_28, check1_29, check1_30, check1_31, check1_32, check1_33, check1_34, check1_35, check1_36, check1_37, Bool.and_self]
private def host16 : Rows := [508630, 2279388, 247800, 116721, 1851232, 1849539, 1851264, 1851152, 4398044674593, 4398046247968, 4398044674337, 1953807, 2088975, 509967, 4398046347504, 4398046445808, 4398046249202, 4398046333176, 4398044940046, 4398045472015, 4398044685583, 4290787581, 8581560575, 17163106559, 34326198527, 68652382463, 137304750335, 274609486079, 549218957567, 1098437900543, 2196875786495, 4393751558399, 4389458688255, 4380872947967, 4363701467391, 4329358506239, 4260672583935, 4123300739327, 3848557050111, 3299069671679, 2200094914815, 2145401087]
private theorem source16 : [( 16,17),(18,0),(21,1)].foldl turn SumnerLocal.Round97.first = host16 := by decide
private def layer16 : List (List Nat) := [[6, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [7, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [11, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 4, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 6, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 7, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 11, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 16, 1, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 12, 3, 19, 10, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 3, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 8, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 21, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 22, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 23, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 24, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 25, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 26, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 27, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 28, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 29, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 30, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 31, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 32, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 33, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 34, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 35, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 36, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 37, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 38, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 39, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 40, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 41, 20, 2, 0, 17, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 14, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 15, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 16, 9], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 8], [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 15]]
private theorem children16 : children host16 initial = layer16 := by decide
private theorem check16_0 : blocked host16 [6, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_1 : blocked host16 [7, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_2 : blocked host16 [11, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_3 : blocked host16 [13, 4, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_4 : blocked host16 [13, 6, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_5 : blocked host16 [13, 7, 18, 12, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_6 : blocked host16 [13, 5, 18, 11, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_7 : blocked host16 [13, 5, 18, 16, 1, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_8 : blocked host16 [13, 5, 18, 12, 3, 19, 10, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_9 : blocked host16 [13, 5, 18, 12, 1, 19, 3, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_10 : blocked host16 [13, 5, 18, 12, 1, 19, 8, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_11 : blocked host16 [13, 5, 18, 12, 1, 19, 21, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_12 : blocked host16 [13, 5, 18, 12, 1, 19, 22, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_13 : blocked host16 [13, 5, 18, 12, 1, 19, 23, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_14 : blocked host16 [13, 5, 18, 12, 1, 19, 24, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_15 : blocked host16 [13, 5, 18, 12, 1, 19, 25, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_16 : blocked host16 [13, 5, 18, 12, 1, 19, 26, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_17 : blocked host16 [13, 5, 18, 12, 1, 19, 27, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_18 : blocked host16 [13, 5, 18, 12, 1, 19, 28, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_19 : blocked host16 [13, 5, 18, 12, 1, 19, 29, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_20 : blocked host16 [13, 5, 18, 12, 1, 19, 30, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_21 : blocked host16 [13, 5, 18, 12, 1, 19, 31, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_22 : blocked host16 [13, 5, 18, 12, 1, 19, 32, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_23 : blocked host16 [13, 5, 18, 12, 1, 19, 33, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_24 : blocked host16 [13, 5, 18, 12, 1, 19, 34, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_25 : blocked host16 [13, 5, 18, 12, 1, 19, 35, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_26 : blocked host16 [13, 5, 18, 12, 1, 19, 36, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_27 : blocked host16 [13, 5, 18, 12, 1, 19, 37, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_28 : blocked host16 [13, 5, 18, 12, 1, 19, 38, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_29 : blocked host16 [13, 5, 18, 12, 1, 19, 39, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_30 : blocked host16 [13, 5, 18, 12, 1, 19, 40, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_31 : blocked host16 [13, 5, 18, 12, 1, 19, 41, 20, 2, 0, 17, 9] 1 = true := by decide
private theorem check16_32 : blocked host16 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 14, 9] 1 = true := by decide
private theorem check16_33 : blocked host16 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 15, 9] 1 = true := by decide
private theorem check16_34 : blocked host16 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 16, 9] 1 = true := by decide
private theorem check16_35 : blocked host16 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 8] 1 = true := by decide
private theorem check16_36 : blocked host16 [13, 5, 18, 12, 1, 19, 10, 20, 2, 0, 17, 15] 1 = true := by decide
theorem blocked_16 : blocked ([( 16,17),(18,0),(21,1)].foldl turn SumnerLocal.Round97.first) initial 2 = true := by
  rw [source16]
  change (!(full host16 initial) && (children host16 initial).all _) = true
  rw [children16]
  have hf : full host16 initial = false := by decide
  simp only [hf, Bool.not_false, Bool.true_and, layer16, List.all_cons, List.all_nil, check16_0, check16_1, check16_2, check16_3, check16_4, check16_5, check16_6, check16_7, check16_8, check16_9, check16_10, check16_11, check16_12, check16_13, check16_14, check16_15, check16_16, check16_17, check16_18, check16_19, check16_20, check16_21, check16_22, check16_23, check16_24, check16_25, check16_26, check16_27, check16_28, check16_29, check16_30, check16_31, check16_32, check16_33, check16_34, check16_35, check16_36, Bool.and_self]
set_option linter.hashCommand false
#print axioms blocked_1
#print axioms blocked_16
end SumnerLocal.Round98.Block
