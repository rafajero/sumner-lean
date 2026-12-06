import Sumner_Cert97
namespace SumnerLocal.Round101.Seven
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
def bits (n w : Nat) := (List.range w).filter n.testBit
def pop (n w : Nat) := (bits n w).length
def base : List Nat := [22, 44, 88, 49, 98, 69, 11]
def viable (z : Nat) := [4,6].contains (pop z 7) && (List.range 7).all fun x =>
  z.testBit x || 2 * pop ((base.get! x) &&& z) 7 ≥ pop z 7
def cand : List Nat := [23, 29, 39, 46, 57, 58, 63, 75, 78, 83, 92, 95, 101, 105, 111, 114, 116, 119, 123, 125, 126]
def types : List Nat := [11, 15, 22, 23, 27, 30, 31, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 59, 60, 61, 62, 63, 69, 71, 75, 77, 79, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 101, 102, 103, 106, 107, 108, 109, 110, 111, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def hit (s : Nat) := base.all (fun r => r &&& s != 0)
def killed (s : Nat) := ((List.range cand.length).filter fun i =>
  let z := cand.get! i
  2 * pop (s &&& z) 7 < pop z 7).foldl (fun m i => m ||| 2^i) 0
def damage : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1807360, 0, 0, 0, 98304, 0, 0, 0, 0, 0, 0, 815248, 8192, 0, 0, 0, 69632, 0, 0, 12288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66560, 428673, 33280, 512, 0, 0, 1068424, 0, 1280, 0, 384, 8320, 0, 0, 256, 0, 0, 640, 0, 0, 0, 0, 0, 0, 0, 0, 1343608, 0, 48, 0, 0, 0, 65536, 0, 32800, 0, 0, 0, 0, 0, 0, 0, 40, 8208, 0, 151629, 12, 4100, 0, 4, 0, 0, 0, 0, 0, 527443, 1026, 0, 32, 18, 0, 0, 0, 3, 0, 513, 0, 0, 0, 0, 264, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0]
def triples : List Nat := [11, 22, 44, 49, 69, 88, 98]
def sixMask : Nat := 1984576
def packs : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65798, 262, 0, 8710, 0, 518, 0, 8198, 65542, 6, 0, 0, 0, 0, 0, 8482, 0, 290, 0, 0, 66082, 546, 0, 8226, 65570, 34, 0, 0, 0, 0, 0, 8450, 65794, 258, 0, 8706, 66050, 514, 0, 8194, 65538, 0, 0, 0, 0, 804, 0, 0, 0, 292, 0, 0, 0, 548, 73764, 8228, 65572, 36, 0, 0, 0, 772, 0, 0, 65796, 260, 0, 8708, 0, 516, 73732, 8196, 65540, 0, 0, 0, 0, 800, 0, 8480, 0, 288, 0, 0, 66080, 544, 73760, 8224, 65568, 0, 74496, 8960, 66304, 768, 73984, 8448, 65792, 0, 74240, 8704, 66048, 0, 73728, 0, 0, 0]
theorem tables : (List.range 128).filter viable = cand ∧
    (List.range 128).filter hit = types ∧
    types.filter (fun s => pop s 7 == 3) = triples ∧
    ((List.range cand.length).filter (fun i => pop (cand.get! i) 7 == 6)).foldl
      (fun m i => m ||| 2^i) 0 = sixMask := by decide
def correctRow (s : Nat) := damage.get! s == killed s &&
  3 ≤ pop s 7 && (pop s 7 == 3 || (damage.get! s &&& sixMask == 0)) &&
  (pop s 7 < 5 || damage.get! s == 0)
theorem table_values : types.all correctRow = true := by decide
def check (m : Nat) := Id.run do
  let chosen := (bits m 7).map triples.get!
  let used := chosen.foldl (fun k s => k ||| damage.get! s) 0
  if sixMask &&& used != sixMask then return true
  let w := packs.get! m
  return w < 2^21 && w &&& (sixMask ||| used) == 0 &&
    24 ≤ 4 * chosen.length + 3 * pop w 21 &&
    types.all (fun s => pop s 7 != 4 || !(chosen.all (fun t => s &&& t != 0)) ||
      pop (w &&& damage.get! s) 21 ≤ 1)
theorem lower_certificate : (List.range 128).all check = true := by decide
def extremal : List Nat := [69,22,44,15,51,99,89]
theorem sharp : extremal.all (fun s => types.contains s &&
    extremal.all (fun t => s &&& t != 0)) = true ∧
    extremal.foldl (fun a s => a + (7 - pop s 7)) 0 = 24 ∧
    extremal.foldl (fun m s => m ||| damage.get! s) 0 = 2^21-1 := by decide
set_option linter.hashCommand false
#print axioms tables
#print axioms table_values
#print axioms lower_certificate
#print axioms sharp
end SumnerLocal.Round101.Seven
