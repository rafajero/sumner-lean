import Sumner_ForkSavingsGroup0
import Sumner_ForkSavingsGroup1
import Sumner_ForkSavingsGroup2
import Sumner_ForkSavingsGroup3
import Sumner_ForkSavingsGroup4
import Sumner_ForkSavingsGroup5
import Sumner_ForkSavingsGroup6

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavings
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def catalogue : List Site := [ForkSavingsGroup0.site000, ForkSavingsGroup0.site001, ForkSavingsGroup0.site002, ForkSavingsGroup0.site003, ForkSavingsGroup0.site004, ForkSavingsGroup0.site005, ForkSavingsGroup0.site006, ForkSavingsGroup0.site007, ForkSavingsGroup0.site008, ForkSavingsGroup0.site009, ForkSavingsGroup0.site010, ForkSavingsGroup0.site011, ForkSavingsGroup0.site012, ForkSavingsGroup0.site013, ForkSavingsGroup0.site014, ForkSavingsGroup0.site015, ForkSavingsGroup0.site016, ForkSavingsGroup0.site017, ForkSavingsGroup1.site018, ForkSavingsGroup1.site019, ForkSavingsGroup1.site020, ForkSavingsGroup1.site021, ForkSavingsGroup1.site022, ForkSavingsGroup1.site023, ForkSavingsGroup1.site024, ForkSavingsGroup1.site025, ForkSavingsGroup1.site026, ForkSavingsGroup1.site027, ForkSavingsGroup1.site028, ForkSavingsGroup1.site029, ForkSavingsGroup1.site030, ForkSavingsGroup1.site031, ForkSavingsGroup1.site032, ForkSavingsGroup1.site033, ForkSavingsGroup1.site034, ForkSavingsGroup1.site035, ForkSavingsGroup2.site036, ForkSavingsGroup2.site037, ForkSavingsGroup2.site038, ForkSavingsGroup2.site039, ForkSavingsGroup2.site040, ForkSavingsGroup2.site041, ForkSavingsGroup2.site042, ForkSavingsGroup2.site043, ForkSavingsGroup2.site044, ForkSavingsGroup2.site045, ForkSavingsGroup2.site046, ForkSavingsGroup2.site047, ForkSavingsGroup2.site048, ForkSavingsGroup2.site049, ForkSavingsGroup2.site050, ForkSavingsGroup2.site051, ForkSavingsGroup2.site052, ForkSavingsGroup2.site053, ForkSavingsGroup3.site054, ForkSavingsGroup3.site055, ForkSavingsGroup3.site056, ForkSavingsGroup3.site057, ForkSavingsGroup3.site058, ForkSavingsGroup3.site059, ForkSavingsGroup3.site060, ForkSavingsGroup3.site061, ForkSavingsGroup3.site062, ForkSavingsGroup3.site063, ForkSavingsGroup3.site064, ForkSavingsGroup3.site065, ForkSavingsGroup3.site066, ForkSavingsGroup3.site067, ForkSavingsGroup3.site068, ForkSavingsGroup3.site069, ForkSavingsGroup3.site070, ForkSavingsGroup3.site071, ForkSavingsGroup4.site072, ForkSavingsGroup4.site073, ForkSavingsGroup4.site074, ForkSavingsGroup4.site075, ForkSavingsGroup4.site076, ForkSavingsGroup4.site077, ForkSavingsGroup4.site078, ForkSavingsGroup4.site079, ForkSavingsGroup4.site080, ForkSavingsGroup4.site081, ForkSavingsGroup4.site082, ForkSavingsGroup4.site083, ForkSavingsGroup4.site084, ForkSavingsGroup4.site085, ForkSavingsGroup4.site086, ForkSavingsGroup4.site087, ForkSavingsGroup4.site088, ForkSavingsGroup4.site089, ForkSavingsGroup5.site090, ForkSavingsGroup5.site091, ForkSavingsGroup5.site092, ForkSavingsGroup5.site093, ForkSavingsGroup5.site094, ForkSavingsGroup5.site095, ForkSavingsGroup5.site096, ForkSavingsGroup5.site097, ForkSavingsGroup5.site098, ForkSavingsGroup5.site099, ForkSavingsGroup5.site100, ForkSavingsGroup5.site101, ForkSavingsGroup5.site102, ForkSavingsGroup5.site103, ForkSavingsGroup5.site104, ForkSavingsGroup5.site105, ForkSavingsGroup5.site106, ForkSavingsGroup5.site107, ForkSavingsGroup6.site108, ForkSavingsGroup6.site109, ForkSavingsGroup6.site110, ForkSavingsGroup6.site111, ForkSavingsGroup6.site112, ForkSavingsGroup6.site113, ForkSavingsGroup6.site114, ForkSavingsGroup6.site115, ForkSavingsGroup6.site116, ForkSavingsGroup6.site117, ForkSavingsGroup6.site118, ForkSavingsGroup6.site119, ForkSavingsGroup6.site120]

theorem all_121_two (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ)
    (enough : (catalogue.get i).first ≤ t) :
    Universal (Labelled (edge (catalogue.get i).base) (catalogue.get i).pivot
      (catalogue.get i).outgoing (catalogue.get i).leaves q s t) (28+2*t) :=
  (catalogue.get i).saveTwo q s t enough

theorem all_121_four (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ)
    (enough : (catalogue.get i).improved ≤ t) :
    Universal (Labelled (edge (catalogue.get i).base) (catalogue.get i).pivot
      (catalogue.get i).outgoing (catalogue.get i).leaves q s t) (26+2*t) :=
  (catalogue.get i).saveFour q s t enough

theorem maximum_threshold (i : Fin 121) : (catalogue.get i).improved ≤ 10 := by
  have all : ∀ j : Fin 121,(catalogue.get j).improved ≤ 10 := by decide
  exact all i

theorem uniform (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) (enough : 10 ≤ t) :
    Universal (Labelled (edge (catalogue.get i).base) (catalogue.get i).pivot
      (catalogue.get i).outgoing (catalogue.get i).leaves q s t) (26+2*t) :=
  all_121_four i q s t ((maximum_threshold i).trans enough)

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavings
