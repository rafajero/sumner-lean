import Sumner_SingleLayer09sites00
import Sumner_SingleLayer09sites01
import Sumner_SingleLayer09sites02
import Sumner_SingleLayer09sites03
import Sumner_SingleLayer09sites04
import Sumner_SingleLayer09sites05
import Sumner_SingleLayer09sites06
import Sumner_SingleLayer09sites07
import Sumner_SingleLayer09sites08
import Sumner_SingleLayer09sites09
import Sumner_SingleLayer09sites10
import Sumner_SingleLayer09sites11
import Sumner_SingleLayer09sites12
import Sumner_SingleLayer09sites13
import Sumner_SingleLayer09sites14
import Sumner_SingleLayer09sites15
import Sumner_SingleLayer09sites16
import Sumner_SingleLayer09sites17
import Sumner_SingleLayer09sites18
import Sumner_SingleLayer09sites19
import Sumner_SingleLayer09sites20
import Sumner_SingleLayer09sites21

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def catalog : List SingleCatalog.Site := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79, s80, s81, s82, s83, s84, s85, s86, s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s101, s102, s103, s104, s105, s106, s107, s108, s109, s110, s111, s112, s113, s114, s115, s116, s117, s118, s119, s120]

theorem pointwise (i : Fin 121) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (catalog.get i).G) (catalog.get i).p (catalog.get i).outgoing r t)
      (29+2*r+2*t+(catalog.get i).cost r t) := (catalog.get i).proved r t

theorem uniform (i : Fin 121) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (catalog.get i).G) (catalog.get i).p (catalog.get i).outgoing r t)
      (30+2*r+2*t) := by
  have c : ∀ j : Fin 121,(catalog.get j).cap≤1 := by decide
  intro V _ R ht size
  exact pointwise i r t R ht (by have := (catalog.get i).bounded r t; have := c i; omega)

theorem strong (i : Fin 121) (hc : (catalog.get i).cap=0) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (catalog.get i).G) (catalog.get i).p (catalog.get i).outgoing r t)
      (29+2*r+2*t) := by
  intro V _ R ht size
  exact pointwise i r t R ht (by have := (catalog.get i).bounded r t; omega)

theorem site_counts :
    (Finset.univ.filter (fun i : Fin 121 => (catalog.get i).cap≤1)).card=121 ∧
    (Finset.univ.filter (fun i : Fin 121 => (catalog.get i).cap=0)).card=70 := by decide

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
