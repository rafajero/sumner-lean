import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow02
import Sumner_ForkWindow03
import Sumner_ForkWindow04

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full7 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 7 q sign)
      (ForkSites.site 7).site.p (ForkSites.site 7).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6a19cc5c958ef656) 12 true (edge c2d6c4da6ac8dcdec) 0 ⟨s7labels,by decide⟩
    ⟨(ForkSites.site 7).data.leaves,(ForkSites.site 7).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 18≤15+2*t
  · apply ThreeFork.tail (edge c2d6c4da6ac8dcdec) 0 s 18 t (by exact @c08830770f24c670b) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s7coreCost t≤1 := by unfold s7coreCost; omega
    exact s7pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c2d6c4da6ac8dcdec) 0 0 false) ForkWindow02.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow02.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6c4da6ac8dcdec) 0 0 true) ForkWindow02.g24
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow02.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6c4da6ac8dcdec) 0 1 false) ForkWindow02.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow02.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6c4da6ac8dcdec) 0 1 true) ForkWindow02.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow02.case3) (by decide) S hs enough

theorem full8 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 8 q sign)
      (ForkSites.site 8).site.p (ForkSites.site 8).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cd750eea381e97f3d) 12 true (edge cb5e1a7131de6701f) 0 ⟨s8labels,by decide⟩
    ⟨(ForkSites.site 8).data.leaves,(ForkSites.site 8).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cb5e1a7131de6701f) 0 s 20 t (by exact @cabf53a0a6b0ecf6d) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s8coreCost t≤1 := by unfold s8coreCost; omega
    exact s8pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cb5e1a7131de6701f) 0 0 false) ForkWindow02.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow02.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb5e1a7131de6701f) 0 0 true) ForkWindow02.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow02.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb5e1a7131de6701f) 0 1 false) ForkWindow02.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow02.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb5e1a7131de6701f) 0 1 true) ForkWindow02.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow02.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb5e1a7131de6701f) 0 2 false) ForkWindow02.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow02.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb5e1a7131de6701f) 0 2 true) ForkWindow02.g79
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow02.case9) (by decide) S hs enough

theorem full9 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 9 q sign)
      (ForkSites.site 9).site.p (ForkSites.site 9).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ccf3d6688d8d1faec) 10 true (edge c589135ff8ef2b045) 1 ⟨s9labels,by decide⟩
    ⟨(ForkSites.site 9).data.leaves,(ForkSites.site 9).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c589135ff8ef2b045) 1 s 22 t (by exact @c4bd374e89952bf46) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s9coreCost t≤1 := by unfold s9coreCost; omega
    exact s9pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c589135ff8ef2b045) 1 0 false) ForkWindow02.g81
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow02.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c589135ff8ef2b045) 1 0 true) ForkWindow03.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c589135ff8ef2b045) 1 1 false) ForkWindow02.g85
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow02.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c589135ff8ef2b045) 1 1 true) ForkWindow03.g1
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow03.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c589135ff8ef2b045) 1 2 false) ForkWindow02.g88
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow02.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c589135ff8ef2b045) 1 2 true) ForkWindow03.g7
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow03.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c589135ff8ef2b045) 1 3 false) ForkWindow02.g91
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow02.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c589135ff8ef2b045) 1 3 true) ForkWindow03.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow03.case3) (by decide) S hs enough

theorem full10 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 10 q sign)
      (ForkSites.site 10).site.p (ForkSites.site 10).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6a2505fd8347b53d) 6 true (edge cdc72c5d2f5cf6419) 1 ⟨s10labels,by decide⟩
    ⟨(ForkSites.site 10).data.leaves,(ForkSites.site 10).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cdc72c5d2f5cf6419) 1 s 20 t (by exact @ccd996646cabe4c4b) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s10coreCost t≤1 := by unfold s10coreCost; omega
    exact s10pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 0 false) ForkWindow03.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 0 true) ForkWindow03.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 1 false) ForkWindow03.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow03.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 1 true) ForkWindow03.g26
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow03.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 2 false) ForkWindow03.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow03.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 2 true) ForkWindow03.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow03.case9) (by decide) S hs enough

theorem full11 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 11 q sign)
      (ForkSites.site 11).site.p (ForkSites.site 11).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6a2505fd8347b53d) 10 true (edge cdc72c5d2f5cf6419) 1 ⟨s11labels,by decide⟩
    ⟨(ForkSites.site 11).data.leaves,(ForkSites.site 11).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cdc72c5d2f5cf6419) 1 s 20 t (by exact @ccd996646cabe4c4b) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s11coreCost t≤1 := by unfold s11coreCost; omega
    exact s11pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 0 false) ForkWindow03.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 0 true) ForkWindow03.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 1 false) ForkWindow03.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow03.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 1 true) ForkWindow03.g26
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow03.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 2 false) ForkWindow03.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow03.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdc72c5d2f5cf6419) 1 2 true) ForkWindow03.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow03.case9) (by decide) S hs enough

theorem full12 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 12 q sign)
      (ForkSites.site 12).site.p (ForkSites.site 12).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9bf4c81222ac0f5a) 2 true (edge c45e22c9961d0b44b) 1 ⟨s12labels,by decide⟩
    ⟨(ForkSites.site 12).data.leaves,(ForkSites.site 12).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c45e22c9961d0b44b) 1 s 20 t (by exact @c39c344a968c4b3bc) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s12coreCost t≤1 := by unfold s12coreCost; omega
    exact s12pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 0 false) ForkWindow03.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 0 true) ForkWindow03.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 1 false) ForkWindow03.g33
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow03.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 1 true) ForkWindow04.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow04.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 2 false) ForkWindow03.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow03.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 2 true) ForkWindow04.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow04.case1) (by decide) S hs enough

theorem full13 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 13 q sign)
      (ForkSites.site 13).site.p (ForkSites.site 13).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9bf4c81222ac0f5a) 6 true (edge c45e22c9961d0b44b) 1 ⟨s13labels,by decide⟩
    ⟨(ForkSites.site 13).data.leaves,(ForkSites.site 13).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c45e22c9961d0b44b) 1 s 20 t (by exact @c39c344a968c4b3bc) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s13coreCost t≤1 := by unfold s13coreCost; omega
    exact s13pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 0 false) ForkWindow03.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 0 true) ForkWindow03.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow03.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 1 false) ForkWindow03.g33
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow03.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 1 true) ForkWindow04.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow04.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 2 false) ForkWindow03.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow03.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c45e22c9961d0b44b) 1 2 true) ForkWindow04.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow04.case1) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
