import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow17
import Sumner_ForkWindow18
import Sumner_ForkWindow19
import Sumner_ForkWindow20

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full49 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 49 q sign)
      (ForkSites.site 49).site.p (ForkSites.site 49).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9e7ee66bff672d8e) 12 true (edge c69b5e50dc3b6ff13) 11 ⟨s49labels,by decide⟩
    ⟨(ForkSites.site 49).data.leaves,(ForkSites.site 49).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c69b5e50dc3b6ff13) 11 s 22 t (by exact @c7c06612692b008a9) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s49coreCost t≤1 := by unfold s49coreCost; omega
    exact s49pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c69b5e50dc3b6ff13) 11 0 false) ForkWindow17.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow17.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c69b5e50dc3b6ff13) 11 0 true) ForkWindow17.g57
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow17.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c69b5e50dc3b6ff13) 11 1 false) ForkWindow17.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow17.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c69b5e50dc3b6ff13) 11 1 true) ForkWindow17.g71
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow17.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c69b5e50dc3b6ff13) 11 2 false) ForkWindow17.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow17.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c69b5e50dc3b6ff13) 11 2 true) ForkWindow17.g82
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow17.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c69b5e50dc3b6ff13) 11 3 false) ForkWindow17.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow17.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c69b5e50dc3b6ff13) 11 3 true) ForkWindow17.g91
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow17.case9) (by decide) S hs enough

theorem full50 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 50 q sign)
      (ForkSites.site 50).site.p (ForkSites.site 50).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c48fcb5cbdbc8db48) 10 true (edge c0b117ba11e5a5df7) 9 ⟨s50labels,by decide⟩
    ⟨(ForkSites.site 50).data.leaves,(ForkSites.site 50).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 18≤15+2*t
  · apply ThreeFork.tail (edge c0b117ba11e5a5df7) 9 s 18 t (by exact @c5540cd6859ea694b) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s50coreCost t≤1 := by unfold s50coreCost; omega
    exact s50pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c0b117ba11e5a5df7) 9 0 false) ForkWindow17.g94
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow17.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0b117ba11e5a5df7) 9 0 true) ForkWindow17.g113
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow17.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0b117ba11e5a5df7) 9 1 false) ForkWindow17.g105
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow17.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0b117ba11e5a5df7) 9 1 true) ForkWindow17.g121
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow17.case13) (by decide) S hs enough

theorem full51 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 51 q sign)
      (ForkSites.site 51).site.p (ForkSites.site 51).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cc0d9b25723626873) 10 false (edge c6ff6860c2d07fded) 9 ⟨s51labels,by decide⟩
    ⟨(ForkSites.site 51).data.leaves,(ForkSites.site 51).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 18≤15+2*t
  · apply ThreeFork.tail (edge c6ff6860c2d07fded) 9 s 18 t (by exact @c30ea96535ebe7a81) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s51coreCost t≤1 := by unfold s51coreCost; omega
    exact s51pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c6ff6860c2d07fded) 9 0 false) ForkWindow18.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow18.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ff6860c2d07fded) 9 0 true) ForkWindow18.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow18.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ff6860c2d07fded) 9 1 false) ForkWindow18.g24
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow18.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ff6860c2d07fded) 9 1 true) ForkWindow18.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow18.case3) (by decide) S hs enough

theorem full52 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 52 q sign)
      (ForkSites.site 52).site.p (ForkSites.site 52).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ca1e80512c196b767) 7 true (edge cbf5fe1dd095469af) 1 ⟨s52labels,by decide⟩
    ⟨(ForkSites.site 52).data.leaves,(ForkSites.site 52).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 18≤15+2*t
  · apply ThreeFork.tail (edge cbf5fe1dd095469af) 1 s 18 t (by exact @ca3269b414f7c2299) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s52coreCost t≤1 := by unfold s52coreCost; omega
    exact s52pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cbf5fe1dd095469af) 1 0 false) ForkWindow18.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow18.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbf5fe1dd095469af) 1 0 true) ForkWindow18.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow18.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbf5fe1dd095469af) 1 1 false) ForkWindow18.g50
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow18.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbf5fe1dd095469af) 1 1 true) ForkWindow18.g69
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow18.case7) (by decide) S hs enough

theorem full53 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 53 q sign)
      (ForkSites.site 53).site.p (ForkSites.site 53).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c563b7ff8e4b5d719) 11 false (edge c7238a65db8b6ec9a) 0 ⟨s53labels,by decide⟩
    ⟨(ForkSites.site 53).data.leaves,(ForkSites.site 53).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c7238a65db8b6ec9a) 0 s 21 t (by exact @cdeb4bd722d129dd6) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s53coreCost t≤1 := by unfold s53coreCost; omega
    exact s53pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c7238a65db8b6ec9a) 0 0 false) ForkWindow18.g83
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow18.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7238a65db8b6ec9a) 0 0 true) ForkWindow18.g112
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow18.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7238a65db8b6ec9a) 0 1 false) ForkWindow18.g84
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow18.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7238a65db8b6ec9a) 0 1 true) ForkWindow18.g126
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow18.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7238a65db8b6ec9a) 0 2 false) ForkWindow18.g85
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow18.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7238a65db8b6ec9a) 0 2 true) ForkWindow18.g140
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow18.case13) (by decide) S hs enough

theorem full54 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 54 q sign)
      (ForkSites.site 54).site.p (ForkSites.site 54).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c0e106581d1ad2901) 12 true (edge c427fa205ae60c98c) 0 ⟨s54labels,by decide⟩
    ⟨(ForkSites.site 54).data.leaves,(ForkSites.site 54).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c427fa205ae60c98c) 0 s 22 t (by exact @c88731c63056a064e) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s54coreCost t≤1 := by unfold s54coreCost; omega
    exact s54pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c427fa205ae60c98c) 0 0 false) ForkWindow19.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow19.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c427fa205ae60c98c) 0 0 true) ForkWindow19.g13
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow19.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c427fa205ae60c98c) 0 1 false) ForkWindow19.g1
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow19.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c427fa205ae60c98c) 0 1 true) ForkWindow19.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow19.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c427fa205ae60c98c) 0 2 false) ForkWindow19.g2
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow19.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c427fa205ae60c98c) 0 2 true) ForkWindow19.g18
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow19.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c427fa205ae60c98c) 0 3 false) ForkWindow19.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow19.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c427fa205ae60c98c) 0 3 true) ForkWindow19.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow19.case7) (by decide) S hs enough

theorem full55 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 55 q sign)
      (ForkSites.site 55).site.p (ForkSites.site 55).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cc6c7b748e81f161b) 12 true (edge c70e251a014d3980c) 0 ⟨s55labels,by decide⟩
    ⟨(ForkSites.site 55).data.leaves,(ForkSites.site 55).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c70e251a014d3980c) 0 s 22 t (by exact @c42b937ce2f4e68c8) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s55coreCost t≤1 := by unfold s55coreCost; omega
    exact s55pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c70e251a014d3980c) 0 0 false) ForkWindow19.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow19.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c70e251a014d3980c) 0 0 true) ForkWindow19.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow19.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c70e251a014d3980c) 0 1 false) ForkWindow19.g26
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow19.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c70e251a014d3980c) 0 1 true) ForkWindow19.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow19.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c70e251a014d3980c) 0 2 false) ForkWindow19.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow19.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c70e251a014d3980c) 0 2 true) ForkWindow20.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow20.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c70e251a014d3980c) 0 3 false) ForkWindow19.g33
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow19.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c70e251a014d3980c) 0 3 true) ForkWindow20.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow20.case1) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
