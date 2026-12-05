import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow27
import Sumner_ForkWindow28
import Sumner_ForkWindow29
import Sumner_ForkWindow30

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full70 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 70 q sign)
      (ForkSites.site 70).site.p (ForkSites.site 70).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9aaa046131571038) 8 true (edge c9cdd84ee7e7a0f6c) 7 ⟨s70labels,by decide⟩
    ⟨(ForkSites.site 70).data.leaves,(ForkSites.site 70).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c9cdd84ee7e7a0f6c) 7 s 22 t (by exact @c7de5aa66c3703eb0) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s70coreCost t≤1 := by unfold s70coreCost; omega
    exact s70pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c9cdd84ee7e7a0f6c) 7 0 false) ForkWindow27.g55
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow27.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9cdd84ee7e7a0f6c) 7 0 true) ForkWindow28.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow28.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9cdd84ee7e7a0f6c) 7 1 false) ForkWindow27.g64
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow27.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9cdd84ee7e7a0f6c) 7 1 true) ForkWindow28.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow28.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9cdd84ee7e7a0f6c) 7 2 false) ForkWindow27.g77
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow27.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9cdd84ee7e7a0f6c) 7 2 true) ForkWindow28.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow28.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9cdd84ee7e7a0f6c) 7 3 false) ForkWindow27.g91
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow27.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9cdd84ee7e7a0f6c) 7 3 true) ForkWindow28.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow28.case3) (by decide) S hs enough

theorem full71 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 71 q sign)
      (ForkSites.site 71).site.p (ForkSites.site 71).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ce2e9ddfbe6033a42) 8 true (edge cbd2d4712b9cbdd86) 7 ⟨s71labels,by decide⟩
    ⟨(ForkSites.site 71).data.leaves,(ForkSites.site 71).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 17≤15+2*t
  · apply ThreeFork.tail (edge cbd2d4712b9cbdd86) 7 s 17 t (by exact @ce5e8d33b1f2cf221) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s71coreCost t≤1 := by unfold s71coreCost; omega
    exact s71pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 := by omega
    rcases choices with rfl; cases s
    · exact SingleCatalog.placed (Proto (edge cbd2d4712b9cbdd86) 7 0 false) ForkWindow28.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow28.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbd2d4712b9cbdd86) 7 0 true) ForkWindow28.g48
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow28.case5) (by decide) S hs enough

theorem full72 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 72 q sign)
      (ForkSites.site 72).site.p (ForkSites.site 72).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cb45fed082edb3814) 8 true (edge c5bfca1efc9fbb3dd) 7 ⟨s72labels,by decide⟩
    ⟨(ForkSites.site 72).data.leaves,(ForkSites.site 72).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 16≤15+2*t
  · apply ThreeFork.tail (edge c5bfca1efc9fbb3dd) 7 s 16 t (by exact @c9d9a82458c12a760) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s72coreCost t≤1 := by unfold s72coreCost; omega
    exact s72pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 := by omega
    rcases choices with rfl; cases s
    · exact SingleCatalog.placed (Proto (edge c5bfca1efc9fbb3dd) 7 0 false) ForkWindow28.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow28.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5bfca1efc9fbb3dd) 7 0 true) ForkWindow28.g69
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow28.case7) (by decide) S hs enough

theorem full73 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 73 q sign)
      (ForkSites.site 73).site.p (ForkSites.site 73).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ce7f9193f32498573) 8 false (edge cd72cca997868fb26) 7 ⟨s73labels,by decide⟩
    ⟨(ForkSites.site 73).data.leaves,(ForkSites.site 73).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge cd72cca997868fb26) 7 s 22 t (by exact @c5696d96f5815e4cd) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s73coreCost t≤1 := by unfold s73coreCost; omega
    exact s73pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cd72cca997868fb26) 7 0 false) ForkWindow28.g81
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow28.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd72cca997868fb26) 7 0 true) ForkWindow28.g91
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow28.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd72cca997868fb26) 7 1 false) ForkWindow28.g82
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow28.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd72cca997868fb26) 7 1 true) ForkWindow28.g93
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow28.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd72cca997868fb26) 7 2 false) ForkWindow28.g83
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow28.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd72cca997868fb26) 7 2 true) ForkWindow29.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow29.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd72cca997868fb26) 7 3 false) ForkWindow28.g88
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow28.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd72cca997868fb26) 7 3 true) ForkWindow29.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow29.case1) (by decide) S hs enough

theorem full74 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 74 q sign)
      (ForkSites.site 74).site.p (ForkSites.site 74).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cc6933bec8b3b22f9) 12 true (edge c026b57e00e06e10d) 11 ⟨s74labels,by decide⟩
    ⟨(ForkSites.site 74).data.leaves,(ForkSites.site 74).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c026b57e00e06e10d) 11 s 22 t (by exact @ca5c3c0db29aef0e7) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s74coreCost t≤1 := by unfold s74coreCost; omega
    exact s74pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c026b57e00e06e10d) 11 0 false) ForkWindow29.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow29.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c026b57e00e06e10d) 11 0 true) ForkWindow29.g46
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow29.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c026b57e00e06e10d) 11 1 false) ForkWindow29.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow29.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c026b57e00e06e10d) 11 1 true) ForkWindow29.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow29.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c026b57e00e06e10d) 11 2 false) ForkWindow29.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow29.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c026b57e00e06e10d) 11 2 true) ForkWindow29.g58
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow29.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c026b57e00e06e10d) 11 3 false) ForkWindow29.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow29.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c026b57e00e06e10d) 11 3 true) ForkWindow29.g63
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow29.case9) (by decide) S hs enough

theorem full75 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 75 q sign)
      (ForkSites.site 75).site.p (ForkSites.site 75).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ce016328bf1139947) 12 true (edge c80e87acb9c469893) 11 ⟨s75labels,by decide⟩
    ⟨(ForkSites.site 75).data.leaves,(ForkSites.site 75).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c80e87acb9c469893) 11 s 20 t (by exact @c19fe48092d7e7376) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s75coreCost t≤1 := by unfold s75coreCost; omega
    exact s75pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c80e87acb9c469893) 11 0 false) ForkWindow29.g68
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow29.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c80e87acb9c469893) 11 0 true) ForkWindow29.g83
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow29.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c80e87acb9c469893) 11 1 false) ForkWindow29.g75
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow29.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c80e87acb9c469893) 11 1 true) ForkWindow30.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow30.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c80e87acb9c469893) 11 2 false) ForkWindow29.g79
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow29.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c80e87acb9c469893) 11 2 true) ForkWindow30.g12
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow30.case1) (by decide) S hs enough

theorem full76 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 76 q sign)
      (ForkSites.site 76).site.p (ForkSites.site 76).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c8bd97ce71bbd70ab) 12 true (edge cc4eb69fa1f06eb2a) 11 ⟨s76labels,by decide⟩
    ⟨(ForkSites.site 76).data.leaves,(ForkSites.site 76).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 17≤15+2*t
  · apply ThreeFork.tail (edge cc4eb69fa1f06eb2a) 11 s 17 t (by exact @cce02a1b69bad27e9) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s76coreCost t≤1 := by unfold s76coreCost; omega
    exact s76pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 := by omega
    rcases choices with rfl; cases s
    · exact SingleCatalog.placed (Proto (edge cc4eb69fa1f06eb2a) 11 0 false) ForkWindow30.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow30.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc4eb69fa1f06eb2a) 11 0 true) ForkWindow30.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow30.case3) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
