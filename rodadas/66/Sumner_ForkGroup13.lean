import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow34
import Sumner_ForkWindow35
import Sumner_ForkWindow36

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full91 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 91 q sign)
      (ForkSites.site 91).site.p (ForkSites.site 91).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c45ed9493ae589c13) 9 true (edge cd9bdb2d9f8d6c7ab) 0 ⟨s91labels,by decide⟩
    ⟨(ForkSites.site 91).data.leaves,(ForkSites.site 91).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cd9bdb2d9f8d6c7ab) 0 s 20 t (by exact @c2ca9ac2bdb166711) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s91coreCost t≤1 := by unfold s91coreCost; omega
    exact s91pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 0 false) ForkWindow34.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 0 true) ForkWindow34.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 1 false) ForkWindow34.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 1 true) ForkWindow34.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 2 false) ForkWindow34.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 2 true) ForkWindow34.g18
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case5) (by decide) S hs enough

theorem full92 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 92 q sign)
      (ForkSites.site 92).site.p (ForkSites.site 92).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c57235b4da823321c) 1 true (edge c6ae7a28c4eb8f36d) 0 ⟨s92labels,by decide⟩
    ⟨(ForkSites.site 92).data.leaves,(ForkSites.site 92).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c6ae7a28c4eb8f36d) 0 s 20 t (by exact @c278a59912e614b08) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s92coreCost t≤1 := by unfold s92coreCost; omega
    exact s92pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 0 false) ForkWindow34.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 0 true) ForkWindow34.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 1 false) ForkWindow34.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 1 true) ForkWindow34.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 2 false) ForkWindow34.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 2 true) ForkWindow34.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case11) (by decide) S hs enough

theorem full93 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 93 q sign)
      (ForkSites.site 93).site.p (ForkSites.site 93).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c57235b4da823321c) 5 true (edge c6ae7a28c4eb8f36d) 0 ⟨s93labels,by decide⟩
    ⟨(ForkSites.site 93).data.leaves,(ForkSites.site 93).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c6ae7a28c4eb8f36d) 0 s 20 t (by exact @c278a59912e614b08) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s93coreCost t≤1 := by unfold s93coreCost; omega
    exact s93pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 0 false) ForkWindow34.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 0 true) ForkWindow34.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 1 false) ForkWindow34.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 1 true) ForkWindow34.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 2 false) ForkWindow34.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 2 true) ForkWindow34.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case11) (by decide) S hs enough

theorem full94 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 94 q sign)
      (ForkSites.site 94).site.p (ForkSites.site 94).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c57235b4da823321c) 9 true (edge c6ae7a28c4eb8f36d) 0 ⟨s94labels,by decide⟩
    ⟨(ForkSites.site 94).data.leaves,(ForkSites.site 94).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c6ae7a28c4eb8f36d) 0 s 20 t (by exact @c278a59912e614b08) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s94coreCost t≤1 := by unfold s94coreCost; omega
    exact s94pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 0 false) ForkWindow34.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 0 true) ForkWindow34.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 1 false) ForkWindow34.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 1 true) ForkWindow34.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 2 false) ForkWindow34.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ae7a28c4eb8f36d) 0 2 true) ForkWindow34.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case11) (by decide) S hs enough

theorem full95 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 95 q sign)
      (ForkSites.site 95).site.p (ForkSites.site 95).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cad1b2706365cedde) 12 true (edge cccd066a6520e3343) 11 ⟨s95labels,by decide⟩
    ⟨(ForkSites.site 95).data.leaves,(ForkSites.site 95).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge cccd066a6520e3343) 11 s 22 t (by exact @ca20811b7eaf2f95b) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s95coreCost t≤1 := by unfold s95coreCost; omega
    exact s95pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cccd066a6520e3343) 11 0 false) ForkWindow34.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cccd066a6520e3343) 11 0 true) ForkWindow35.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow35.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cccd066a6520e3343) 11 1 false) ForkWindow34.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cccd066a6520e3343) 11 1 true) ForkWindow35.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow35.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cccd066a6520e3343) 11 2 false) ForkWindow35.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow35.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cccd066a6520e3343) 11 2 true) ForkWindow35.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow35.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cccd066a6520e3343) 11 3 false) ForkWindow35.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow35.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cccd066a6520e3343) 11 3 true) ForkWindow35.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow35.case5) (by decide) S hs enough

theorem full96 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 96 q sign)
      (ForkSites.site 96).site.p (ForkSites.site 96).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ccddf7a3a4c535941) 7 true (edge c2d79b75f07c5da4b) 2 ⟨s96labels,by decide⟩
    ⟨(ForkSites.site 96).data.leaves,(ForkSites.site 96).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c2d79b75f07c5da4b) 2 s 22 t (by exact @c78ea424d003fae49) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s96coreCost t≤1 := by unfold s96coreCost; omega
    exact s96pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c2d79b75f07c5da4b) 2 0 false) ForkWindow35.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow35.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d79b75f07c5da4b) 2 0 true) ForkWindow35.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow35.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d79b75f07c5da4b) 2 1 false) ForkWindow35.g40
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow35.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d79b75f07c5da4b) 2 1 true) ForkWindow35.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow35.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d79b75f07c5da4b) 2 2 false) ForkWindow35.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow35.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d79b75f07c5da4b) 2 2 true) ForkWindow35.g54
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow35.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d79b75f07c5da4b) 2 3 false) ForkWindow35.g46
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow35.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d79b75f07c5da4b) 2 3 true) ForkWindow35.g57
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow35.case13) (by decide) S hs enough

theorem full97 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 97 q sign)
      (ForkSites.site 97).site.p (ForkSites.site 97).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c056098cd0ff0f048) 3 true (edge ce3f9bac61ab73c7b) 2 ⟨s97labels,by decide⟩
    ⟨(ForkSites.site 97).data.leaves,(ForkSites.site 97).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge ce3f9bac61ab73c7b) 2 s 21 t (by exact @c51b5099c1a461c88) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s97coreCost t≤1 := by unfold s97coreCost; omega
    exact s97pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge ce3f9bac61ab73c7b) 2 0 false) ForkWindow36.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow36.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce3f9bac61ab73c7b) 2 0 true) ForkWindow36.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow36.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce3f9bac61ab73c7b) 2 1 false) ForkWindow36.g1
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow36.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce3f9bac61ab73c7b) 2 1 true) ForkWindow36.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow36.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce3f9bac61ab73c7b) 2 2 false) ForkWindow36.g2
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow36.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce3f9bac61ab73c7b) 2 2 true) ForkWindow36.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow36.case5) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
