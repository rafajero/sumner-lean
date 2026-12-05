import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow10
import Sumner_ForkWindow11
import Sumner_ForkWindow12
import Sumner_ForkWindow13

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full35 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 35 q sign)
      (ForkSites.site 35).site.p (ForkSites.site 35).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c2145639a844fd97b) 6 false (edge cc69edf312c47b698) 1 ⟨s35labels,by decide⟩
    ⟨(ForkSites.site 35).data.leaves,(ForkSites.site 35).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge cc69edf312c47b698) 1 s 21 t (by exact @cc147a33b6031e56c) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s35coreCost t≤1 := by unfold s35coreCost; omega
    exact s35pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cc69edf312c47b698) 1 0 false) ForkWindow10.g75
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow10.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc69edf312c47b698) 1 0 true) ForkWindow10.g97
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow10.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc69edf312c47b698) 1 1 false) ForkWindow10.g82
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow10.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc69edf312c47b698) 1 1 true) ForkWindow10.g100
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow10.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc69edf312c47b698) 1 2 false) ForkWindow10.g94
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow10.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc69edf312c47b698) 1 2 true) ForkWindow10.g103
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow10.case9) (by decide) S hs enough

theorem full36 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 36 q sign)
      (ForkSites.site 36).site.p (ForkSites.site 36).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c859c51c0fc0ba3c5) 2 false (edge c982dcffe89ee5711) 1 ⟨s36labels,by decide⟩
    ⟨(ForkSites.site 36).data.leaves,(ForkSites.site 36).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c982dcffe89ee5711) 1 s 22 t (by exact @cdd34b2d12163b14b) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s36coreCost t≤1 := by unfold s36coreCost; omega
    exact s36pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c982dcffe89ee5711) 1 0 false) ForkWindow10.g105
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow10.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c982dcffe89ee5711) 1 0 true) ForkWindow11.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow11.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c982dcffe89ee5711) 1 1 false) ForkWindow10.g108
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow10.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c982dcffe89ee5711) 1 1 true) ForkWindow11.g4
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow11.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c982dcffe89ee5711) 1 2 false) ForkWindow10.g111
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow10.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c982dcffe89ee5711) 1 2 true) ForkWindow11.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow11.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c982dcffe89ee5711) 1 3 false) ForkWindow10.g114
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow10.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c982dcffe89ee5711) 1 3 true) ForkWindow11.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow11.case3) (by decide) S hs enough

theorem full37 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 37 q sign)
      (ForkSites.site 37).site.p (ForkSites.site 37).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c01fd8ededcf384ec) 3 true (edge c2d6961b5c239b585) 2 ⟨s37labels,by decide⟩
    ⟨(ForkSites.site 37).data.leaves,(ForkSites.site 37).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c2d6961b5c239b585) 2 s 22 t (by exact @c526d44a8f70edf08) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s37coreCost t≤1 := by unfold s37coreCost; omega
    exact s37pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c2d6961b5c239b585) 2 0 false) ForkWindow11.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow11.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6961b5c239b585) 2 0 true) ForkWindow11.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow11.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6961b5c239b585) 2 1 false) ForkWindow11.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow11.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6961b5c239b585) 2 1 true) ForkWindow11.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow11.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6961b5c239b585) 2 2 false) ForkWindow11.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow11.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6961b5c239b585) 2 2 true) ForkWindow11.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow11.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6961b5c239b585) 2 3 false) ForkWindow11.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow11.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2d6961b5c239b585) 2 3 true) ForkWindow11.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow11.case11) (by decide) S hs enough

theorem full38 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 38 q sign)
      (ForkSites.site 38).site.p (ForkSites.site 38).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c4ad45b036838b27d) 3 true (edge c73fd7d8dbb23476a) 2 ⟨s38labels,by decide⟩
    ⟨(ForkSites.site 38).data.leaves,(ForkSites.site 38).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c73fd7d8dbb23476a) 2 s 20 t (by exact @c95adfc7aa04ab1c7) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s38coreCost t≤1 := by unfold s38coreCost; omega
    exact s38pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c73fd7d8dbb23476a) 2 0 false) ForkWindow11.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow11.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c73fd7d8dbb23476a) 2 0 true) ForkWindow12.g12
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow12.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c73fd7d8dbb23476a) 2 1 false) ForkWindow11.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow11.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c73fd7d8dbb23476a) 2 1 true) ForkWindow12.g16
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow12.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c73fd7d8dbb23476a) 2 2 false) ForkWindow12.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow12.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c73fd7d8dbb23476a) 2 2 true) ForkWindow12.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow12.case3) (by decide) S hs enough

theorem full39 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 39 q sign)
      (ForkSites.site 39).site.p (ForkSites.site 39).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cf9bb9c57d77f7e2c) 3 true (edge c4ac4039edefebcb2) 2 ⟨s39labels,by decide⟩
    ⟨(ForkSites.site 39).data.leaves,(ForkSites.site 39).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c4ac4039edefebcb2) 2 s 22 t (by exact @cc965c9300f7543f4) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s39coreCost t≤1 := by unfold s39coreCost; omega
    exact s39pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c4ac4039edefebcb2) 2 0 false) ForkWindow12.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow12.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ac4039edefebcb2) 2 0 true) ForkWindow12.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow12.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ac4039edefebcb2) 2 1 false) ForkWindow12.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow12.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ac4039edefebcb2) 2 1 true) ForkWindow12.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow12.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ac4039edefebcb2) 2 2 false) ForkWindow12.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow12.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ac4039edefebcb2) 2 2 true) ForkWindow12.g46
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow12.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ac4039edefebcb2) 2 3 false) ForkWindow12.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow12.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ac4039edefebcb2) 2 3 true) ForkWindow12.g48
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow12.case11) (by decide) S hs enough

theorem full40 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 40 q sign)
      (ForkSites.site 40).site.p (ForkSites.site 40).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6ec3a52f9a33f53b) 3 true (edge cbb74eeeff018e29d) 2 ⟨s40labels,by decide⟩
    ⟨(ForkSites.site 40).data.leaves,(ForkSites.site 40).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cbb74eeeff018e29d) 2 s 20 t (by exact @cf199add7cdac1972) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s40coreCost t≤1 := by unfold s40coreCost; omega
    exact s40pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cbb74eeeff018e29d) 2 0 false) ForkWindow12.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow12.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbb74eeeff018e29d) 2 0 true) ForkWindow13.g13
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow13.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbb74eeeff018e29d) 2 1 false) ForkWindow12.g56
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow12.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbb74eeeff018e29d) 2 1 true) ForkWindow13.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow13.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbb74eeeff018e29d) 2 2 false) ForkWindow13.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow13.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbb74eeeff018e29d) 2 2 true) ForkWindow13.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow13.case3) (by decide) S hs enough

theorem full41 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 41 q sign)
      (ForkSites.site 41).site.p (ForkSites.site 41).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cc7a04426b8712f82) 3 true (edge c5187f5b9d7047be1) 2 ⟨s41labels,by decide⟩
    ⟨(ForkSites.site 41).data.leaves,(ForkSites.site 41).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c5187f5b9d7047be1) 2 s 20 t (by exact @c40863771c1a5c307) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s41coreCost t≤1 := by unfold s41coreCost; omega
    exact s41pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c5187f5b9d7047be1) 2 0 false) ForkWindow13.g33
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow13.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5187f5b9d7047be1) 2 0 true) ForkWindow13.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow13.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5187f5b9d7047be1) 2 1 false) ForkWindow13.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow13.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5187f5b9d7047be1) 2 1 true) ForkWindow13.g50
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow13.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5187f5b9d7047be1) 2 2 false) ForkWindow13.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow13.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5187f5b9d7047be1) 2 2 true) ForkWindow13.g54
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow13.case9) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
