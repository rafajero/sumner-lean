import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow06
import Sumner_ForkWindow07
import Sumner_ForkWindow08

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full21 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 21 q sign)
      (ForkSites.site 21).site.p (ForkSites.site 21).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c1bffbaa4fe1b7989) 6 true (edge c711bdb2353d34815) 1 ⟨s21labels,by decide⟩
    ⟨(ForkSites.site 21).data.leaves,(ForkSites.site 21).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c711bdb2353d34815) 1 s 20 t (by exact @c9bd0d696e64a108c) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s21coreCost t≤1 := by unfold s21coreCost; omega
    exact s21pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c711bdb2353d34815) 1 0 false) ForkWindow06.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow06.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c711bdb2353d34815) 1 0 true) ForkWindow06.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow06.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c711bdb2353d34815) 1 1 false) ForkWindow06.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow06.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c711bdb2353d34815) 1 1 true) ForkWindow06.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow06.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c711bdb2353d34815) 1 2 false) ForkWindow06.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow06.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c711bdb2353d34815) 1 2 true) ForkWindow06.g26
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow06.case7) (by decide) S hs enough

theorem full22 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 22 q sign)
      (ForkSites.site 22).site.p (ForkSites.site 22).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c3bc113bda2ecbdfb) 2 true (edge cdd996fb7208bfbb2) 1 ⟨s22labels,by decide⟩
    ⟨(ForkSites.site 22).data.leaves,(ForkSites.site 22).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cdd996fb7208bfbb2) 1 s 20 t (by exact @cc9f06b14ae278a85) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s22coreCost t≤1 := by unfold s22coreCost; omega
    exact s22pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 0 false) ForkWindow06.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow06.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 0 true) ForkWindow06.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow06.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 1 false) ForkWindow06.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow06.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 1 true) ForkWindow06.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow06.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 2 false) ForkWindow06.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow06.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 2 true) ForkWindow06.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow06.case13) (by decide) S hs enough

theorem full23 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 23 q sign)
      (ForkSites.site 23).site.p (ForkSites.site 23).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c3bc113bda2ecbdfb) 6 true (edge cdd996fb7208bfbb2) 1 ⟨s23labels,by decide⟩
    ⟨(ForkSites.site 23).data.leaves,(ForkSites.site 23).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cdd996fb7208bfbb2) 1 s 20 t (by exact @cc9f06b14ae278a85) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s23coreCost t≤1 := by unfold s23coreCost; omega
    exact s23pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 0 false) ForkWindow06.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow06.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 0 true) ForkWindow06.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow06.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 1 false) ForkWindow06.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow06.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 1 true) ForkWindow06.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow06.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 2 false) ForkWindow06.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow06.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cdd996fb7208bfbb2) 1 2 true) ForkWindow06.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow06.case13) (by decide) S hs enough

theorem full24 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 24 q sign)
      (ForkSites.site 24).site.p (ForkSites.site 24).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c7dc30c9306f098aa) 6 true (edge cbd3f94cc220e7a6c) 1 ⟨s24labels,by decide⟩
    ⟨(ForkSites.site 24).data.leaves,(ForkSites.site 24).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge cbd3f94cc220e7a6c) 1 s 22 t (by exact @c43757c9e20e9178e) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s24coreCost t≤1 := by unfold s24coreCost; omega
    exact s24pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cbd3f94cc220e7a6c) 1 0 false) ForkWindow07.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow07.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbd3f94cc220e7a6c) 1 0 true) ForkWindow07.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow07.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbd3f94cc220e7a6c) 1 1 false) ForkWindow07.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow07.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbd3f94cc220e7a6c) 1 1 true) ForkWindow07.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow07.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbd3f94cc220e7a6c) 1 2 false) ForkWindow07.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow07.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbd3f94cc220e7a6c) 1 2 true) ForkWindow07.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow07.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbd3f94cc220e7a6c) 1 3 false) ForkWindow07.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow07.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cbd3f94cc220e7a6c) 1 3 true) ForkWindow07.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow07.case7) (by decide) S hs enough

theorem full25 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 25 q sign)
      (ForkSites.site 25).site.p (ForkSites.site 25).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ca925825b7c928a1f) 6 true (edge c4338381d8aff4486) 1 ⟨s25labels,by decide⟩
    ⟨(ForkSites.site 25).data.leaves,(ForkSites.site 25).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c4338381d8aff4486) 1 s 21 t (by exact @ccff7f6ff52c5d743) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s25coreCost t≤1 := by unfold s25coreCost; omega
    exact s25pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c4338381d8aff4486) 1 0 false) ForkWindow07.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow07.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4338381d8aff4486) 1 0 true) ForkWindow07.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow07.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4338381d8aff4486) 1 1 false) ForkWindow07.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow07.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4338381d8aff4486) 1 1 true) ForkWindow07.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow07.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4338381d8aff4486) 1 2 false) ForkWindow07.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow07.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4338381d8aff4486) 1 2 true) ForkWindow07.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow07.case13) (by decide) S hs enough

theorem full26 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 26 q sign)
      (ForkSites.site 26).site.p (ForkSites.site 26).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c457b5b1d416396f5) 2 true (edge ce698bd8a80ca3a8e) 1 ⟨s26labels,by decide⟩
    ⟨(ForkSites.site 26).data.leaves,(ForkSites.site 26).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge ce698bd8a80ca3a8e) 1 s 20 t (by exact @c9079f997192a8f3e) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s26coreCost t≤1 := by unfold s26coreCost; omega
    exact s26pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 0 false) ForkWindow08.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 0 true) ForkWindow08.g13
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 1 false) ForkWindow08.g4
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 1 true) ForkWindow08.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 2 false) ForkWindow08.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow08.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 2 true) ForkWindow08.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow08.case5) (by decide) S hs enough

theorem full27 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 27 q sign)
      (ForkSites.site 27).site.p (ForkSites.site 27).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c457b5b1d416396f5) 6 true (edge ce698bd8a80ca3a8e) 1 ⟨s27labels,by decide⟩
    ⟨(ForkSites.site 27).data.leaves,(ForkSites.site 27).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge ce698bd8a80ca3a8e) 1 s 20 t (by exact @c9079f997192a8f3e) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s27coreCost t≤1 := by unfold s27coreCost; omega
    exact s27pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 0 false) ForkWindow08.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 0 true) ForkWindow08.g13
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 1 false) ForkWindow08.g4
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 1 true) ForkWindow08.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 2 false) ForkWindow08.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow08.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce698bd8a80ca3a8e) 1 2 true) ForkWindow08.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow08.case5) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
