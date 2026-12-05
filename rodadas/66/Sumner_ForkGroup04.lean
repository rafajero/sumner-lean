import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow08
import Sumner_ForkWindow09
import Sumner_ForkWindow10

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full28 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 28 q sign)
      (ForkSites.site 28).site.p (ForkSites.site 28).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ce743d932832b32d2) 2 false (edge c124b9397d1f11647) 1 ⟨s28labels,by decide⟩
    ⟨(ForkSites.site 28).data.leaves,(ForkSites.site 28).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c124b9397d1f11647) 1 s 20 t (by exact @c7c035ef39c253772) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s28coreCost t≤1 := by unfold s28coreCost; omega
    exact s28pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 0 false) ForkWindow08.g21
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 0 true) ForkWindow08.g58
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 1 false) ForkWindow08.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 1 true) ForkWindow08.g66
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 2 false) ForkWindow08.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow08.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 2 true) ForkWindow08.g76
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow08.case11) (by decide) S hs enough

theorem full29 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 29 q sign)
      (ForkSites.site 29).site.p (ForkSites.site 29).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ce743d932832b32d2) 6 false (edge c124b9397d1f11647) 1 ⟨s29labels,by decide⟩
    ⟨(ForkSites.site 29).data.leaves,(ForkSites.site 29).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c124b9397d1f11647) 1 s 20 t (by exact @c7c035ef39c253772) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s29coreCost t≤1 := by unfold s29coreCost; omega
    exact s29pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 0 false) ForkWindow08.g21
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 0 true) ForkWindow08.g58
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 1 false) ForkWindow08.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 1 true) ForkWindow08.g66
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 2 false) ForkWindow08.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow08.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c124b9397d1f11647) 1 2 true) ForkWindow08.g76
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow08.case11) (by decide) S hs enough

theorem full30 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 30 q sign)
      (ForkSites.site 30).site.p (ForkSites.site 30).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9a2f05b087a0f332) 2 false (edge c339d8496bcfa9d55) 1 ⟨s30labels,by decide⟩
    ⟨(ForkSites.site 30).data.leaves,(ForkSites.site 30).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c339d8496bcfa9d55) 1 s 22 t (by exact @cfb899334b60b2eaa) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s30coreCost t≤1 := by unfold s30coreCost; omega
    exact s30pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c339d8496bcfa9d55) 1 0 false) ForkWindow08.g81
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow08.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c339d8496bcfa9d55) 1 0 true) ForkWindow09.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow09.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c339d8496bcfa9d55) 1 1 false) ForkWindow08.g84
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow08.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c339d8496bcfa9d55) 1 1 true) ForkWindow09.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow09.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c339d8496bcfa9d55) 1 2 false) ForkWindow09.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow09.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c339d8496bcfa9d55) 1 2 true) ForkWindow09.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow09.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c339d8496bcfa9d55) 1 3 false) ForkWindow09.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow09.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c339d8496bcfa9d55) 1 3 true) ForkWindow09.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow09.case5) (by decide) S hs enough

theorem full31 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 31 q sign)
      (ForkSites.site 31).site.p (ForkSites.site 31).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ced6d5771dba5c9ca) 6 true (edge c35741875202b3598) 1 ⟨s31labels,by decide⟩
    ⟨(ForkSites.site 31).data.leaves,(ForkSites.site 31).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c35741875202b3598) 1 s 21 t (by exact @c60b2a683e6ca44d2) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s31coreCost t≤1 := by unfold s31coreCost; omega
    exact s31pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c35741875202b3598) 1 0 false) ForkWindow09.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow09.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c35741875202b3598) 1 0 true) ForkWindow09.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow09.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c35741875202b3598) 1 1 false) ForkWindow09.g24
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow09.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c35741875202b3598) 1 1 true) ForkWindow09.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow09.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c35741875202b3598) 1 2 false) ForkWindow09.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow09.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c35741875202b3598) 1 2 true) ForkWindow09.g33
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow09.case11) (by decide) S hs enough

theorem full32 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 32 q sign)
      (ForkSites.site 32).site.p (ForkSites.site 32).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6ced594553ecb3d9) 2 true (edge c8d0f2ac01a05a232) 1 ⟨s32labels,by decide⟩
    ⟨(ForkSites.site 32).data.leaves,(ForkSites.site 32).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c8d0f2ac01a05a232) 1 s 20 t (by exact @c56c01b622d8b6879) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s32coreCost t≤1 := by unfold s32coreCost; omega
    exact s32pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 0 false) ForkWindow09.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow09.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 0 true) ForkWindow10.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow10.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 1 false) ForkWindow09.g60
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow09.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 1 true) ForkWindow10.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow10.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 2 false) ForkWindow10.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow10.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 2 true) ForkWindow10.g59
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow10.case3) (by decide) S hs enough

theorem full33 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 33 q sign)
      (ForkSites.site 33).site.p (ForkSites.site 33).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6ced594553ecb3d9) 6 true (edge c8d0f2ac01a05a232) 1 ⟨s33labels,by decide⟩
    ⟨(ForkSites.site 33).data.leaves,(ForkSites.site 33).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c8d0f2ac01a05a232) 1 s 20 t (by exact @c56c01b622d8b6879) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s33coreCost t≤1 := by unfold s33coreCost; omega
    exact s33pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 0 false) ForkWindow09.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow09.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 0 true) ForkWindow10.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow10.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 1 false) ForkWindow09.g60
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow09.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 1 true) ForkWindow10.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow10.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 2 false) ForkWindow10.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow10.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8d0f2ac01a05a232) 1 2 true) ForkWindow10.g59
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow10.case3) (by decide) S hs enough

theorem full34 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 34 q sign)
      (ForkSites.site 34).site.p (ForkSites.site 34).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c2145639a844fd97b) 2 false (edge cc69edf312c47b698) 1 ⟨s34labels,by decide⟩
    ⟨(ForkSites.site 34).data.leaves,(ForkSites.site 34).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge cc69edf312c47b698) 1 s 21 t (by exact @cc147a33b6031e56c) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s34coreCost t≤1 := by unfold s34coreCost; omega
    exact s34pruned t 1 small cap ZR hz (by omega)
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

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
