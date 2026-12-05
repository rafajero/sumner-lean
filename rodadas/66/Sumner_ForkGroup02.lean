import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow03
import Sumner_ForkWindow04
import Sumner_ForkWindow05
import Sumner_ForkWindow06

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full14 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 14 q sign)
      (ForkSites.site 14).site.p (ForkSites.site 14).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9bf4c81222ac0f5a) 10 true (edge c45e22c9961d0b44b) 1 ⟨s14labels,by decide⟩
    ⟨(ForkSites.site 14).data.leaves,(ForkSites.site 14).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c45e22c9961d0b44b) 1 s 20 t (by exact @c39c344a968c4b3bc) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s14coreCost t≤1 := by unfold s14coreCost; omega
    exact s14pruned t 1 small cap ZR hz (by omega)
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

theorem full15 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 15 q sign)
      (ForkSites.site 15).site.p (ForkSites.site 15).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c7738d53ab22aa331) 10 true (edge c1c3430e0d6e6d3a9) 1 ⟨s15labels,by decide⟩
    ⟨(ForkSites.site 15).data.leaves,(ForkSites.site 15).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c1c3430e0d6e6d3a9) 1 s 22 t (by exact @cf43a8d6ad4b465a5) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s15coreCost t≤1 := by unfold s15coreCost; omega
    exact s15pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c1c3430e0d6e6d3a9) 1 0 false) ForkWindow04.g10
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow04.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c3430e0d6e6d3a9) 1 0 true) ForkWindow04.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow04.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c3430e0d6e6d3a9) 1 1 false) ForkWindow04.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow04.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c3430e0d6e6d3a9) 1 1 true) ForkWindow04.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow04.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c3430e0d6e6d3a9) 1 2 false) ForkWindow04.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow04.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c3430e0d6e6d3a9) 1 2 true) ForkWindow04.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow04.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c3430e0d6e6d3a9) 1 3 false) ForkWindow04.g24
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow04.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c3430e0d6e6d3a9) 1 3 true) ForkWindow04.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow04.case9) (by decide) S hs enough

theorem full16 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 16 q sign)
      (ForkSites.site 16).site.p (ForkSites.site 16).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c733d430da75a704e) 6 true (edge cadcae52664f8a659) 1 ⟨s16labels,by decide⟩
    ⟨(ForkSites.site 16).data.leaves,(ForkSites.site 16).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cadcae52664f8a659) 1 s 20 t (by exact @c7a3775300fa9f25a) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s16coreCost t≤1 := by unfold s16coreCost; omega
    exact s16pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 0 false) ForkWindow04.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow04.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 0 true) ForkWindow04.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow04.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 1 false) ForkWindow04.g40
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow04.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 1 true) ForkWindow05.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow05.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 2 false) ForkWindow04.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow04.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 2 true) ForkWindow05.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow05.case1) (by decide) S hs enough

theorem full17 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 17 q sign)
      (ForkSites.site 17).site.p (ForkSites.site 17).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c733d430da75a704e) 10 true (edge cadcae52664f8a659) 1 ⟨s17labels,by decide⟩
    ⟨(ForkSites.site 17).data.leaves,(ForkSites.site 17).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cadcae52664f8a659) 1 s 20 t (by exact @c7a3775300fa9f25a) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s17coreCost t≤1 := by unfold s17coreCost; omega
    exact s17pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 0 false) ForkWindow04.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow04.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 0 true) ForkWindow04.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow04.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 1 false) ForkWindow04.g40
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow04.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 1 true) ForkWindow05.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow05.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 2 false) ForkWindow04.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow04.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cadcae52664f8a659) 1 2 true) ForkWindow05.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow05.case1) (by decide) S hs enough

theorem full18 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 18 q sign)
      (ForkSites.site 18).site.p (ForkSites.site 18).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c32d6cf5ecb249391) 6 true (edge cfb65226eb0e7151b) 1 ⟨s18labels,by decide⟩
    ⟨(ForkSites.site 18).data.leaves,(ForkSites.site 18).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge cfb65226eb0e7151b) 1 s 22 t (by exact @c62908b21e3a45972) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s18coreCost t≤1 := by unfold s18coreCost; omega
    exact s18pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cfb65226eb0e7151b) 1 0 false) ForkWindow05.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow05.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cfb65226eb0e7151b) 1 0 true) ForkWindow05.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow05.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cfb65226eb0e7151b) 1 1 false) ForkWindow05.g13
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow05.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cfb65226eb0e7151b) 1 1 true) ForkWindow05.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow05.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cfb65226eb0e7151b) 1 2 false) ForkWindow05.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow05.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cfb65226eb0e7151b) 1 2 true) ForkWindow05.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow05.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cfb65226eb0e7151b) 1 3 false) ForkWindow05.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow05.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cfb65226eb0e7151b) 1 3 true) ForkWindow05.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow05.case9) (by decide) S hs enough

theorem full19 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 19 q sign)
      (ForkSites.site 19).site.p (ForkSites.site 19).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cdded49ff8987272c) 6 true (edge c1ee757ea4eb6cbf4) 1 ⟨s19labels,by decide⟩
    ⟨(ForkSites.site 19).data.leaves,(ForkSites.site 19).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c1ee757ea4eb6cbf4) 1 s 21 t (by exact @cda971b846fb74541) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s19coreCost t≤1 := by unfold s19coreCost; omega
    exact s19pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c1ee757ea4eb6cbf4) 1 0 false) ForkWindow05.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow05.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1ee757ea4eb6cbf4) 1 0 true) ForkWindow05.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow05.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1ee757ea4eb6cbf4) 1 1 false) ForkWindow05.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow05.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1ee757ea4eb6cbf4) 1 1 true) ForkWindow06.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow06.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1ee757ea4eb6cbf4) 1 2 false) ForkWindow05.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow05.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1ee757ea4eb6cbf4) 1 2 true) ForkWindow06.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow06.case1) (by decide) S hs enough

theorem full20 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 20 q sign)
      (ForkSites.site 20).site.p (ForkSites.site 20).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c1bffbaa4fe1b7989) 2 true (edge c711bdb2353d34815) 1 ⟨s20labels,by decide⟩
    ⟨(ForkSites.site 20).data.leaves,(ForkSites.site 20).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c711bdb2353d34815) 1 s 20 t (by exact @c9bd0d696e64a108c) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s20coreCost t≤1 := by unfold s20coreCost; omega
    exact s20pruned t 1 small cap ZR hz (by omega)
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

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
