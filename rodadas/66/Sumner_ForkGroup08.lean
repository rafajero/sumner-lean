import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow20
import Sumner_ForkWindow21
import Sumner_ForkWindow22
import Sumner_ForkWindow23
import Sumner_ForkWindow24

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full56 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 56 q sign)
      (ForkSites.site 56).site.p (ForkSites.site 56).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cdeecfdf696e40ff3) 12 true (edge c47ae0e481ce0ee65) 0 ⟨s56labels,by decide⟩
    ⟨(ForkSites.site 56).data.leaves,(ForkSites.site 56).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c47ae0e481ce0ee65) 0 s 22 t (by exact @c67ca813caba3f1ed) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s56coreCost t≤1 := by unfold s56coreCost; omega
    exact s56pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c47ae0e481ce0ee65) 0 0 false) ForkWindow20.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow20.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c47ae0e481ce0ee65) 0 0 true) ForkWindow20.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow20.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c47ae0e481ce0ee65) 0 1 false) ForkWindow20.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow20.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c47ae0e481ce0ee65) 0 1 true) ForkWindow20.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow20.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c47ae0e481ce0ee65) 0 2 false) ForkWindow20.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow20.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c47ae0e481ce0ee65) 0 2 true) ForkWindow20.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow20.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c47ae0e481ce0ee65) 0 3 false) ForkWindow20.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow20.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c47ae0e481ce0ee65) 0 3 true) ForkWindow20.g40
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow20.case9) (by decide) S hs enough

theorem full57 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 57 q sign)
      (ForkSites.site 57).site.p (ForkSites.site 57).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c571468d4bae938cb) 12 true (edge c8492c28afe909291) 0 ⟨s57labels,by decide⟩
    ⟨(ForkSites.site 57).data.leaves,(ForkSites.site 57).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c8492c28afe909291) 0 s 22 t (by exact @c14b95ab3019d0dca) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s57coreCost t≤1 := by unfold s57coreCost; omega
    exact s57pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c8492c28afe909291) 0 0 false) ForkWindow20.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow20.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8492c28afe909291) 0 0 true) ForkWindow21.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow21.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8492c28afe909291) 0 1 false) ForkWindow20.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow20.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8492c28afe909291) 0 1 true) ForkWindow21.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow21.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8492c28afe909291) 0 2 false) ForkWindow20.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow20.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8492c28afe909291) 0 2 true) ForkWindow21.g13
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow21.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8492c28afe909291) 0 3 false) ForkWindow20.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow20.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8492c28afe909291) 0 3 true) ForkWindow21.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow21.case3) (by decide) S hs enough

theorem full58 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 58 q sign)
      (ForkSites.site 58).site.p (ForkSites.site 58).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9c8008e588f0271f) 12 true (edge c5f980b2a79ddcff0) 0 ⟨s58labels,by decide⟩
    ⟨(ForkSites.site 58).data.leaves,(ForkSites.site 58).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c5f980b2a79ddcff0) 0 s 22 t (by exact @c27f160de777ecac8) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s58coreCost t≤1 := by unfold s58coreCost; omega
    exact s58pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c5f980b2a79ddcff0) 0 0 false) ForkWindow21.g26
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow21.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5f980b2a79ddcff0) 0 0 true) ForkWindow21.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow21.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5f980b2a79ddcff0) 0 1 false) ForkWindow21.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow21.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5f980b2a79ddcff0) 0 1 true) ForkWindow21.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow21.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5f980b2a79ddcff0) 0 2 false) ForkWindow21.g33
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow21.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5f980b2a79ddcff0) 0 2 true) ForkWindow21.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow21.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5f980b2a79ddcff0) 0 3 false) ForkWindow21.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow21.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5f980b2a79ddcff0) 0 3 true) ForkWindow21.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow21.case11) (by decide) S hs enough

theorem full59 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 59 q sign)
      (ForkSites.site 59).site.p (ForkSites.site 59).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c33015439cdc035d6) 12 true (edge c1506fa25ce83e12d) 0 ⟨s59labels,by decide⟩
    ⟨(ForkSites.site 59).data.leaves,(ForkSites.site 59).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c1506fa25ce83e12d) 0 s 22 t (by exact @c6bfa8a72184e20f4) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s59coreCost t≤1 := by unfold s59coreCost; omega
    exact s59pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c1506fa25ce83e12d) 0 0 false) ForkWindow21.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow21.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1506fa25ce83e12d) 0 0 true) ForkWindow22.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow22.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1506fa25ce83e12d) 0 1 false) ForkWindow21.g54
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow21.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1506fa25ce83e12d) 0 1 true) ForkWindow22.g18
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow22.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1506fa25ce83e12d) 0 2 false) ForkWindow22.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow22.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1506fa25ce83e12d) 0 2 true) ForkWindow22.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow22.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1506fa25ce83e12d) 0 3 false) ForkWindow22.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow22.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1506fa25ce83e12d) 0 3 true) ForkWindow22.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow22.case5) (by decide) S hs enough

theorem full60 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 60 q sign)
      (ForkSites.site 60).site.p (ForkSites.site 60).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c4f2e55b7a784c25f) 9 true (edge c0c0bdf5b0ff89431) 0 ⟨s60labels,by decide⟩
    ⟨(ForkSites.site 60).data.leaves,(ForkSites.site 60).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c0c0bdf5b0ff89431) 0 s 22 t (by exact @c3853a01911ff3775) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s60coreCost t≤1 := by unfold s60coreCost; omega
    exact s60pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c0c0bdf5b0ff89431) 0 0 false) ForkWindow22.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow22.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0c0bdf5b0ff89431) 0 0 true) ForkWindow22.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow22.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0c0bdf5b0ff89431) 0 1 false) ForkWindow22.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow22.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0c0bdf5b0ff89431) 0 1 true) ForkWindow22.g46
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow22.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0c0bdf5b0ff89431) 0 2 false) ForkWindow22.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow22.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0c0bdf5b0ff89431) 0 2 true) ForkWindow22.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow22.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0c0bdf5b0ff89431) 0 3 false) ForkWindow22.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow22.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0c0bdf5b0ff89431) 0 3 true) ForkWindow22.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow22.case13) (by decide) S hs enough

theorem full61 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 61 q sign)
      (ForkSites.site 61).site.p (ForkSites.site 61).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c25aba550ec47c7db) 9 true (edge c3327957577f5c7a5) 0 ⟨s61labels,by decide⟩
    ⟨(ForkSites.site 61).data.leaves,(ForkSites.site 61).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c3327957577f5c7a5) 0 s 22 t (by exact @cd6ca3a855b3f984c) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s61coreCost t≤1 := by unfold s61coreCost; omega
    exact s61pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c3327957577f5c7a5) 0 0 false) ForkWindow23.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow23.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c3327957577f5c7a5) 0 0 true) ForkWindow23.g18
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow23.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c3327957577f5c7a5) 0 1 false) ForkWindow23.g1
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow23.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c3327957577f5c7a5) 0 1 true) ForkWindow23.g21
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow23.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c3327957577f5c7a5) 0 2 false) ForkWindow23.g2
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow23.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c3327957577f5c7a5) 0 2 true) ForkWindow23.g26
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow23.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c3327957577f5c7a5) 0 3 false) ForkWindow23.g12
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow23.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c3327957577f5c7a5) 0 3 true) ForkWindow23.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow23.case7) (by decide) S hs enough

theorem full62 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 62 q sign)
      (ForkSites.site 62).site.p (ForkSites.site 62).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ceb3c105be85a9db3) 9 true (edge c0d58b0047afa316c) 0 ⟨s62labels,by decide⟩
    ⟨(ForkSites.site 62).data.leaves,(ForkSites.site 62).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c0d58b0047afa316c) 0 s 22 t (by exact @c937b1ad215f22fba) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s62coreCost t≤1 := by unfold s62coreCost; omega
    exact s62pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c0d58b0047afa316c) 0 0 false) ForkWindow23.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow23.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0d58b0047afa316c) 0 0 true) ForkWindow23.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow23.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0d58b0047afa316c) 0 1 false) ForkWindow23.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow23.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0d58b0047afa316c) 0 1 true) ForkWindow23.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow23.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0d58b0047afa316c) 0 2 false) ForkWindow23.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow23.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0d58b0047afa316c) 0 2 true) ForkWindow24.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow24.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0d58b0047afa316c) 0 3 false) ForkWindow23.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow23.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0d58b0047afa316c) 0 3 true) ForkWindow24.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow24.case1) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
