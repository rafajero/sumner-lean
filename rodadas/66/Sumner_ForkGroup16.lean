import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow42
import Sumner_ForkWindow43
import Sumner_ForkWindow44

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full112 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 112 q sign)
      (ForkSites.site 112).site.p (ForkSites.site 112).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c41a1000158cb117f) 12 true (edge c7d3793fbc659d49c) 0 ⟨s112labels,by decide⟩
    ⟨(ForkSites.site 112).data.leaves,(ForkSites.site 112).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c7d3793fbc659d49c) 0 s 22 t (by exact @c13b89d0832e50336) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s112coreCost t≤1 := by unfold s112coreCost; omega
    exact s112pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c7d3793fbc659d49c) 0 0 false) ForkWindow42.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow42.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7d3793fbc659d49c) 0 0 true) ForkWindow42.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow42.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7d3793fbc659d49c) 0 1 false) ForkWindow42.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow42.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7d3793fbc659d49c) 0 1 true) ForkWindow42.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow42.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7d3793fbc659d49c) 0 2 false) ForkWindow42.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow42.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7d3793fbc659d49c) 0 2 true) ForkWindow42.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow42.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7d3793fbc659d49c) 0 3 false) ForkWindow42.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow42.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7d3793fbc659d49c) 0 3 true) ForkWindow42.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow42.case9) (by decide) S hs enough

theorem full113 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 113 q sign)
      (ForkSites.site 113).site.p (ForkSites.site 113).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cd13cf47032ea45a0) 8 true (edge c7227072d43cd1b54) 0 ⟨s113labels,by decide⟩
    ⟨(ForkSites.site 113).data.leaves,(ForkSites.site 113).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c7227072d43cd1b54) 0 s 20 t (by exact @cc3ccc5233f850896) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s113coreCost t≤1 := by unfold s113coreCost; omega
    exact s113pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 0 false) ForkWindow42.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow42.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 0 true) ForkWindow42.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow42.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 1 false) ForkWindow42.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow42.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 1 true) ForkWindow43.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow43.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 2 false) ForkWindow42.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow42.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 2 true) ForkWindow43.g10
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow43.case1) (by decide) S hs enough

theorem full114 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 114 q sign)
      (ForkSites.site 114).site.p (ForkSites.site 114).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cd13cf47032ea45a0) 12 true (edge c7227072d43cd1b54) 0 ⟨s114labels,by decide⟩
    ⟨(ForkSites.site 114).data.leaves,(ForkSites.site 114).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c7227072d43cd1b54) 0 s 20 t (by exact @cc3ccc5233f850896) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s114coreCost t≤1 := by unfold s114coreCost; omega
    exact s114pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 0 false) ForkWindow42.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow42.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 0 true) ForkWindow42.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow42.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 1 false) ForkWindow42.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow42.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 1 true) ForkWindow43.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow43.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 2 false) ForkWindow42.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow42.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7227072d43cd1b54) 0 2 true) ForkWindow43.g10
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow43.case1) (by decide) S hs enough

theorem full115 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 115 q sign)
      (ForkSites.site 115).site.p (ForkSites.site 115).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c1544a59d58b56272) 12 true (edge c580575306a20aebe) 0 ⟨s115labels,by decide⟩
    ⟨(ForkSites.site 115).data.leaves,(ForkSites.site 115).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c580575306a20aebe) 0 s 22 t (by exact @c41b1573782f1c594) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s115coreCost t≤1 := by unfold s115coreCost; omega
    exact s115pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c580575306a20aebe) 0 0 false) ForkWindow43.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow43.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c580575306a20aebe) 0 0 true) ForkWindow43.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow43.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c580575306a20aebe) 0 1 false) ForkWindow43.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow43.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c580575306a20aebe) 0 1 true) ForkWindow43.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow43.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c580575306a20aebe) 0 2 false) ForkWindow43.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow43.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c580575306a20aebe) 0 2 true) ForkWindow43.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow43.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c580575306a20aebe) 0 3 false) ForkWindow43.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow43.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c580575306a20aebe) 0 3 true) ForkWindow43.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow43.case9) (by decide) S hs enough

theorem full116 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 116 q sign)
      (ForkSites.site 116).site.p (ForkSites.site 116).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c23db4e21bb41200c) 8 true (edge cb9c76107cb1cc822) 0 ⟨s116labels,by decide⟩
    ⟨(ForkSites.site 116).data.leaves,(ForkSites.site 116).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cb9c76107cb1cc822) 0 s 20 t (by exact @c244a831b4e9e6f96) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s116coreCost t≤1 := by unfold s116coreCost; omega
    exact s116pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 0 false) ForkWindow43.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow43.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 0 true) ForkWindow43.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow43.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 1 false) ForkWindow43.g46
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow43.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 1 true) ForkWindow44.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow44.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 2 false) ForkWindow43.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow43.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 2 true) ForkWindow44.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow44.case1) (by decide) S hs enough

theorem full117 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 117 q sign)
      (ForkSites.site 117).site.p (ForkSites.site 117).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c23db4e21bb41200c) 12 true (edge cb9c76107cb1cc822) 0 ⟨s117labels,by decide⟩
    ⟨(ForkSites.site 117).data.leaves,(ForkSites.site 117).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cb9c76107cb1cc822) 0 s 20 t (by exact @c244a831b4e9e6f96) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s117coreCost t≤1 := by unfold s117coreCost; omega
    exact s117pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 0 false) ForkWindow43.g44
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow43.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 0 true) ForkWindow43.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow43.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 1 false) ForkWindow43.g46
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow43.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 1 true) ForkWindow44.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow44.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 2 false) ForkWindow43.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow43.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb9c76107cb1cc822) 0 2 true) ForkWindow44.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow44.case1) (by decide) S hs enough

theorem full118 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 118 q sign)
      (ForkSites.site 118).site.p (ForkSites.site 118).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6a1b9a36ef085ae1) 12 true (edge cd4640ae04deffe64) 0 ⟨s118labels,by decide⟩
    ⟨(ForkSites.site 118).data.leaves,(ForkSites.site 118).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge cd4640ae04deffe64) 0 s 22 t (by exact @c4cd90abaaaae41c0) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s118coreCost t≤1 := by unfold s118coreCost; omega
    exact s118pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cd4640ae04deffe64) 0 0 false) ForkWindow44.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow44.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd4640ae04deffe64) 0 0 true) ForkWindow44.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow44.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd4640ae04deffe64) 0 1 false) ForkWindow44.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow44.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd4640ae04deffe64) 0 1 true) ForkWindow44.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow44.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd4640ae04deffe64) 0 2 false) ForkWindow44.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow44.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd4640ae04deffe64) 0 2 true) ForkWindow44.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow44.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd4640ae04deffe64) 0 3 false) ForkWindow44.g24
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow44.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd4640ae04deffe64) 0 3 true) ForkWindow44.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow44.case9) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
