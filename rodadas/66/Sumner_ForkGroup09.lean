import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow24
import Sumner_ForkWindow25
import Sumner_ForkWindow26
import Sumner_ForkWindow27

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full63 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 63 q sign)
      (ForkSites.site 63).site.p (ForkSites.site 63).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c40d7dbe591b672a4) 9 true (edge cceaead147171f756) 0 ⟨s63labels,by decide⟩
    ⟨(ForkSites.site 63).data.leaves,(ForkSites.site 63).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge cceaead147171f756) 0 s 21 t (by exact @c9ee0ed5681ca9234) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s63coreCost t≤1 := by unfold s63coreCost; omega
    exact s63pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cceaead147171f756) 0 0 false) ForkWindow24.g12
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow24.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cceaead147171f756) 0 0 true) ForkWindow24.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow24.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cceaead147171f756) 0 1 false) ForkWindow24.g16
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow24.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cceaead147171f756) 0 1 true) ForkWindow24.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow24.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cceaead147171f756) 0 2 false) ForkWindow24.g21
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow24.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cceaead147171f756) 0 2 true) ForkWindow24.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow24.case7) (by decide) S hs enough

theorem full64 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 64 q sign)
      (ForkSites.site 64).site.p (ForkSites.site 64).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c8f2283c0d172506b) 9 true (edge c27421a4b97358ed8) 0 ⟨s64labels,by decide⟩
    ⟨(ForkSites.site 64).data.leaves,(ForkSites.site 64).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c27421a4b97358ed8) 0 s 22 t (by exact @c354b5518abf356b8) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s64coreCost t≤1 := by unfold s64coreCost; omega
    exact s64pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c27421a4b97358ed8) 0 0 false) ForkWindow24.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow24.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27421a4b97358ed8) 0 0 true) ForkWindow24.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow24.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27421a4b97358ed8) 0 1 false) ForkWindow24.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow24.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27421a4b97358ed8) 0 1 true) ForkWindow24.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow24.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27421a4b97358ed8) 0 2 false) ForkWindow24.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow24.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27421a4b97358ed8) 0 2 true) ForkWindow25.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow25.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27421a4b97358ed8) 0 3 false) ForkWindow24.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow24.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27421a4b97358ed8) 0 3 true) ForkWindow25.g7
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow25.case1) (by decide) S hs enough

theorem full65 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 65 q sign)
      (ForkSites.site 65).site.p (ForkSites.site 65).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cc5ed544616ec76d3) 9 true (edge c625e8cfaee36c67e) 0 ⟨s65labels,by decide⟩
    ⟨(ForkSites.site 65).data.leaves,(ForkSites.site 65).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c625e8cfaee36c67e) 0 s 21 t (by exact @c7de0ebd49174d759) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s65coreCost t≤1 := by unfold s65coreCost; omega
    exact s65pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c625e8cfaee36c67e) 0 0 false) ForkWindow25.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow25.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c625e8cfaee36c67e) 0 0 true) ForkWindow25.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow25.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c625e8cfaee36c67e) 0 1 false) ForkWindow25.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow25.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c625e8cfaee36c67e) 0 1 true) ForkWindow25.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow25.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c625e8cfaee36c67e) 0 2 false) ForkWindow25.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow25.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c625e8cfaee36c67e) 0 2 true) ForkWindow25.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow25.case7) (by decide) S hs enough

theorem full66 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 66 q sign)
      (ForkSites.site 66).site.p (ForkSites.site 66).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c2b30ac6118967297) 8 true (edge c636f4c9ca02a77ed) 7 ⟨s66labels,by decide⟩
    ⟨(ForkSites.site 66).data.leaves,(ForkSites.site 66).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c636f4c9ca02a77ed) 7 s 22 t (by exact @ce5ce62fe9a40ba57) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s66coreCost t≤1 := by unfold s66coreCost; omega
    exact s66pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c636f4c9ca02a77ed) 7 0 false) ForkWindow25.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow25.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c636f4c9ca02a77ed) 7 0 true) ForkWindow25.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow25.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c636f4c9ca02a77ed) 7 1 false) ForkWindow25.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow25.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c636f4c9ca02a77ed) 7 1 true) ForkWindow25.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow25.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c636f4c9ca02a77ed) 7 2 false) ForkWindow25.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow25.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c636f4c9ca02a77ed) 7 2 true) ForkWindow26.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow26.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c636f4c9ca02a77ed) 7 3 false) ForkWindow25.g46
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow25.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c636f4c9ca02a77ed) 7 3 true) ForkWindow26.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow26.case1) (by decide) S hs enough

theorem full67 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 67 q sign)
      (ForkSites.site 67).site.p (ForkSites.site 67).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cf15e88f92b5519f3) 8 true (edge c2737c131aef2ca3e) 7 ⟨s67labels,by decide⟩
    ⟨(ForkSites.site 67).data.leaves,(ForkSites.site 67).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c2737c131aef2ca3e) 7 s 22 t (by exact @c9f6ed4013f9e3745) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s67coreCost t≤1 := by unfold s67coreCost; omega
    exact s67pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c2737c131aef2ca3e) 7 0 false) ForkWindow26.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow26.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2737c131aef2ca3e) 7 0 true) ForkWindow26.g18
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow26.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2737c131aef2ca3e) 7 1 false) ForkWindow26.g10
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow26.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2737c131aef2ca3e) 7 1 true) ForkWindow26.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow26.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2737c131aef2ca3e) 7 2 false) ForkWindow26.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow26.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2737c131aef2ca3e) 7 2 true) ForkWindow26.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow26.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2737c131aef2ca3e) 7 3 false) ForkWindow26.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow26.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2737c131aef2ca3e) 7 3 true) ForkWindow26.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow26.case9) (by decide) S hs enough

theorem full68 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 68 q sign)
      (ForkSites.site 68).site.p (ForkSites.site 68).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9471b4461b66227a) 8 true (edge c16a21055753ceb88) 7 ⟨s68labels,by decide⟩
    ⟨(ForkSites.site 68).data.leaves,(ForkSites.site 68).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c16a21055753ceb88) 7 s 22 t (by exact @ccf785785e876dee8) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s68coreCost t≤1 := by unfold s68coreCost; omega
    exact s68pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c16a21055753ceb88) 7 0 false) ForkWindow26.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow26.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c16a21055753ceb88) 7 0 true) ForkWindow27.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow27.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c16a21055753ceb88) 7 1 false) ForkWindow26.g43
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow26.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c16a21055753ceb88) 7 1 true) ForkWindow27.g4
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow27.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c16a21055753ceb88) 7 2 false) ForkWindow26.g60
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow26.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c16a21055753ceb88) 7 2 true) ForkWindow27.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow27.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c16a21055753ceb88) 7 3 false) ForkWindow26.g63
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow26.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c16a21055753ceb88) 7 3 true) ForkWindow27.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow27.case3) (by decide) S hs enough

theorem full69 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 69 q sign)
      (ForkSites.site 69).site.p (ForkSites.site 69).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c1a16266e588232f2) 8 true (edge c249617d152dc9935) 7 ⟨s69labels,by decide⟩
    ⟨(ForkSites.site 69).data.leaves,(ForkSites.site 69).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c249617d152dc9935) 7 s 20 t (by exact @c40769176dd42c804) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s69coreCost t≤1 := by unfold s69coreCost; omega
    exact s69pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c249617d152dc9935) 7 0 false) ForkWindow27.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow27.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c249617d152dc9935) 7 0 true) ForkWindow27.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow27.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c249617d152dc9935) 7 1 false) ForkWindow27.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow27.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c249617d152dc9935) 7 1 true) ForkWindow27.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow27.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c249617d152dc9935) 7 2 false) ForkWindow27.g16
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow27.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c249617d152dc9935) 7 2 true) ForkWindow27.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow27.case9) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
