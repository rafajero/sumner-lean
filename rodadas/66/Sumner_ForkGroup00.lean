import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow00
import Sumner_ForkWindow01

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full0 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 0 q sign)
      (ForkSites.site 0).site.p (ForkSites.site 0).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6e3aef26e7d01523) 12 true (edge c65efccb4bcdfd319) 11 ⟨s0labels,by decide⟩
    ⟨(ForkSites.site 0).data.leaves,(ForkSites.site 0).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c65efccb4bcdfd319) 11 s 22 t (by exact @c81d90627482e3008) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s0coreCost t≤1 := by unfold s0coreCost; omega
    exact s0pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c65efccb4bcdfd319) 11 0 false) ForkWindow00.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow00.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c65efccb4bcdfd319) 11 0 true) ForkWindow00.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow00.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c65efccb4bcdfd319) 11 1 false) ForkWindow00.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow00.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c65efccb4bcdfd319) 11 1 true) ForkWindow00.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow00.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c65efccb4bcdfd319) 11 2 false) ForkWindow00.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow00.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c65efccb4bcdfd319) 11 2 true) ForkWindow00.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow00.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c65efccb4bcdfd319) 11 3 false) ForkWindow00.g24
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow00.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c65efccb4bcdfd319) 11 3 true) ForkWindow00.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow00.case7) (by decide) S hs enough

theorem full1 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 1 q sign)
      (ForkSites.site 1).site.p (ForkSites.site 1).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c0c10ec930310bd15) 8 false (edge c6ab5f2e5bfc47e6b) 0 ⟨s1labels,by decide⟩
    ⟨(ForkSites.site 1).data.leaves,(ForkSites.site 1).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 19≤15+2*t
  · apply ThreeFork.tail (edge c6ab5f2e5bfc47e6b) 0 s 19 t (by exact @cfcff6206f887b1cc) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s1coreCost t≤1 := by unfold s1coreCost; split <;> omega
    exact s1pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c6ab5f2e5bfc47e6b) 0 0 false) ForkWindow00.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow00.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ab5f2e5bfc47e6b) 0 0 true) ForkWindow00.g68
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow00.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ab5f2e5bfc47e6b) 0 1 false) ForkWindow00.g59
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow00.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c6ab5f2e5bfc47e6b) 0 1 true) ForkWindow00.g77
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow00.case11) (by decide) S hs enough

theorem full2 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 2 q sign)
      (ForkSites.site 2).site.p (ForkSites.site 2).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c0c10ec930310bd15) 12 true (edge cd2168987b331593a) 0 ⟨s2labels,by decide⟩
    ⟨(ForkSites.site 2).data.leaves,(ForkSites.site 2).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 16≤15+2*t
  · apply ThreeFork.tail (edge cd2168987b331593a) 0 s 16 t (by exact @ca4ef6e1c3bfe1dfd) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s2coreCost t≤1 := by unfold s2coreCost; omega
    exact s2pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 := by omega
    rcases choices with rfl; cases s
    · exact SingleCatalog.placed (Proto (edge cd2168987b331593a) 0 0 false) ForkWindow00.g85
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow00.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd2168987b331593a) 0 0 true) ForkWindow00.g106
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow00.case13) (by decide) S hs enough

theorem full3 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 3 q sign)
      (ForkSites.site 3).site.p (ForkSites.site 3).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9cf4c5c71e9cc0c3) 8 false (edge c2658c7c529017485) 0 ⟨s3labels,by decide⟩
    ⟨(ForkSites.site 3).data.leaves,(ForkSites.site 3).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 19≤15+2*t
  · apply ThreeFork.tail (edge c2658c7c529017485) 0 s 19 t (by exact @cbe104e435567be6e) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s3coreCost t≤1 := by unfold s3coreCost; omega
    exact s3pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c2658c7c529017485) 0 0 false) ForkWindow01.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow01.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2658c7c529017485) 0 0 true) ForkWindow01.g2
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow01.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2658c7c529017485) 0 1 false) ForkWindow01.g1
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow01.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2658c7c529017485) 0 1 true) ForkWindow01.g3
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow01.case3) (by decide) S hs enough

theorem full4 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 4 q sign)
      (ForkSites.site 4).site.p (ForkSites.site 4).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9cf4c5c71e9cc0c3) 12 true (edge c38483c55391eeabe) 0 ⟨s4labels,by decide⟩
    ⟨(ForkSites.site 4).data.leaves,(ForkSites.site 4).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 17≤15+2*t
  · apply ThreeFork.tail (edge c38483c55391eeabe) 0 s 17 t (by exact @c69cb0989800dc62b) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s4coreCost t≤1 := by unfold s4coreCost; omega
    exact s4pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 := by omega
    rcases choices with rfl; cases s
    · exact SingleCatalog.placed (Proto (edge c38483c55391eeabe) 0 0 false) ForkWindow01.g4
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow01.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c38483c55391eeabe) 0 0 true) ForkWindow01.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow01.case5) (by decide) S hs enough

theorem full5 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 5 q sign)
      (ForkSites.site 5).site.p (ForkSites.site 5).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cfc24130867a3bf99) 12 true (edge c5b6959940f20ea2a) 0 ⟨s5labels,by decide⟩
    ⟨(ForkSites.site 5).data.leaves,(ForkSites.site 5).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 18≤15+2*t
  · apply ThreeFork.tail (edge c5b6959940f20ea2a) 0 s 18 t (by exact @c4b8bf982d73145d3) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s5coreCost t≤1 := by unfold s5coreCost; omega
    exact s5pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c5b6959940f20ea2a) 0 0 false) ForkWindow01.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow01.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5b6959940f20ea2a) 0 0 true) ForkWindow01.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow01.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5b6959940f20ea2a) 0 1 false) ForkWindow01.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow01.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5b6959940f20ea2a) 0 1 true) ForkWindow01.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow01.case9) (by decide) S hs enough

theorem full6 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 6 q sign)
      (ForkSites.site 6).site.p (ForkSites.site 6).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6a19cc5c958ef656) 8 false (edge c2e18986bb6a172cc) 0 ⟨s6labels,by decide⟩
    ⟨(ForkSites.site 6).data.leaves,(ForkSites.site 6).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 19≤15+2*t
  · apply ThreeFork.tail (edge c2e18986bb6a172cc) 0 s 19 t (by exact @cffd80ef1d684a78a) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s6coreCost t≤1 := by unfold s6coreCost; omega
    exact s6pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c2e18986bb6a172cc) 0 0 false) ForkWindow01.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow01.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2e18986bb6a172cc) 0 0 true) ForkWindow01.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow01.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2e18986bb6a172cc) 0 1 false) ForkWindow01.g40
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow01.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2e18986bb6a172cc) 0 1 true) ForkWindow01.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow01.case13) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
