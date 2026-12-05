import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow36
import Sumner_ForkWindow37
import Sumner_ForkWindow38
import Sumner_ForkWindow39

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full98 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 98 q sign)
      (ForkSites.site 98).site.p (ForkSites.site 98).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c056098cd0ff0f048) 7 true (edge ce3f9bac61ab73c7b) 2 ⟨s98labels,by decide⟩
    ⟨(ForkSites.site 98).data.leaves,(ForkSites.site 98).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge ce3f9bac61ab73c7b) 2 s 21 t (by exact @c51b5099c1a461c88) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s98coreCost t≤1 := by unfold s98coreCost; omega
    exact s98pruned t 1 small cap ZR hz (by omega)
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

theorem full99 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 99 q sign)
      (ForkSites.site 99).site.p (ForkSites.site 99).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cdd45e568a6628890) 7 true (edge c9ad4a177f8f2fad2) 1 ⟨s99labels,by decide⟩
    ⟨(ForkSites.site 99).data.leaves,(ForkSites.site 99).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c9ad4a177f8f2fad2) 1 s 22 t (by exact @c8d4eac271f14f9b5) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s99coreCost t≤1 := by unfold s99coreCost; omega
    exact s99pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c9ad4a177f8f2fad2) 1 0 false) ForkWindow36.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow36.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9ad4a177f8f2fad2) 1 0 true) ForkWindow36.g78
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow36.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9ad4a177f8f2fad2) 1 1 false) ForkWindow36.g59
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow36.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9ad4a177f8f2fad2) 1 1 true) ForkWindow36.g79
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow36.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9ad4a177f8f2fad2) 1 2 false) ForkWindow36.g71
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow36.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9ad4a177f8f2fad2) 1 2 true) ForkWindow36.g90
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow36.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9ad4a177f8f2fad2) 1 3 false) ForkWindow36.g75
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow36.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9ad4a177f8f2fad2) 1 3 true) ForkWindow36.g93
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow36.case13) (by decide) S hs enough

theorem full100 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 100 q sign)
      (ForkSites.site 100).site.p (ForkSites.site 100).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c5b05524c1d26c663) 7 true (edge c367f16fffa4e5c89) 1 ⟨s100labels,by decide⟩
    ⟨(ForkSites.site 100).data.leaves,(ForkSites.site 100).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c367f16fffa4e5c89) 1 s 21 t (by exact @c81b4ff59b7a8d299) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s100coreCost t≤1 := by unfold s100coreCost; omega
    exact s100pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c367f16fffa4e5c89) 1 0 false) ForkWindow37.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow37.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c367f16fffa4e5c89) 1 0 true) ForkWindow37.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow37.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c367f16fffa4e5c89) 1 1 false) ForkWindow37.g1
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow37.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c367f16fffa4e5c89) 1 1 true) ForkWindow37.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow37.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c367f16fffa4e5c89) 1 2 false) ForkWindow37.g2
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow37.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c367f16fffa4e5c89) 1 2 true) ForkWindow37.g33
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow37.case5) (by decide) S hs enough

theorem full101 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 101 q sign)
      (ForkSites.site 101).site.p (ForkSites.site 101).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c5b05524c1d26c663) 12 true (edge c18c7ad42125f47b1) 11 ⟨s101labels,by decide⟩
    ⟨(ForkSites.site 101).data.leaves,(ForkSites.site 101).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c18c7ad42125f47b1) 11 s 20 t (by exact @c350e10eb3aeec71c) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s101coreCost t≤1 := by unfold s101coreCost; omega
    exact s101pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c18c7ad42125f47b1) 11 0 false) ForkWindow37.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow37.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c18c7ad42125f47b1) 11 0 true) ForkWindow37.g48
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow37.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c18c7ad42125f47b1) 11 1 false) ForkWindow37.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow37.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c18c7ad42125f47b1) 11 1 true) ForkWindow37.g54
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow37.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c18c7ad42125f47b1) 11 2 false) ForkWindow37.g40
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow37.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c18c7ad42125f47b1) 11 2 true) ForkWindow37.g58
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow37.case11) (by decide) S hs enough

theorem full102 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 102 q sign)
      (ForkSites.site 102).site.p (ForkSites.site 102).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c02053c488708e79f) 12 false (edge c84d135e71c42620f) 11 ⟨s102labels,by decide⟩
    ⟨(ForkSites.site 102).data.leaves,(ForkSites.site 102).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c84d135e71c42620f) 11 s 22 t (by exact @c6f8cefe3b582f7ee) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s102coreCost t≤1 := by unfold s102coreCost; omega
    exact s102pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c84d135e71c42620f) 11 0 false) ForkWindow37.g63
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow37.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c84d135e71c42620f) 11 0 true) ForkWindow38.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow38.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c84d135e71c42620f) 11 1 false) ForkWindow37.g66
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow37.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c84d135e71c42620f) 11 1 true) ForkWindow38.g18
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow38.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c84d135e71c42620f) 11 2 false) ForkWindow38.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow38.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c84d135e71c42620f) 11 2 true) ForkWindow38.g24
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow38.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c84d135e71c42620f) 11 3 false) ForkWindow38.g10
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow38.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c84d135e71c42620f) 11 3 true) ForkWindow38.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow38.case5) (by decide) S hs enough

theorem full103 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 103 q sign)
      (ForkSites.site 103).site.p (ForkSites.site 103).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c4f158a2218526207) 2 false (edge c1c40d6ea5a7fc4c2) 1 ⟨s103labels,by decide⟩
    ⟨(ForkSites.site 103).data.leaves,(ForkSites.site 103).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c1c40d6ea5a7fc4c2) 1 s 22 t (by exact @cc30f7b8b535f5d37) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s103coreCost t≤1 := by unfold s103coreCost; omega
    exact s103pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c1c40d6ea5a7fc4c2) 1 0 false) ForkWindow38.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow38.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c40d6ea5a7fc4c2) 1 0 true) ForkWindow38.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow38.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c40d6ea5a7fc4c2) 1 1 false) ForkWindow38.g33
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow38.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c40d6ea5a7fc4c2) 1 1 true) ForkWindow38.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow38.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c40d6ea5a7fc4c2) 1 2 false) ForkWindow38.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow38.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c40d6ea5a7fc4c2) 1 2 true) ForkWindow38.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow38.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c40d6ea5a7fc4c2) 1 3 false) ForkWindow38.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow38.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c1c40d6ea5a7fc4c2) 1 3 true) ForkWindow38.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow38.case13) (by decide) S hs enough

theorem full104 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 104 q sign)
      (ForkSites.site 104).site.p (ForkSites.site 104).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c353dd986b1952a4e) 2 false (edge c23c26e447ae3a9fb) 1 ⟨s104labels,by decide⟩
    ⟨(ForkSites.site 104).data.leaves,(ForkSites.site 104).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c23c26e447ae3a9fb) 1 s 21 t (by exact @c2cba6db3152f223d) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s104coreCost t≤1 := by unfold s104coreCost; omega
    exact s104pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c23c26e447ae3a9fb) 1 0 false) ForkWindow39.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow39.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c23c26e447ae3a9fb) 1 0 true) ForkWindow39.g40
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow39.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c23c26e447ae3a9fb) 1 1 false) ForkWindow39.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow39.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c23c26e447ae3a9fb) 1 1 true) ForkWindow39.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow39.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c23c26e447ae3a9fb) 1 2 false) ForkWindow39.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow39.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c23c26e447ae3a9fb) 1 2 true) ForkWindow39.g62
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow39.case5) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
