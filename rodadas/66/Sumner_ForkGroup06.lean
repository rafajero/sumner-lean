import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow13
import Sumner_ForkWindow14
import Sumner_ForkWindow15
import Sumner_ForkWindow16
import Sumner_ForkWindow17

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full42 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 42 q sign)
      (ForkSites.site 42).site.p (ForkSites.site 42).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cd2e8a4437a3ac5c9) 12 true (edge c0b59bc8fe857233a) 11 ⟨s42labels,by decide⟩
    ⟨(ForkSites.site 42).data.leaves,(ForkSites.site 42).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c0b59bc8fe857233a) 11 s 20 t (by exact @c2eac77efd65f8560) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s42coreCost t≤1 := by unfold s42coreCost; omega
    exact s42pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c0b59bc8fe857233a) 11 0 false) ForkWindow13.g56
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow13.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0b59bc8fe857233a) 11 0 true) ForkWindow13.g63
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow13.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0b59bc8fe857233a) 11 1 false) ForkWindow13.g57
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow13.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0b59bc8fe857233a) 11 1 true) ForkWindow14.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow14.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0b59bc8fe857233a) 11 2 false) ForkWindow13.g58
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow13.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0b59bc8fe857233a) 11 2 true) ForkWindow14.g13
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow14.case1) (by decide) S hs enough

theorem full43 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 43 q sign)
      (ForkSites.site 43).site.p (ForkSites.site 43).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c7af033b912791a92) 12 true (edge c7679d6d837ea0dcb) 11 ⟨s43labels,by decide⟩
    ⟨(ForkSites.site 43).data.leaves,(ForkSites.site 43).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c7679d6d837ea0dcb) 11 s 20 t (by exact @cb9a01bae61eaeb5e) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s43coreCost t≤1 := by unfold s43coreCost; omega
    exact s43pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c7679d6d837ea0dcb) 11 0 false) ForkWindow14.g18
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow14.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7679d6d837ea0dcb) 11 0 true) ForkWindow14.g65
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow14.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7679d6d837ea0dcb) 11 1 false) ForkWindow14.g40
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow14.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7679d6d837ea0dcb) 11 1 true) ForkWindow14.g74
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow14.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7679d6d837ea0dcb) 11 2 false) ForkWindow14.g60
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow14.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7679d6d837ea0dcb) 11 2 true) ForkWindow14.g79
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow14.case7) (by decide) S hs enough

theorem full44 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 44 q sign)
      (ForkSites.site 44).site.p (ForkSites.site 44).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cbffe651c65305c80) 12 true (edge c887a61ff125d5d62) 11 ⟨s44labels,by decide⟩
    ⟨(ForkSites.site 44).data.leaves,(ForkSites.site 44).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c887a61ff125d5d62) 11 s 22 t (by exact @c970a5ae0c2127b13) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s44coreCost t≤1 := by unfold s44coreCost; omega
    exact s44pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c887a61ff125d5d62) 11 0 false) ForkWindow14.g83
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow14.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c887a61ff125d5d62) 11 0 true) ForkWindow14.g92
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow14.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c887a61ff125d5d62) 11 1 false) ForkWindow14.g84
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow14.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c887a61ff125d5d62) 11 1 true) ForkWindow14.g94
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow14.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c887a61ff125d5d62) 11 2 false) ForkWindow14.g85
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow14.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c887a61ff125d5d62) 11 2 true) ForkWindow15.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow15.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c887a61ff125d5d62) 11 3 false) ForkWindow14.g89
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow14.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c887a61ff125d5d62) 11 3 true) ForkWindow15.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow15.case1) (by decide) S hs enough

theorem full45 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 45 q sign)
      (ForkSites.site 45).site.p (ForkSites.site 45).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c7020a41d88e61879) 12 true (edge ca49ed4195f423b48) 11 ⟨s45labels,by decide⟩
    ⟨(ForkSites.site 45).data.leaves,(ForkSites.site 45).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge ca49ed4195f423b48) 11 s 21 t (by exact @c986b1c23077574b2) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s45coreCost t≤1 := by unfold s45coreCost; omega
    exact s45pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge ca49ed4195f423b48) 11 0 false) ForkWindow15.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow15.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ca49ed4195f423b48) 11 0 true) ForkWindow15.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow15.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ca49ed4195f423b48) 11 1 false) ForkWindow15.g10
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow15.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ca49ed4195f423b48) 11 1 true) ForkWindow15.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow15.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ca49ed4195f423b48) 11 2 false) ForkWindow15.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow15.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ca49ed4195f423b48) 11 2 true) ForkWindow15.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow15.case7) (by decide) S hs enough

theorem full46 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 46 q sign)
      (ForkSites.site 46).site.p (ForkSites.site 46).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c463611812f963506) 12 true (edge c7774c108142d08fe) 11 ⟨s46labels,by decide⟩
    ⟨(ForkSites.site 46).data.leaves,(ForkSites.site 46).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c7774c108142d08fe) 11 s 20 t (by exact @c931c77baddb88eb7) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s46coreCost t≤1 := by unfold s46coreCost; omega
    exact s46pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c7774c108142d08fe) 11 0 false) ForkWindow15.g21
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow15.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7774c108142d08fe) 11 0 true) ForkWindow15.g53
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow15.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7774c108142d08fe) 11 1 false) ForkWindow15.g32
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow15.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7774c108142d08fe) 11 1 true) ForkWindow15.g67
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow15.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7774c108142d08fe) 11 2 false) ForkWindow15.g49
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow15.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c7774c108142d08fe) 11 2 true) ForkWindow15.g76
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow15.case13) (by decide) S hs enough

theorem full47 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 47 q sign)
      (ForkSites.site 47).site.p (ForkSites.site 47).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c1db5260a2eb2f324) 12 true (edge c8e5cb27eda418e17) 11 ⟨s47labels,by decide⟩
    ⟨(ForkSites.site 47).data.leaves,(ForkSites.site 47).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c8e5cb27eda418e17) 11 s 22 t (by exact @c23a0c2ad1adc3052) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s47coreCost t≤1 := by unfold s47coreCost; omega
    exact s47pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c8e5cb27eda418e17) 11 0 false) ForkWindow16.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow16.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8e5cb27eda418e17) 11 0 true) ForkWindow16.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow16.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8e5cb27eda418e17) 11 1 false) ForkWindow16.g4
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow16.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8e5cb27eda418e17) 11 1 true) ForkWindow16.g16
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow16.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8e5cb27eda418e17) 11 2 false) ForkWindow16.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow16.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8e5cb27eda418e17) 11 2 true) ForkWindow16.g19
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow16.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8e5cb27eda418e17) 11 3 false) ForkWindow16.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow16.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c8e5cb27eda418e17) 11 3 true) ForkWindow16.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow16.case7) (by decide) S hs enough

theorem full48 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 48 q sign)
      (ForkSites.site 48).site.p (ForkSites.site 48).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c15908ae6848d2539) 12 true (edge cc4ad592b83dc5504) 11 ⟨s48labels,by decide⟩
    ⟨(ForkSites.site 48).data.leaves,(ForkSites.site 48).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge cc4ad592b83dc5504) 11 s 22 t (by exact @cb6ab2b2e16db4b9f) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s48coreCost t≤1 := by unfold s48coreCost; omega
    exact s48pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cc4ad592b83dc5504) 11 0 false) ForkWindow16.g25
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow16.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc4ad592b83dc5504) 11 0 true) ForkWindow16.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow16.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc4ad592b83dc5504) 11 1 false) ForkWindow16.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow16.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc4ad592b83dc5504) 11 1 true) ForkWindow16.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow16.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc4ad592b83dc5504) 11 2 false) ForkWindow16.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow16.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc4ad592b83dc5504) 11 2 true) ForkWindow17.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow17.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc4ad592b83dc5504) 11 3 false) ForkWindow16.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow16.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cc4ad592b83dc5504) 11 3 true) ForkWindow17.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow17.case1) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
