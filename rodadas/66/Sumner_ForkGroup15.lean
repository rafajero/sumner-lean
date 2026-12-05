import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow39
import Sumner_ForkWindow40
import Sumner_ForkWindow41
import Sumner_ForkWindow42

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full105 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 105 q sign)
      (ForkSites.site 105).site.p (ForkSites.site 105).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c56a6e71f0eecb950) 2 false (edge c051198d31f39f185) 1 ⟨s105labels,by decide⟩
    ⟨(ForkSites.site 105).data.leaves,(ForkSites.site 105).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c051198d31f39f185) 1 s 21 t (by exact @c47cdbd7d0458cf87) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s105coreCost t≤1 := by unfold s105coreCost; omega
    exact s105pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c051198d31f39f185) 1 0 false) ForkWindow39.g70
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow39.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c051198d31f39f185) 1 0 true) ForkWindow39.g78
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow39.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c051198d31f39f185) 1 1 false) ForkWindow39.g74
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow39.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c051198d31f39f185) 1 1 true) ForkWindow39.g80
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow39.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c051198d31f39f185) 1 2 false) ForkWindow39.g76
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow39.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c051198d31f39f185) 1 2 true) ForkWindow39.g82
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow39.case11) (by decide) S hs enough

theorem full106 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 106 q sign)
      (ForkSites.site 106).site.p (ForkSites.site 106).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cb61b00cc9eb67493) 2 false (edge c2bace745ad1049ea) 1 ⟨s106labels,by decide⟩
    ⟨(ForkSites.site 106).data.leaves,(ForkSites.site 106).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c2bace745ad1049ea) 1 s 20 t (by exact @c889388a428aabbc2) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s106coreCost t≤1 := by unfold s106coreCost; omega
    exact s106pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c2bace745ad1049ea) 1 0 false) ForkWindow39.g84
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow39.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2bace745ad1049ea) 1 0 true) ForkWindow40.g1
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow40.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2bace745ad1049ea) 1 1 false) ForkWindow39.g85
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow39.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2bace745ad1049ea) 1 1 true) ForkWindow40.g2
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow40.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2bace745ad1049ea) 1 2 false) ForkWindow40.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow40.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2bace745ad1049ea) 1 2 true) ForkWindow40.g3
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow40.case3) (by decide) S hs enough

theorem full107 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 107 q sign)
      (ForkSites.site 107).site.p (ForkSites.site 107).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cb61b00cc9eb67493) 12 true (edge cb6e597e953746753) 0 ⟨s107labels,by decide⟩
    ⟨(ForkSites.site 107).data.leaves,(ForkSites.site 107).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cb6e597e953746753) 0 s 20 t (by exact @ce642308bd1999bf5) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s107coreCost t≤1 := by unfold s107coreCost; omega
    exact s107pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cb6e597e953746753) 0 0 false) ForkWindow40.g4
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow40.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb6e597e953746753) 0 0 true) ForkWindow40.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow40.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb6e597e953746753) 0 1 false) ForkWindow40.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow40.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb6e597e953746753) 0 1 true) ForkWindow40.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow40.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb6e597e953746753) 0 2 false) ForkWindow40.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow40.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb6e597e953746753) 0 2 true) ForkWindow40.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow40.case9) (by decide) S hs enough

theorem full108 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 108 q sign)
      (ForkSites.site 108).site.p (ForkSites.site 108).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cb0d6459fdaad2512) 12 true (edge c158487cc9ef061db) 0 ⟨s108labels,by decide⟩
    ⟨(ForkSites.site 108).data.leaves,(ForkSites.site 108).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge c158487cc9ef061db) 0 s 21 t (by exact @cb43e9c01543959ae) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s108coreCost t≤1 := by unfold s108coreCost; omega
    exact s108pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c158487cc9ef061db) 0 0 false) ForkWindow40.g50
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow40.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c158487cc9ef061db) 0 0 true) ForkWindow40.g56
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow40.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c158487cc9ef061db) 0 1 false) ForkWindow40.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow40.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c158487cc9ef061db) 0 1 true) ForkWindow41.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow41.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c158487cc9ef061db) 0 2 false) ForkWindow40.g52
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow40.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c158487cc9ef061db) 0 2 true) ForkWindow41.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow41.case1) (by decide) S hs enough

theorem full109 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 109 q sign)
      (ForkSites.site 109).site.p (ForkSites.site 109).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c002d60b1115d3a06) 12 true (edge c9c26324fd1f6da96) 0 ⟨s109labels,by decide⟩
    ⟨(ForkSites.site 109).data.leaves,(ForkSites.site 109).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c9c26324fd1f6da96) 0 s 22 t (by exact @c18a047d44d580572) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s109coreCost t≤1 := by unfold s109coreCost; omega
    exact s109pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c9c26324fd1f6da96) 0 0 false) ForkWindow41.g35
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow41.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9c26324fd1f6da96) 0 0 true) ForkWindow41.g50
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow41.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9c26324fd1f6da96) 0 1 false) ForkWindow41.g37
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow41.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9c26324fd1f6da96) 0 1 true) ForkWindow41.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow41.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9c26324fd1f6da96) 0 2 false) ForkWindow41.g41
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow41.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9c26324fd1f6da96) 0 2 true) ForkWindow41.g54
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow41.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9c26324fd1f6da96) 0 3 false) ForkWindow41.g46
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow41.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c9c26324fd1f6da96) 0 3 true) ForkWindow41.g57
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow41.case9) (by decide) S hs enough

theorem full110 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 110 q sign)
      (ForkSites.site 110).site.p (ForkSites.site 110).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cd969ad7c89f13183) 8 true (edge c0021955d27fb4c84) 0 ⟨s110labels,by decide⟩
    ⟨(ForkSites.site 110).data.leaves,(ForkSites.site 110).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c0021955d27fb4c84) 0 s 20 t (by exact @cd3c3250f3062feeb) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s110coreCost t≤1 := by unfold s110coreCost; omega
    exact s110pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 0 false) ForkWindow41.g60
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow41.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 0 true) ForkWindow41.g65
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow41.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 1 false) ForkWindow41.g61
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow41.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 1 true) ForkWindow42.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow42.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 2 false) ForkWindow41.g62
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow41.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 2 true) ForkWindow42.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow42.case1) (by decide) S hs enough

theorem full111 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 111 q sign)
      (ForkSites.site 111).site.p (ForkSites.site 111).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cd969ad7c89f13183) 12 true (edge c0021955d27fb4c84) 0 ⟨s111labels,by decide⟩
    ⟨(ForkSites.site 111).data.leaves,(ForkSites.site 111).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c0021955d27fb4c84) 0 s 20 t (by exact @cd3c3250f3062feeb) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s111coreCost t≤1 := by unfold s111coreCost; omega
    exact s111pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 0 false) ForkWindow41.g60
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow41.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 0 true) ForkWindow41.g65
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow41.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 1 false) ForkWindow41.g61
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow41.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 1 true) ForkWindow42.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow42.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 2 false) ForkWindow41.g62
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow41.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c0021955d27fb4c84) 0 2 true) ForkWindow42.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow42.case1) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
