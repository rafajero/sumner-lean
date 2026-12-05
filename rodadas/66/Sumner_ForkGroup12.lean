import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow31
import Sumner_ForkWindow32
import Sumner_ForkWindow33
import Sumner_ForkWindow34

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full84 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 84 q sign)
      (ForkSites.site 84).site.p (ForkSites.site 84).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c4a4f83caaf5b1981) 12 true (edge c623e142232f066d9) 7 ⟨s84labels,by decide⟩
    ⟨(ForkSites.site 84).data.leaves,(ForkSites.site 84).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 18≤15+2*t
  · apply ThreeFork.tail (edge c623e142232f066d9) 7 s 18 t (by exact @c5ae8c9051b713fa6) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s84coreCost t≤1 := by unfold s84coreCost; omega
    exact s84pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c623e142232f066d9) 7 0 false) ForkWindow31.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c623e142232f066d9) 7 0 true) ForkWindow32.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow32.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c623e142232f066d9) 7 1 false) ForkWindow31.g34
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow31.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c623e142232f066d9) 7 1 true) ForkWindow32.g12
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow32.case1) (by decide) S hs enough

theorem full85 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 85 q sign)
      (ForkSites.site 85).site.p (ForkSites.site 85).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c517a599fdc8655bc) 12 true (edge c4bbd57626deef569) 7 ⟨s85labels,by decide⟩
    ⟨(ForkSites.site 85).data.leaves,(ForkSites.site 85).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c4bbd57626deef569) 7 s 20 t (by exact @c29b432cee582281a) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s85coreCost t≤1 := by unfold s85coreCost; omega
    exact s85pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c4bbd57626deef569) 7 0 false) ForkWindow32.g20
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow32.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4bbd57626deef569) 7 0 true) ForkWindow32.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow32.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4bbd57626deef569) 7 1 false) ForkWindow32.g21
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow32.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4bbd57626deef569) 7 1 true) ForkWindow32.g47
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow32.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4bbd57626deef569) 7 2 false) ForkWindow32.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow32.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4bbd57626deef569) 7 2 true) ForkWindow32.g51
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow32.case7) (by decide) S hs enough

theorem full86 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 86 q sign)
      (ForkSites.site 86).site.p (ForkSites.site 86).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c68d329514013e093) 9 true (edge c2c22269a4799bb61) 0 ⟨s86labels,by decide⟩
    ⟨(ForkSites.site 86).data.leaves,(ForkSites.site 86).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 22≤15+2*t
  · apply ThreeFork.tail (edge c2c22269a4799bb61) 0 s 22 t (by exact @c4f596d80c979de66) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s86coreCost t≤1 := by unfold s86coreCost; omega
    exact s86pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c2c22269a4799bb61) 0 0 false) ForkWindow32.g53
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow32.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2c22269a4799bb61) 0 0 true) ForkWindow32.g68
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow32.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2c22269a4799bb61) 0 1 false) ForkWindow32.g57
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow32.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2c22269a4799bb61) 0 1 true) ForkWindow32.g69
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow32.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2c22269a4799bb61) 0 2 false) ForkWindow32.g61
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow32.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2c22269a4799bb61) 0 2 true) ForkWindow33.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow33.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2c22269a4799bb61) 0 3 false) ForkWindow32.g64
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow32.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c2c22269a4799bb61) 0 3 true) ForkWindow33.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ForkWindow33.case1) (by decide) S hs enough

theorem full87 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 87 q sign)
      (ForkSites.site 87).site.p (ForkSites.site 87).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ce8be5f7fffb06ba2) 9 true (edge cce8cfb9e2c3ceaea) 0 ⟨s87labels,by decide⟩
    ⟨(ForkSites.site 87).data.leaves,(ForkSites.site 87).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 21≤15+2*t
  · apply ThreeFork.tail (edge cce8cfb9e2c3ceaea) 0 s 21 t (by exact @c7d02b80a61df7542) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s87coreCost t≤1 := by unfold s87coreCost; omega
    exact s87pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cce8cfb9e2c3ceaea) 0 0 false) ForkWindow33.g12
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow33.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cce8cfb9e2c3ceaea) 0 0 true) ForkWindow33.g22
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow33.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cce8cfb9e2c3ceaea) 0 1 false) ForkWindow33.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow33.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cce8cfb9e2c3ceaea) 0 1 true) ForkWindow33.g23
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow33.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cce8cfb9e2c3ceaea) 0 2 false) ForkWindow33.g17
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow33.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cce8cfb9e2c3ceaea) 0 2 true) ForkWindow33.g26
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow33.case7) (by decide) S hs enough

theorem full88 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 88 q sign)
      (ForkSites.site 88).site.p (ForkSites.site 88).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9b9657bd11d4544a) 5 true (edge c4d4e49288a009e13) 0 ⟨s88labels,by decide⟩
    ⟨(ForkSites.site 88).data.leaves,(ForkSites.site 88).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c4d4e49288a009e13) 0 s 20 t (by exact @cd656f10873c564e8) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s88coreCost t≤1 := by unfold s88coreCost; omega
    exact s88pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 0 false) ForkWindow33.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow33.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 0 true) ForkWindow33.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow33.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 1 false) ForkWindow33.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow33.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 1 true) ForkWindow33.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow33.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 2 false) ForkWindow33.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow33.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 2 true) ForkWindow33.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow33.case13) (by decide) S hs enough

theorem full89 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 89 q sign)
      (ForkSites.site 89).site.p (ForkSites.site 89).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c9b9657bd11d4544a) 9 true (edge c4d4e49288a009e13) 0 ⟨s89labels,by decide⟩
    ⟨(ForkSites.site 89).data.leaves,(ForkSites.site 89).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c4d4e49288a009e13) 0 s 20 t (by exact @cd656f10873c564e8) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s89coreCost t≤1 := by unfold s89coreCost; omega
    exact s89pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 0 false) ForkWindow33.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow33.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 0 true) ForkWindow33.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow33.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 1 false) ForkWindow33.g31
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow33.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 1 true) ForkWindow33.g39
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow33.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 2 false) ForkWindow33.g36
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow33.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4d4e49288a009e13) 0 2 true) ForkWindow33.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow33.case13) (by decide) S hs enough

theorem full90 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 90 q sign)
      (ForkSites.site 90).site.p (ForkSites.site 90).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c45ed9493ae589c13) 5 true (edge cd9bdb2d9f8d6c7ab) 0 ⟨s90labels,by decide⟩
    ⟨(ForkSites.site 90).data.leaves,(ForkSites.site 90).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge cd9bdb2d9f8d6c7ab) 0 s 20 t (by exact @c2ca9ac2bdb166711) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s90coreCost t≤1 := by unfold s90coreCost; omega
    exact s90pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 0 false) ForkWindow34.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 0 true) ForkWindow34.g14
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow34.case3) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 1 false) ForkWindow34.g6
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case1) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 1 true) ForkWindow34.g15
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow34.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 2 false) ForkWindow34.g9
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cd9bdb2d9f8d6c7ab) 0 2 true) ForkWindow34.g18
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow34.case5) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
