import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow30
import Sumner_ForkWindow31

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full77 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 77 q sign)
      (ForkSites.site 77).site.p (ForkSites.site 77).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c5770d85371a43c8d) 9 true (edge cb61964e59cc8436a) 0 ⟨s77labels,by decide⟩
    ⟨(ForkSites.site 77).data.leaves,(ForkSites.site 77).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 17≤15+2*t
  · apply ThreeFork.tail (edge cb61964e59cc8436a) 0 s 17 t (by exact @c78b130696c530176) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s77coreCost t≤1 := by unfold s77coreCost; omega
    exact s77pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 := by omega
    rcases choices with rfl; cases s
    · exact SingleCatalog.placed (Proto (edge cb61964e59cc8436a) 0 0 false) ForkWindow30.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow30.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge cb61964e59cc8436a) 0 0 true) ForkWindow30.g54
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow30.case5) (by decide) S hs enough

theorem full78 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 78 q sign)
      (ForkSites.site 78).site.p (ForkSites.site 78).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge ccf619e0cc81a99f6) 9 true (edge c27c6bcbce48e9d66) 0 ⟨s78labels,by decide⟩
    ⟨(ForkSites.site 78).data.leaves,(ForkSites.site 78).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 18≤15+2*t
  · apply ThreeFork.tail (edge c27c6bcbce48e9d66) 0 s 18 t (by exact @c9483eb1c4381deaf) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s78coreCost t≤1 := by unfold s78coreCost; omega
    exact s78pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c27c6bcbce48e9d66) 0 0 false) ForkWindow30.g58
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow30.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27c6bcbce48e9d66) 0 0 true) ForkWindow30.g66
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow30.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27c6bcbce48e9d66) 0 1 false) ForkWindow30.g61
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow30.case7) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c27c6bcbce48e9d66) 0 1 true) ForkWindow30.g69
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow30.case9) (by decide) S hs enough

theorem full79 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 79 q sign)
      (ForkSites.site 79).site.p (ForkSites.site 79).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c16fb9ab4540feee8) 9 true (edge c4177c5d458b51faf) 0 ⟨s79labels,by decide⟩
    ⟨(ForkSites.site 79).data.leaves,(ForkSites.site 79).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 19≤15+2*t
  · apply ThreeFork.tail (edge c4177c5d458b51faf) 0 s 19 t (by exact @cf47a1f2ddafd85b2) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s79coreCost t≤1 := by unfold s79coreCost; omega
    exact s79pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c4177c5d458b51faf) 0 0 false) ForkWindow30.g73
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow30.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4177c5d458b51faf) 0 0 true) ForkWindow30.g79
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow30.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4177c5d458b51faf) 0 1 false) ForkWindow30.g76
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow30.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4177c5d458b51faf) 0 1 true) ForkWindow30.g81
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow30.case13) (by decide) S hs enough

theorem full80 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 80 q sign)
      (ForkSites.site 80).site.p (ForkSites.site 80).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cda7861a5bd2799e2) 8 false (edge c29226e1292f35839) 7 ⟨s80labels,by decide⟩
    ⟨(ForkSites.site 80).data.leaves,(ForkSites.site 80).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 17≤15+2*t
  · apply ThreeFork.tail (edge c29226e1292f35839) 7 s 17 t (by exact @cc0313966efc9c818) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s80coreCost t≤1 := by unfold s80coreCost; omega
    exact s80pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 := by omega
    rcases choices with rfl; cases s
    · exact SingleCatalog.placed (Proto (edge c29226e1292f35839) 7 0 false) ForkWindow31.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c29226e1292f35839) 7 0 true) ForkWindow31.g1
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case1) (by decide) S hs enough

theorem full81 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 81 q sign)
      (ForkSites.site 81).site.p (ForkSites.site 81).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge cda7861a5bd2799e2) 12 true (edge ce94c0bf139a3cb10) 7 ⟨s81labels,by decide⟩
    ⟨(ForkSites.site 81).data.leaves,(ForkSites.site 81).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 17≤15+2*t
  · apply ThreeFork.tail (edge ce94c0bf139a3cb10) 7 s 17 t (by exact @c15d6d40a01ed2725) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s81coreCost t≤1 := by unfold s81coreCost; omega
    exact s81pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 := by omega
    rcases choices with rfl; cases s
    · exact SingleCatalog.placed (Proto (edge ce94c0bf139a3cb10) 7 0 false) ForkWindow31.g2
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case2) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce94c0bf139a3cb10) 7 0 true) ForkWindow31.g7
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case3) (by decide) S hs enough

theorem full82 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 82 q sign)
      (ForkSites.site 82).site.p (ForkSites.site 82).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6d05ee82252188c6) 12 true (edge ce5568b230f5978ae) 7 ⟨s82labels,by decide⟩
    ⟨(ForkSites.site 82).data.leaves,(ForkSites.site 82).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 19≤15+2*t
  · apply ThreeFork.tail (edge ce5568b230f5978ae) 7 s 19 t (by exact @c2579549390eef42f) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s82coreCost t≤1 := by unfold s82coreCost; omega
    exact s82pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge ce5568b230f5978ae) 7 0 false) ForkWindow31.g10
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case4) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce5568b230f5978ae) 7 0 true) ForkWindow31.g12
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case6) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce5568b230f5978ae) 7 1 false) ForkWindow31.g11
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow31.case5) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge ce5568b230f5978ae) 7 1 true) ForkWindow31.g16
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow31.case7) (by decide) S hs enough

theorem full83 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 83 q sign)
      (ForkSites.site 83).site.p (ForkSites.site 83).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c4a4f83caaf5b1981) 8 false (edge c5c37465d5e313b1d) 7 ⟨s83labels,by decide⟩
    ⟨(ForkSites.site 83).data.leaves,(ForkSites.site 83).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 19≤15+2*t
  · apply ThreeFork.tail (edge c5c37465d5e313b1d) 7 s 19 t (by exact @c4e1d5e30d9e520d7) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s83coreCost t≤1 := by unfold s83coreCost; omega
    exact s83pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 := by omega
    rcases choices with rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c5c37465d5e313b1d) 7 0 false) ForkWindow31.g27
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case8) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5c37465d5e313b1d) 7 0 true) ForkWindow31.g29
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow31.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5c37465d5e313b1d) 7 1 false) ForkWindow31.g28
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow31.case9) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c5c37465d5e313b1d) 7 1 true) ForkWindow31.g30
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow31.case11) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
