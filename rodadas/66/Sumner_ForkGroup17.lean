import Sumner_ForkLabels
import Sumner_ForkRange
import Sumner_ForkWindow44
import Sumner_ForkWindow45

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open SingleBranchCases ThreeFork

theorem full119 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 119 q sign)
      (ForkSites.site 119).site.p (ForkSites.site 119).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6c6fa84e83e4328a) 8 true (edge c4ada01250e64a010) 0 ⟨s119labels,by decide⟩
    ⟨(ForkSites.site 119).data.leaves,(ForkSites.site 119).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c4ada01250e64a010) 0 s 20 t (by exact @cf5e1cd769f34b877) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s119coreCost t≤1 := by unfold s119coreCost; omega
    exact s119pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 0 false) ForkWindow44.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow44.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 0 true) ForkWindow44.g48
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow44.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 1 false) ForkWindow44.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow44.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 1 true) ForkWindow45.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow45.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 2 false) ForkWindow44.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow44.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 2 true) ForkWindow45.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow45.case1) (by decide) S hs enough

theorem full120 (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree 120 q sign)
      (ForkSites.site 120).site.p (ForkSites.site 120).site.outgoing 0 t) (30+2*t) := by
  intro V _ R law size
  apply ThreeFork.catalogue_map (edge c6c6fa84e83e4328a) 12 true (edge c4ada01250e64a010) 0 ⟨s120labels,by decide⟩
    ⟨(ForkSites.site 120).data.leaves,(ForkSites.site 120).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size
  intro s U _ S hs enough
  by_cases room : 20≤15+2*t
  · apply ThreeFork.tail (edge c4ada01250e64a010) 0 s 20 t (by exact @cf5e1cd769f34b877) (by decide) room _ S hs enough
    intro small Z _ ZR hz zz
    have cap : s120coreCost t≤1 := by unfold s120coreCost; omega
    exact s120pruned t 1 small cap ZR hz (by omega)
  · have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with rfl|rfl|rfl <;> cases s
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 0 false) ForkWindow44.g38
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow44.case10) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 0 true) ForkWindow44.g48
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ForkWindow44.case13) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 1 false) ForkWindow44.g42
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow44.case11) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 1 true) ForkWindow45.g0
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false (by decide) (by decide) (by exact @ForkWindow45.case0) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 2 false) ForkWindow44.g45
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow44.case12) (by decide) S hs enough
    · exact SingleCatalog.placed (Proto (edge c4ada01250e64a010) 0 2 true) ForkWindow45.g8
        (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false (by decide) (by decide) (by exact @ForkWindow45.case1) (by decide) S hs enough

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
