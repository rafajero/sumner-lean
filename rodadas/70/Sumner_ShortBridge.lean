import Sumner_ShortT0Group0
import Sumner_ShortT1Group0
import Sumner_ShortT2Group0

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortBridge
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 19 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g1 : Edges 3 := [(1,0), (2,0)]

def g2 : Edges 15 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

theorem boundg1 : Universal (edge g1) 4 :=
  LeafCertificates.relabel g1 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g3 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g4 : Edges 3 := []

def g5 : Edges 8 := [(0,1), (0,4), (4,5), (4,6), (4,7)]

theorem boundg4 : Universal (edge g4) 3 :=
  LeafCertificates.relabel g4 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g6 : Edges 6 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

def g7 : Edges 2 := []

def g8 : Edges 2 := [(0,1)]

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g6p2 : Rule (edge g6) :=
  labelled_rule g6 g8 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

def g9 : Edges 0 := []

def g10 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg9 : Universal (edge g9) 0 :=
  LeafCertificates.relabel g9 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg10 : Universal (edge g10) 6 :=
  LeafCertificates.relabel g10 PortBatch.g446 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g6p0 : Rule (edge g6) :=
  labelled_rule g6 g9 g10 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 8 :=
  by_window ([g6p2, g6p0] : List (Rule (edge g6))).get 8 0 3 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 2 :=
  LeafCertificates.relabel g7 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g3p2 : Rule (edge g3) :=
  labelled_rule g3 g4 g5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g11 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g12 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

def g13 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg12 : Universal (edge g12) 11 :=
  LeafCertificates.relabel g12 PendantCases.g671 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

theorem boundg13 : Universal (edge g13) 6 :=
  LeafCertificates.relabel g13 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg11 : Universal (edge g11) 13 :=
  combine_pieces g11 g12 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g9 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg9) (by exact @boundg11) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  by_window ([g3p2, g3p0] : List (Rule (edge g3))).get 16 0 8 (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 16 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    16 3 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p12 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g14 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

theorem boundg14 : Universal (edge g14) 10 :=
  LeafCertificates.relabel g14 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g14 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 13 (by exact @boundg14) (by exact @boundg11) (by decide) (by decide)

theorem targetg0at34 : Universal (edge g0) 34 :=
  by_window ([g0p12, g0p0] : List (Rule (edge g0))).get 34 4 13 (by decide) (by decide)

theorem at_three_0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 3 false) 34 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false
    (by decide) (by decide) (by exact @targetg0at34) (by decide)

def g15 : Edges 19 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g16 : Edges 3 := [(0,1), (0,2)]

theorem boundg16 : Universal (edge g16) 4 :=
  LeafCertificates.relabel g16 g1 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg1) (by decide)

def g15p12 : Rule (edge g15) :=
  labelled_rule g15 g16 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg16) (by exact @boundg2) (by decide) (by decide)

def g17 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg17 : Universal (edge g17) 10 :=
  LeafCertificates.relabel g17 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

def g15p0 : Rule (edge g15) :=
  labelled_rule g15 g17 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 13 (by exact @boundg17) (by exact @boundg11) (by decide) (by decide)

theorem targetg15at34 : Universal (edge g15) 34 :=
  by_window ([g15p12, g15p0] : List (Rule (edge g15))).get 34 4 13 (by decide) (by decide)

theorem at_three_1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 3 true) 34 :=
  SingleCatalog.placed _ g15 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false
    (by decide) (by decide) (by exact @targetg15at34) (by decide)

open ForkSavings ForkSavingsGroup0

theorem all_counts (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) :
    Universal (Labelled (edge site002.base) site002.pivot site002.outgoing site002.leaves q s t) (28+2*t) := by
  intro V _ R ht room
  by_cases large : 4 ≤ t
  · exact site002.saveTwo q s t large R ht room
  apply catalogue_map (edge site002.base) site002.pivot site002.outgoing (edge ForkSavingsGroup0.g28) 0
    site002Labels site002.leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q s t _ _ R ht room
  intro U _ S law size
  have small : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases small with rfl|rfl|rfl|rfl <;> cases s
  · exact ShortT0Group0.fixed2s0 S law size
  · exact ShortT0Group0.fixed2s1 S law size
  · exact ShortT1Group0.fixed2s0 S law size
  · exact ShortT1Group0.fixed2s1 S law size
  · exact ShortT2Group0.fixed2s0 S law size
  · exact ShortT2Group0.fixed2s1 S law size
  · exact at_three_0 S law size
  · exact at_three_1 S law size

end SumnerLocal.ThreeArmBounds.Pivot.ShortBridge
