import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group2
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g1) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) middle0grade 32 12 18 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (15,12,true,0), (13,12,false,0), (16,15,true,0), (17,15,true,0), (14,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) middle0grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g4 : Edges 0 := []

def g5 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g6 : Edges 9 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4), (8,4)]

def g7 : Edges 3 := [(1,0), (2,0)]

def g8 : Edges 4 := [(0,1)]

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg8 : Universal (edge g8) 4 :=
  LeafCertificates.relabel g8 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g5p2 : Rule (edge g5) :=
  labelled_rule g5 g7 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g9 : Edges 2 := []

def g10 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg10 : Universal (edge g10) 8 :=
  LeafCertificates.relabel g10 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g5p5 : Rule (edge g5) :=
  labelled_rule g5 g9 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 12 :=
  by_window ([g5p2, g5p5] : List (Rule (edge g5))).get 12 2 4 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 11 :=
  LeafCertificates.relabel g6 PendantCorners06.g112 ([6, 0, 7, 8, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg112) (by decide)

theorem boundg3 : Universal (edge g3) 19 :=
  combine_pieces g3 g5 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g11 : Edges 17 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g12 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g13 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

def g14 : Edges 9 := [(1,0), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g15 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,2)]

theorem boundg15 : Universal (edge g15) 10 :=
  LeafCertificates.relabel g15 PendantCorners09.g54 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg54) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  combine_pieces g14 g15 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg15) (by exact @boundg9) (by decide) (by decide)

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g4 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

def g16 : Edges 4 := []

def g17 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg16 : Universal (edge g16) 4 :=
  LeafCertificates.relabel g16 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg17 : Universal (edge g17) 7 :=
  LeafCertificates.relabel g17 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g16 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 14 :=
  by_window ([g12p2, g12p5] : List (Rule (edge g12))).get 14 0 7 (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 10 :=
  LeafCertificates.relabel g13 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg11 : Universal (edge g11) 20 :=
  combine_pieces g11 g12 g13 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 10 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g4 g11 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

theorem proofr40s0 : Universal (edge g0) 32 :=
  ScoreSeed.by_scores ([g0p0, g0p1] : List (Rule (edge g0))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) middle0 (by decide))

theorem fixed40s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g35) 2 2 false) 32 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr40s0) (by decide)

def cell40s0 : ShortWindow.Cell := ⟨40,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g34) 3 true (edge ForkSavingsGroup2.g35) 2
    ForkSavingsGroup2.site040Labels ForkSavingsGroup2.site040Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed40s0)⟩

def g18 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g19 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle1grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g19) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g19) middle1grade 32 12 18 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g19) (edge g2) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g21 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g22 : Edges 3 := [(0,1), (0,2)]

theorem boundg22 : Universal (edge g22) 4 :=
  LeafCertificates.relabel g22 g7 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g22 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg22) (by exact @boundg8) (by decide) (by decide)

def g23 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg23 : Universal (edge g23) 8 :=
  LeafCertificates.relabel g23 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g21p5 : Rule (edge g21) :=
  labelled_rule g21 g4 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 12 :=
  by_window ([g21p2, g21p5] : List (Rule (edge g21))).get 12 0 4 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 19 :=
  combine_pieces g20 g21 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg21) (by exact @boundg6) (by decide) (by decide)

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g20 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg20) (by exact @boundg4) (by decide) (by decide)

def g24 : Edges 17 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g25 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg25 : Universal (edge g25) 10 :=
  LeafCertificates.relabel g25 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg24 : Universal (edge g24) 20 :=
  combine_pieces g24 g12 g25 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 10 (by exact @boundg12) (by exact @boundg25) (by decide) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g4 g24 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg24) (by decide) (by decide)

theorem proofr40s1 : Universal (edge g18) 32 :=
  ScoreSeed.by_scores ([g18p0, g18p1] : List (Rule (edge g18))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g18) (E:=edge g19) (by decide) middle1 (by decide))

theorem fixed40s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g35) 2 2 true) 32 :=
  SingleCatalog.placed _ g18 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr40s1) (by decide)

def cell40s1 : ShortWindow.Cell := ⟨40,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g34) 3 true (edge ForkSavingsGroup2.g35) 2
    ForkSavingsGroup2.site040Labels ForkSavingsGroup2.site040Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed40s1)⟩

def g26 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g27 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (4,5), (4,6), (8,7), (9,7), (10,7), (11,7), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg26at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg26at32mid : PortOrder.Middle (edge g27) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g27) targetg26at32grade 32 12 17 {4}
    [(3,4,false,0), (0,3,false,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (12,2,true,0), (15,12,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (5,4,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g27) (edge g2) targetg26at32grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g28 : Edges 17 := [(0,1), (3,2), (4,3), (5,3), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g29 : Edges 9 := [(1,0), (2,1), (3,1), (4,5), (4,6), (4,7), (4,8)]

theorem boundg29 : Universal (edge g29) 10 :=
  LeafCertificates.relabel g29 PortBatch.g865 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg865) (by decide)

theorem boundg28 : Universal (edge g28) 18 :=
  combine_pieces g28 g5 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 10 (by exact @boundg5) (by exact @boundg29) (by decide) (by decide)

def g26p0 : Rule (edge g26) :=
  labelled_rule g26 g28 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg28) (by exact @boundg4) (by decide) (by decide)

def g30 : Edges 17 := [(2,0), (3,2), (4,3), (5,3), (6,0), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g31 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7), (5,8), (5,9)]

noncomputable def middle2grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g31) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) middle2grade 17 7 8 {5}
    [(0,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (9,5,true,0), (1,0,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g2) middle2grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g32 : Edges 9 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg32 : Universal (edge g32) 9 :=
  LeafCertificates.relabel g32 PendantCorners06.g55 ([6, 1, 0, 7, 8, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg55) (by decide)

def g31p5 : Rule (edge g31) :=
  labelled_rule g31 g4 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg32) (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g29 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg29) (by exact @boundg4) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 17 :=
  ScoreSeed.by_scores ([g31p5, g31p0] : List (Rule (edge g31))).get 17 7 8 (by decide) middle2

theorem boundg30 : Universal (edge g30) 20 :=
  combine_pieces g30 g31 g13 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    17 10 (by exact @boundg31) (by exact @boundg13) (by decide) (by decide)

def g26p1 : Rule (edge g26) :=
  labelled_rule g26 g4 g30 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg30) (by decide) (by decide)

theorem targetg26at32 : Universal (edge g26) 32 :=
  ScoreSeed.by_scores ([g26p0, g26p1] : List (Rule (edge g26))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g26) (E:=edge g27) (by decide) targetg26at32mid (by decide))

theorem fixed41s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g42) 2 2 false) 32 :=
  SingleCatalog.placed _ g26 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg26at32) (by decide)

def cell41s0 : ShortWindow.Cell := ⟨41,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g41) 3 true (edge ForkSavingsGroup2.g42) 2
    ForkSavingsGroup2.site041Labels ForkSavingsGroup2.site041Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed41s0)⟩

def g33 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g34 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (4,5), (4,6), (8,7), (9,7), (10,7), (11,7), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg33at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg33at32mid : PortOrder.Middle (edge g34) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g34) targetg33at32grade 32 12 17 {4}
    [(3,4,false,0), (0,3,false,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (12,2,true,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (5,4,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g34) (edge g2) targetg33at32grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g35 : Edges 17 := [(0,1), (3,2), (4,3), (5,3), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg35 : Universal (edge g35) 18 :=
  combine_pieces g35 g21 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 10 (by exact @boundg21) (by exact @boundg29) (by decide) (by decide)

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g35 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg35) (by exact @boundg4) (by decide) (by decide)

def g36 : Edges 17 := [(2,0), (3,2), (4,3), (5,3), (6,0), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg36 : Universal (edge g36) 20 :=
  combine_pieces g36 g31 g25 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    17 10 (by exact @boundg31) (by exact @boundg25) (by decide) (by decide)

def g33p1 : Rule (edge g33) :=
  labelled_rule g33 g4 g36 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg36) (by decide) (by decide)

theorem targetg33at32 : Universal (edge g33) 32 :=
  ScoreSeed.by_scores ([g33p0, g33p1] : List (Rule (edge g33))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g33) (E:=edge g34) (by decide) targetg33at32mid (by decide))

theorem fixed41s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g42) 2 2 true) 32 :=
  SingleCatalog.placed _ g33 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg33at32) (by decide)

def cell41s1 : ShortWindow.Cell := ⟨41,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g41) 3 true (edge ForkSavingsGroup2.g42) 2
    ForkSavingsGroup2.site041Labels ForkSavingsGroup2.site041Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed41s1)⟩

def g37 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g38 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g39 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

theorem boundg38 : Universal (edge g38) 8 :=
  LeafCertificates.relabel g38 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

def g40 : Edges 10 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7)]

def g41 : Edges 4 := [(0,1), (2,1), (3,1)]

def g42 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg41 : Universal (edge g41) 6 :=
  LeafCertificates.relabel g41 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg42 : Universal (edge g42) 7 :=
  LeafCertificates.relabel g42 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

theorem boundg40 : Universal (edge g40) 11 :=
  combine_pieces g40 g41 g42 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 7 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g4 g40 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg40) (by decide) (by decide)

def g43 : Edges 4 := [(1,0), (2,1), (3,1)]

def g44 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,3)]

theorem boundg43 : Universal (edge g43) 5 :=
  LeafCertificates.relabel g43 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g45 : Edges 5 := [(1,0), (1,2), (2,3), (4,3)]

theorem boundg45 : Universal (edge g45) 5 :=
  PortSmall.certified g45 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 4, 1]).get, ([1, 0, 2, 4, 3]).get, ([3, 2, 0, 1, 4]).get, ([0, 3, 4, 2, 1]).get, ([3, 0, 1, 2, 4]).get] (by decide) (by decide) (by decide)

def g44p4 : Rule (edge g44) :=
  labelled_rule g44 g4 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg45) (by decide) (by decide)

def g46 : Edges 2 := [(1,0)]

theorem boundg46 : Universal (edge g46) 2 :=
  LeafCertificates.relabel g46 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g44p2 : Rule (edge g44) :=
  labelled_rule g44 g46 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg46) (by exact @boundg7) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 8 :=
  by_window ([g44p4, g44p2] : List (Rule (edge g44))).get 8 0 4 (by decide) (by decide)

def g39p6 : Rule (edge g39) :=
  labelled_rule g39 g43 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg43) (by exact @boundg44) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 16 :=
  by_window ([g39p1, g39p6] : List (Rule (edge g39))).get 16 0 8 (by decide) (by decide)

def g37p11 : Rule (edge g37) :=
  labelled_rule g37 g38 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg38) (by exact @boundg39) (by decide) (by decide)

def g47 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g48 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg48 : Universal (edge g48) 6 :=
  LeafCertificates.relabel g48 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg47 : Universal (edge g47) 13 :=
  combine_pieces g47 g13 g48 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg13) (by exact @boundg48) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g37) :=
  PortOrder.labelled g37 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests g4 g41 g47 g4) (PortOrder.four_bounds g4 g41 g47 g4 (by exact @boundg4) (by exact @boundg41) (by exact @boundg47) (by exact @boundg4))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g37.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g41 g47 g4) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg37at32 : Universal (edge g37) 32 :=
  PortOrder.by_crossing ([g37p11] : List (Rule (edge g37))).get ([a0] : List (PortOrder.Rule (edge g37))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed42s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g50) 11 2 false) 32 :=
  SingleCatalog.placed _ g37 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg37at32) (by decide)

def cell42s0 : ShortWindow.Cell := ⟨42,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g49) 12 true (edge ForkSavingsGroup2.g50) 11
    ForkSavingsGroup2.site042Labels ForkSavingsGroup2.site042Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed42s0)⟩

def g49 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g50 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg50 : Universal (edge g50) 8 :=
  LeafCertificates.relabel g50 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

def g49p11 : Rule (edge g49) :=
  labelled_rule g49 g50 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg50) (by exact @boundg39) (by decide) (by decide)

def g51 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg51 : Universal (edge g51) 13 :=
  combine_pieces g51 g25 g48 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg25) (by exact @boundg48) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g49) :=
  PortOrder.labelled g49 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests g4 g41 g51 g4) (PortOrder.four_bounds g4 g41 g51 g4 (by exact @boundg4) (by exact @boundg41) (by exact @boundg51) (by exact @boundg4))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g49.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g41 g51 g4) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg49at32 : Universal (edge g49) 32 :=
  PortOrder.by_crossing ([g49p11] : List (Rule (edge g49))).get ([a1] : List (PortOrder.Rule (edge g49))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed42s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g50) 11 2 true) 32 :=
  SingleCatalog.placed _ g49 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg49at32) (by decide)

def cell42s1 : ShortWindow.Cell := ⟨42,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g49) 12 true (edge ForkSavingsGroup2.g50) 11
    ForkSavingsGroup2.site042Labels ForkSavingsGroup2.site042Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed42s1)⟩

def g52 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g53 : Edges 18 := [(0,1), (0,6), (0,11), (2,1), (2,3), (4,3), (5,3), (6,7), (7,8), (8,9), (8,10), (11,12), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg52at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg52at32mid : PortOrder.Middle (edge g53) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g53) targetg52at32grade 32 13 17 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,true,0), (3,2,true,0), (15,12,true,0), (13,12,false,0), (4,3,false,0), (5,3,false,0), (16,15,true,0), (17,15,true,0), (14,12,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g53) (edge g2) targetg52at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g54 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg54 : Universal (edge g54) 18 :=
  combine_pieces g54 g10 g47 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 13 (by exact @boundg10) (by exact @boundg47) (by decide) (by decide)

def g52p0 : Rule (edge g52) :=
  labelled_rule g52 g54 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg54) (by exact @boundg4) (by decide) (by decide)

def g55 : Edges 17 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g56 : Edges 13 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g57 : Edges 4 := [(1,0), (1,2), (1,3)]

def g58 : Edges 9 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0)]

def g59 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0)]

def g60 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg60 : Universal (edge g60) 4 :=
  LeafCertificates.relabel g60 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g9 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg9) (by exact @boundg60) (by decide) (by decide)

def g61 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,0)]

def g62 : Edges 3 := [(1,0), (2,1)]

theorem boundg62 : Universal (edge g62) 3 :=
  LeafCertificates.relabel g62 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g62 g46 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg62) (by exact @boundg46) (by decide) (by decide)

def g61p3 : Rule (edge g61) :=
  labelled_rule g61 g2 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg60) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 7 :=
  by_window ([g61p1, g61p3] : List (Rule (edge g61))).get 7 1 2 (by decide) (by decide)

def g59p4 : Rule (edge g59) :=
  labelled_rule g59 g4 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg4) (by exact @boundg61) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 9 :=
  by_window ([g59p3, g59p4] : List (Rule (edge g59))).get 9 0 4 (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 9 :=
  combine_pieces g58 g59 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg59) (by exact @boundg9) (by decide) (by decide)

def g56p7 : Rule (edge g56) :=
  labelled_rule g56 g7 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg7) (by exact @boundg58) (by decide) (by decide)

def g63 : Edges 10 := [(1,0), (2,1), (3,0), (4,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g64 : Edges 6 := [(1,0), (2,1), (3,0)]

theorem boundg64 : Universal (edge g64) 6 :=
  LeafCertificates.relabel g64 PortBatch.g111 ([0, 2, 5, 1, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g63p4 : Rule (edge g63) :=
  labelled_rule g63 g7 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg64) (by decide) (by decide)

def g65 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (4,5), (4,6)]

def g66 : Edges 6 := [(1,0), (3,2), (3,4), (3,5)]

theorem boundg66 : Universal (edge g66) 6 :=
  LeafCertificates.relabel g66 PortPilot.g39 ([0, 5, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g66 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg66) (by exact @boundg4) (by decide) (by decide)

def g65p3 : Rule (edge g65) :=
  labelled_rule g65 g22 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg22) (by exact @boundg62) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 9 :=
  by_window ([g65p0, g65p3] : List (Rule (edge g65))).get 9 4 0 (by decide) (by decide)

def g63p7 : Rule (edge g63) :=
  labelled_rule g63 g9 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg65) (by decide) (by decide)

def g67 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g68 : Edges 4 := [(1,0)]

theorem boundg68 : Universal (edge g68) 4 :=
  LeafCertificates.relabel g68 g8 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g7 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg7) (by exact @boundg68) (by decide) (by decide)

def g67p5 : Rule (edge g67) :=
  labelled_rule g67 g9 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg17) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 11 :=
  by_window ([g67p2, g67p5] : List (Rule (edge g67))).get 11 2 4 (by decide) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g2 g67 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @boundg2) (by exact @boundg67) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 13 :=
  by_window ([g63p4, g63p7, g63p1] : List (Rule (edge g63))).get 13 1 6 (by decide) (by decide)

def g56p3 : Rule (edge g56) :=
  labelled_rule g56 g9 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 13 (by exact @boundg9) (by exact @boundg63) (by decide) (by decide)

def g56p6 : Rule (edge g56) :=
  labelled_rule g56 g38 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg38) (by exact @boundg42) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 17 :=
  by_window ([g56p7, g56p3, g56p6] : List (Rule (edge g56))).get 17 2 7 (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 6 :=
  LeafCertificates.relabel g57 g41 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg41) (by decide)

theorem boundg55 : Universal (edge g55) 19 :=
  combine_pieces g55 g56 g57 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @boundg56) (by exact @boundg57) (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g4 g55 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg55) (by decide) (by decide)

theorem targetg52at32 : Universal (edge g52) 32 :=
  ScoreSeed.by_scores ([g52p0, g52p1] : List (Rule (edge g52))).get 32 14 18 (by decide) (PortOrder.turn_middle (D:=edge g52) (E:=edge g53) (by decide) targetg52at32mid (by decide))

theorem fixed43s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g61) 11 2 false) 32 :=
  SingleCatalog.placed _ g52 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg52at32) (by decide)

def cell43s0 : ShortWindow.Cell := ⟨43,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g60) 12 true (edge ForkSavingsGroup2.g61) 11
    ForkSavingsGroup2.site043Labels ForkSavingsGroup2.site043Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed43s0)⟩

def g69 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g70 : Edges 18 := [(0,1), (0,6), (0,11), (2,1), (2,3), (4,3), (5,3), (6,7), (7,8), (8,9), (8,10), (11,12), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg69at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg69at32mid : PortOrder.Middle (edge g70) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g70) targetg69at32grade 32 13 17 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,true,0), (3,2,true,0), (15,12,true,0), (13,12,false,0), (4,3,false,0), (5,3,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g70) (edge g2) targetg69at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g71 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg71 : Universal (edge g71) 18 :=
  combine_pieces g71 g10 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 13 (by exact @boundg10) (by exact @boundg51) (by decide) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g71 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg71) (by exact @boundg4) (by decide) (by decide)

def g72 : Edges 17 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g73 : Edges 13 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g73p7 : Rule (edge g73) :=
  labelled_rule g73 g22 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg22) (by exact @boundg58) (by decide) (by decide)

def g74 : Edges 10 := [(1,0), (2,1), (3,0), (4,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g75 : Edges 9 := [(1,0), (2,1), (3,0), (4,3), (4,5), (4,6)]

theorem boundg75 : Universal (edge g75) 9 :=
  combine_pieces g75 g65 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg65) (by exact @boundg9) (by decide) (by decide)

def g74p7 : Rule (edge g74) :=
  labelled_rule g74 g4 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg75) (by decide) (by decide)

def g74p4 : Rule (edge g74) :=
  labelled_rule g74 g22 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg22) (by exact @boundg64) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 13 :=
  by_window ([g74p7, g74p4] : List (Rule (edge g74))).get 13 0 6 (by decide) (by decide)

def g73p3 : Rule (edge g73) :=
  labelled_rule g73 g9 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 13 (by exact @boundg9) (by exact @boundg74) (by decide) (by decide)

def g73p6 : Rule (edge g73) :=
  labelled_rule g73 g50 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg50) (by exact @boundg42) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 17 :=
  by_window ([g73p7, g73p3, g73p6] : List (Rule (edge g73))).get 17 2 7 (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 19 :=
  combine_pieces g72 g73 g57 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @boundg73) (by exact @boundg57) (by decide) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g4 g72 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg72) (by decide) (by decide)

theorem targetg69at32 : Universal (edge g69) 32 :=
  ScoreSeed.by_scores ([g69p0, g69p1] : List (Rule (edge g69))).get 32 14 18 (by decide) (PortOrder.turn_middle (D:=edge g69) (E:=edge g70) (by decide) targetg69at32mid (by decide))

theorem fixed43s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g61) 11 2 true) 32 :=
  SingleCatalog.placed _ g69 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg69at32) (by decide)

def cell43s1 : ShortWindow.Cell := ⟨43,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g60) 12 true (edge ForkSavingsGroup2.g61) 11
    ForkSavingsGroup2.site043Labels ForkSavingsGroup2.site043Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed43s1)⟩

def g76 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg76at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg76at32mid : PortOrder.Middle (edge g76) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g76) targetg76at32grade 32 13 17 {12}
    [(11,12,true,0), (15,12,false,0), (0,11,true,0), (16,15,false,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (9,8,true,0), (5,3,false,0), (17,15,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g76) (edge g2) targetg76at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g77 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (7,6), (7,8), (9,6), (10,0), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g78 : Edges 13 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g79 : Edges 4 := [(1,0), (1,2), (3,0)]

def g80 : Edges 12 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg80 : Universal (edge g80) 14 :=
  combine_pieces g80 g67 g41 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg67) (by exact @boundg41) (by decide) (by decide)

def g78p1 : Rule (edge g78) :=
  labelled_rule g78 g4 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg80) (by decide) (by decide)

def g81 : Edges 9 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g82 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g83 : Edges 6 := [(1,2), (3,2), (4,2), (5,0)]

theorem boundg83 : Universal (edge g83) 6 :=
  LeafCertificates.relabel g83 g66 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg66) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g4 g83 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg83) (by decide) (by decide)

def g82p2 : Rule (edge g82) :=
  labelled_rule g82 g7 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2]).get
    4 4 (by exact @boundg7) (by exact @boundg7) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 10 :=
  by_window ([g82p1, g82p2] : List (Rule (edge g82))).get 10 0 4 (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 10 :=
  combine_pieces g81 g82 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg82) (by exact @boundg9) (by decide) (by decide)

def g78p7 : Rule (edge g78) :=
  labelled_rule g78 g7 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg7) (by exact @boundg81) (by decide) (by decide)

def g78p6 : Rule (edge g78) :=
  labelled_rule g78 g38 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg38) (by exact @boundg44) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 18 :=
  by_window ([g78p1, g78p7, g78p6] : List (Rule (edge g78))).get 18 0 8 (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 4 :=
  LeafCertificates.relabel g79 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg77 : Universal (edge g77) 18 :=
  combine_pieces g77 g78 g79 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 4 (by exact @boundg78) (by exact @boundg79) (by decide) (by decide)

def g76p6 : Rule (edge g76) :=
  labelled_rule g76 g4 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg4) (by exact @boundg77) (by decide) (by decide)

def g84 : Edges 17 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (7,8), (9,6), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g85 : Edges 5 := [(0,1), (2,1), (2,3), (4,1)]

def g86 : Edges 12 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg85 : Universal (edge g85) 8 :=
  LeafCertificates.relabel g85 g10 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

def g87 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

theorem boundg87 : Universal (edge g87) 7 :=
  LeafCertificates.relabel g87 g17 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg86 : Universal (edge g86) 14 :=
  combine_pieces g86 g13 g87 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg13) (by exact @boundg87) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 19 :=
  combine_pieces g84 g85 g86 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg85) (by exact @boundg86) (by decide) (by decide)

def g76p0 : Rule (edge g76) :=
  labelled_rule g76 g84 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg84) (by exact @boundg4) (by decide) (by decide)

theorem targetg76at32 : Universal (edge g76) 32 :=
  ScoreSeed.by_scores ([g76p6, g76p0] : List (Rule (edge g76))).get 32 13 17 (by decide) targetg76at32mid

theorem fixed44s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g72) 11 2 false) 32 :=
  SingleCatalog.placed _ g76 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg76at32) (by decide)

def cell44s0 : ShortWindow.Cell := ⟨44,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g71) 12 true (edge ForkSavingsGroup2.g72) 11
    ForkSavingsGroup2.site044Labels ForkSavingsGroup2.site044Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed44s0)⟩

def g88 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg88at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg88at32mid : PortOrder.Middle (edge g88) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g88) targetg88at32grade 32 13 17 {12}
    [(11,12,true,0), (15,12,false,0), (0,11,true,0), (16,15,false,0), (17,15,false,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g88) (edge g2) targetg88at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g89 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (7,6), (8,7), (9,6), (10,0), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg89 : Universal (edge g89) 18 :=
  combine_pieces g89 g78 g60 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 4 (by exact @boundg78) (by exact @boundg60) (by decide) (by decide)

def g88p6 : Rule (edge g88) :=
  labelled_rule g88 g4 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg4) (by exact @boundg89) (by decide) (by decide)

def g90 : Edges 17 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g91 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6)]

theorem boundg91 : Universal (edge g91) 12 :=
  LeafCertificates.relabel g91 PortBatch.g756 ([2, 1, 0, 3, 4, 8, 5, 6, 7, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg756) (by decide)

theorem boundg90 : Universal (edge g90) 19 :=
  combine_pieces g90 g13 g91 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 12 (by exact @boundg13) (by exact @boundg91) (by decide) (by decide)

def g88p0 : Rule (edge g88) :=
  labelled_rule g88 g90 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg90) (by exact @boundg4) (by decide) (by decide)

theorem targetg88at32 : Universal (edge g88) 32 :=
  ScoreSeed.by_scores ([g88p6, g88p0] : List (Rule (edge g88))).get 32 13 17 (by decide) targetg88at32mid

theorem fixed45s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g75) 11 2 false) 32 :=
  SingleCatalog.placed _ g88 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg88at32) (by decide)

def cell45s0 : ShortWindow.Cell := ⟨45,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g74) 12 true (edge ForkSavingsGroup2.g75) 11
    ForkSavingsGroup2.site045Labels ForkSavingsGroup2.site045Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed45s0)⟩

def g92 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg92at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg92at32mid : PortOrder.Middle (edge g92) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g92) targetg92at32grade 32 13 17 {12}
    [(11,12,true,0), (15,12,false,0), (0,11,true,0), (16,15,true,0), (17,15,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g92) (edge g2) targetg92at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (7,6), (8,7), (9,6), (10,0), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g94 : Edges 13 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g95 : Edges 12 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g96 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g97 : Edges 7 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg97 : Universal (edge g97) 7 :=
  LeafCertificates.relabel g97 PortBatch.g502 ([2, 1, 0, 3, 6, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

def g96p5 : Rule (edge g96) :=
  labelled_rule g96 g4 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg97) (by decide) (by decide)

def g96p2 : Rule (edge g96) :=
  labelled_rule g96 g22 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg22) (by exact @boundg68) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 11 :=
  by_window ([g96p5, g96p2] : List (Rule (edge g96))).get 11 0 4 (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 14 :=
  combine_pieces g95 g96 g41 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg96) (by exact @boundg41) (by decide) (by decide)

def g94p1 : Rule (edge g94) :=
  labelled_rule g94 g4 g95 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg95) (by decide) (by decide)

def g94p7 : Rule (edge g94) :=
  labelled_rule g94 g22 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg22) (by exact @boundg81) (by decide) (by decide)

def g94p6 : Rule (edge g94) :=
  labelled_rule g94 g50 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg50) (by exact @boundg44) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 18 :=
  by_window ([g94p1, g94p7, g94p6] : List (Rule (edge g94))).get 18 0 8 (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 18 :=
  combine_pieces g93 g94 g60 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 4 (by exact @boundg94) (by exact @boundg60) (by decide) (by decide)

def g92p6 : Rule (edge g92) :=
  labelled_rule g92 g4 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg4) (by exact @boundg93) (by decide) (by decide)

def g98 : Edges 17 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg98 : Universal (edge g98) 19 :=
  combine_pieces g98 g25 g91 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 12 (by exact @boundg25) (by exact @boundg91) (by decide) (by decide)

def g92p0 : Rule (edge g92) :=
  labelled_rule g92 g98 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg98) (by exact @boundg4) (by decide) (by decide)

theorem targetg92at32 : Universal (edge g92) 32 :=
  ScoreSeed.by_scores ([g92p6, g92p0] : List (Rule (edge g92))).get 32 13 17 (by decide) targetg92at32mid

theorem fixed45s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g75) 11 2 true) 32 :=
  SingleCatalog.placed _ g92 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg92at32) (by decide)

def cell45s1 : ShortWindow.Cell := ⟨45,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g74) 12 true (edge ForkSavingsGroup2.g75) 11
    ForkSavingsGroup2.site045Labels ForkSavingsGroup2.site045Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed45s1)⟩

def g99 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g100 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8)]

def g101 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (8,7)]

def g102 : Edges 3 := [(1,0)]

theorem boundg102 : Universal (edge g102) 3 :=
  LeafCertificates.relabel g102 PortBatch.g117 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg101 : Universal (edge g101) 10 :=
  combine_pieces g101 g82 g102 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg82) (by exact @boundg102) (by decide) (by decide)

def g100p7 : Rule (edge g100) :=
  labelled_rule g100 g4 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg4) (by exact @boundg101) (by decide) (by decide)

def g103 : Edges 4 := [(0,1), (0,3), (2,1)]

theorem boundg103 : Universal (edge g103) 4 :=
  LeafCertificates.relabel g103 g79 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @boundg79) (by decide)

def g100p6 : Rule (edge g100) :=
  labelled_rule g100 g103 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg103) (by exact @boundg44) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 16 :=
  by_window ([g100p7, g100p6] : List (Rule (edge g100))).get 16 0 8 (by decide) (by decide)

def g99p11 : Rule (edge g99) :=
  labelled_rule g99 g38 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg38) (by exact @boundg100) (by decide) (by decide)

def g104 : Edges 12 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g105 : Edges 5 := [(1,0), (1,2), (1,4), (3,2)]

theorem boundg105 : Universal (edge g105) 8 :=
  LeafCertificates.relabel g105 g85 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg85) (by decide)

theorem boundg104 : Universal (edge g104) 15 :=
  combine_pieces g104 g105 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg105) (by exact @boundg13) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g99) :=
  PortOrder.labelled g99 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g4 g41 g104 g4) (PortOrder.four_bounds g4 g41 g104 g4 (by exact @boundg4) (by exact @boundg41) (by exact @boundg104) (by exact @boundg4))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g99.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g41 g104 g4) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg99at32 : Universal (edge g99) 32 :=
  PortOrder.by_crossing ([g99p11] : List (Rule (edge g99))).get ([a2] : List (PortOrder.Rule (edge g99))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed46s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g82) 11 2 false) 32 :=
  SingleCatalog.placed _ g99 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg99at32) (by decide)

def cell46s0 : ShortWindow.Cell := ⟨46,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g81) 12 true (edge ForkSavingsGroup2.g82) 11
    ForkSavingsGroup2.site046Labels ForkSavingsGroup2.site046Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed46s0)⟩

def g106 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g106p11 : Rule (edge g106) :=
  labelled_rule g106 g50 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg50) (by exact @boundg100) (by decide) (by decide)

def g107 : Edges 12 := [(1,0), (1,2), (1,4), (3,2), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg107 : Universal (edge g107) 15 :=
  combine_pieces g107 g105 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg105) (by exact @boundg25) (by decide) (by decide)

noncomputable def a3roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g106) :=
  PortOrder.labelled g106 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests g4 g41 g107 g4) (PortOrder.four_bounds g4 g41 g107 g4 (by exact @boundg4) (by exact @boundg41) (by exact @boundg107) (by exact @boundg4))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g106.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g41 g107 g4) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg106at32 : Universal (edge g106) 32 :=
  PortOrder.by_crossing ([g106p11] : List (Rule (edge g106))).get ([a3] : List (PortOrder.Rule (edge g106))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed46s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g82) 11 2 true) 32 :=
  SingleCatalog.placed _ g106 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg106at32) (by decide)

def cell46s1 : ShortWindow.Cell := ⟨46,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g81) 12 true (edge ForkSavingsGroup2.g82) 11
    ForkSavingsGroup2.site046Labels ForkSavingsGroup2.site046Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed46s1)⟩

def g108 : Edges 18 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g109 : Edges 5 := []

def g110 : Edges 12 := [(0,1), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg109 : Universal (edge g109) 5 :=
  LeafCertificates.relabel g109 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g111 : Edges 11 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g112 : Edges 7 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg112 : Universal (edge g112) 7 :=
  LeafCertificates.relabel g112 g97 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg97) (by decide)

def g111p5 : Rule (edge g111) :=
  labelled_rule g111 g7 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg112) (by decide) (by decide)

def g111p2 : Rule (edge g111) :=
  labelled_rule g111 g38 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg38) (by exact @boundg8) (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 15 :=
  by_window ([g111p5, g111p2] : List (Rule (edge g111))).get 15 4 4 (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 15 :=
  combine_pieces g110 g111 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg111) (by exact @boundg2) (by decide) (by decide)

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g109 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 15 (by exact @boundg109) (by exact @boundg110) (by decide) (by decide)

def g113 : Edges 17 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g113p2 : Rule (edge g113) :=
  labelled_rule g113 g16 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 15 (by exact @boundg16) (by exact @boundg110) (by decide) (by decide)

def g114 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g115 : Edges 3 := []

theorem boundg115 : Universal (edge g115) 3 :=
  LeafCertificates.relabel g115 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g115 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 15 (by exact @boundg115) (by exact @boundg110) (by decide) (by decide)

def g116 : Edges 9 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2)]

theorem boundg116 : Universal (edge g116) 10 :=
  LeafCertificates.relabel g116 PendantCases.g791 ([8, 0, 1, 5, 2, 3, 4, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg791) (by decide)

def g114p7 : Rule (edge g114) :=
  labelled_rule g114 g38 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 10 (by exact @boundg38) (by exact @boundg116) (by decide) (by decide)

def g117 : Edges 15 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12), (13,10), (14,13)]

def g118 : Edges 11 := [(0,1), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8), (9,6), (10,9)]

def g119 : Edges 10 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7), (8,5), (9,8)]

def g119p5 : Rule (edge g119) :=
  labelled_rule g119 g46 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg46) (by exact @boundg112) (by decide) (by decide)

def g120 : Edges 5 := [(0,1), (0,2), (3,0), (4,3)]

theorem boundg120 : Universal (edge g120) 6 :=
  LeafCertificates.relabel g120 g48 ([2, 3, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg48) (by decide)

def g119p2 : Rule (edge g119) :=
  labelled_rule g119 g120 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg120) (by exact @boundg8) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 13 :=
  by_window ([g119p5, g119p2] : List (Rule (edge g119))).get 13 2 4 (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 13 :=
  combine_pieces g118 g119 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg119) (by exact @boundg2) (by decide) (by decide)

def g117p2 : Rule (edge g117) :=
  labelled_rule g117 g115 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 13 (by exact @boundg115) (by exact @boundg118) (by decide) (by decide)

def g117p7 : Rule (edge g117) :=
  labelled_rule g117 g120 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 10 (by exact @boundg120) (by exact @boundg116) (by decide) (by decide)

def g121 : Edges 14 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11), (12,9), (13,12)]

def g122 : Edges 8 := [(0,1), (2,1), (2,3), (4,2), (5,2)]

theorem boundg122 : Universal (edge g122) 8 :=
  LeafCertificates.relabel g122 PortBatch.g437 ([2, 1, 0, 3, 6, 7, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg437) (by decide)

def g121p6 : Rule (edge g121) :=
  labelled_rule g121 g120 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 8 (by exact @boundg120) (by exact @boundg122) (by decide) (by decide)

def g121p2 : Rule (edge g121) :=
  labelled_rule g121 g9 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @boundg9) (by exact @boundg118) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 19 :=
  by_window ([g121p6, g121p2] : List (Rule (edge g121))).get 19 2 8 (by decide) (by decide)

def g117p4 : Rule (edge g117) :=
  labelled_rule g117 g4 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @boundg4) (by exact @boundg121) (by decide) (by decide)

def g123 : Edges 12 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (7,9)]

def g124 : Edges 10 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (7,9)]

def g125 : Edges 6 := [(0,1), (3,0), (3,4), (3,5)]

theorem boundg125 : Universal (edge g125) 7 :=
  LeafCertificates.relabel g125 PendantCases.g656 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg656) (by decide)

def g124p2 : Rule (edge g124) :=
  labelled_rule g124 g115 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @boundg115) (by exact @boundg125) (by decide) (by decide)

def g124p7 : Rule (edge g124) :=
  labelled_rule g124 g4 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 14 :=
  by_window ([g124p2, g124p7] : List (Rule (edge g124))).get 14 0 7 (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 14 :=
  combine_pieces g123 g124 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    14 2 (by exact @boundg124) (by exact @boundg9) (by decide) (by decide)

def g117p10 : Rule (edge g117) :=
  labelled_rule g117 g46 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 14 (by exact @boundg46) (by exact @boundg123) (by decide) (by decide)

def g126 : Edges 13 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g127 : Edges 9 := [(0,1), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g128 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7)]

theorem boundg128 : Universal (edge g128) 11 :=
  LeafCertificates.relabel g128 g96 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg96) (by decide)

theorem boundg127 : Universal (edge g127) 11 :=
  combine_pieces g127 g128 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg128) (by exact @boundg2) (by decide) (by decide)

def g126p2 : Rule (edge g126) :=
  labelled_rule g126 g115 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 11 (by exact @boundg115) (by exact @boundg127) (by decide) (by decide)

def g126p10 : Rule (edge g126) :=
  labelled_rule g126 g4 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg123) (by decide) (by decide)

def g129 : Edges 6 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg129 : Universal (edge g129) 9 :=
  LeafCertificates.relabel g129 PortBatch.g379 ([4, 1, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

def g126p0 : Rule (edge g126) :=
  labelled_rule g126 g50 g129 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 9 (by exact @boundg50) (by exact @boundg129) (by decide) (by decide)

def g126p7 : Rule (edge g126) :=
  labelled_rule g126 g22 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg22) (by exact @boundg116) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 18 :=
  by_window ([g126p2, g126p10, g126p0, g126p7] : List (Rule (edge g126))).get 18 0 9 (by decide) (by decide)

def g117p13 : Rule (edge g117) :=
  labelled_rule g117 g2 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0]).get
    1 18 (by exact @boundg2) (by exact @boundg126) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 20 :=
  by_window ([g117p2, g117p7, g117p4, g117p10, g117p13] : List (Rule (edge g117))).get 20 0 10 (by decide) (by decide)

def g114p14 : Rule (edge g114) :=
  labelled_rule g114 g4 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg117) (by decide) (by decide)

def g114p10 : Rule (edge g114) :=
  labelled_rule g114 g7 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg7) (by exact @boundg123) (by decide) (by decide)

def g114p13 : Rule (edge g114) :=
  labelled_rule g114 g9 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @boundg9) (by exact @boundg126) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 22 :=
  by_window ([g114p2, g114p7, g114p14, g114p10, g114p13] : List (Rule (edge g114))).get 22 0 10 (by decide) (by decide)

def g113p4 : Rule (edge g113) :=
  labelled_rule g113 g4 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg114) (by decide) (by decide)

def g130 : Edges 10 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

theorem boundg130 : Universal (edge g130) 12 :=
  LeafCertificates.relabel g130 PendantCases.g777 ([9, 0, 1, 6, 2, 3, 4, 5, 7, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg777) (by decide)

def g113p8 : Rule (edge g113) :=
  labelled_rule g113 g38 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 12 (by exact @boundg38) (by exact @boundg130) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 26 :=
  by_window ([g113p2, g113p4, g113p8] : List (Rule (edge g113))).get 26 0 12 (by decide) (by decide)

def g108p4 : Rule (edge g108) :=
  labelled_rule g108 g4 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg113) (by decide) (by decide)

theorem proofr50s0 : Universal (edge g108) 32 :=
  by_window ([g108p2, g108p4] : List (Rule (edge g108))).get 32 0 15 (by decide) (by decide)

theorem fixed50s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g101) 9 2 false) 32 :=
  SingleCatalog.placed _ g108 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr50s0) (by decide)

def cell50s0 : ShortWindow.Cell := ⟨50,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g100) 10 true (edge ForkSavingsGroup2.g101) 9
    ForkSavingsGroup2.site050Labels ForkSavingsGroup2.site050Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed50s0)⟩

def g131 : Edges 18 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g132 : Edges 12 := [(0,1), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g133 : Edges 11 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g133p5 : Rule (edge g133) :=
  labelled_rule g133 g22 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg22) (by exact @boundg112) (by decide) (by decide)

def g134 : Edges 10 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7)]

theorem boundg134 : Universal (edge g134) 11 :=
  combine_pieces g134 g128 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg128) (by exact @boundg9) (by decide) (by decide)

def g133p8 : Rule (edge g133) :=
  labelled_rule g133 g4 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg134) (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 15 :=
  by_window ([g133p5, g133p8] : List (Rule (edge g133))).get 15 0 7 (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 15 :=
  combine_pieces g132 g133 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg133) (by exact @boundg2) (by decide) (by decide)

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g109 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 15 (by exact @boundg109) (by exact @boundg132) (by decide) (by decide)

def g135 : Edges 17 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g135p2 : Rule (edge g135) :=
  labelled_rule g135 g16 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 15 (by exact @boundg16) (by exact @boundg132) (by decide) (by decide)

def g136 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12), (13,10), (13,14), (13,15)]

def g136p2 : Rule (edge g136) :=
  labelled_rule g136 g115 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 15 (by exact @boundg115) (by exact @boundg132) (by decide) (by decide)

def g136p7 : Rule (edge g136) :=
  labelled_rule g136 g50 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 10 (by exact @boundg50) (by exact @boundg116) (by decide) (by decide)

def g137 : Edges 15 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg137 : Universal (edge g137) 18 :=
  combine_pieces g137 g126 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg126) (by exact @boundg9) (by decide) (by decide)

def g136p13 : Rule (edge g136) :=
  labelled_rule g136 g4 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg4) (by exact @boundg137) (by decide) (by decide)

def g136p10 : Rule (edge g136) :=
  labelled_rule g136 g22 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg22) (by exact @boundg123) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 22 :=
  by_window ([g136p2, g136p7, g136p13, g136p10] : List (Rule (edge g136))).get 22 0 10 (by decide) (by decide)

def g135p4 : Rule (edge g135) :=
  labelled_rule g135 g4 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg136) (by decide) (by decide)

def g135p8 : Rule (edge g135) :=
  labelled_rule g135 g50 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 12 (by exact @boundg50) (by exact @boundg130) (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 26 :=
  by_window ([g135p2, g135p4, g135p8] : List (Rule (edge g135))).get 26 0 12 (by decide) (by decide)

def g131p4 : Rule (edge g131) :=
  labelled_rule g131 g4 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg135) (by decide) (by decide)

theorem proofr50s1 : Universal (edge g131) 32 :=
  by_window ([g131p2, g131p4] : List (Rule (edge g131))).get 32 0 15 (by decide) (by decide)

theorem fixed50s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g101) 9 2 true) 32 :=
  SingleCatalog.placed _ g131 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr50s1) (by decide)

def cell50s1 : ShortWindow.Cell := ⟨50,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g100) 10 true (edge ForkSavingsGroup2.g101) 9
    ForkSavingsGroup2.site050Labels ForkSavingsGroup2.site050Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed50s1)⟩

def g138 : Edges 18 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g139 : Edges 12 := [(0,1), (0,4), (0,5), (3,0), (6,3), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g140 : Edges 11 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g141 : Edges 7 := [(0,1), (0,3), (0,4), (2,0)]

theorem boundg141 : Universal (edge g141) 7 :=
  LeafCertificates.relabel g141 PendantCases.g477 ([1, 0, 4, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg477) (by decide)

def g140p5 : Rule (edge g140) :=
  labelled_rule g140 g7 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg141) (by decide) (by decide)

def g142 : Edges 8 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (5,7)]

def g142p5 : Rule (edge g142) :=
  labelled_rule g142 g4 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg141) (by decide) (by decide)

def g143 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg143 : Universal (edge g143) 6 :=
  LeafCertificates.relabel g143 g57 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg57) (by decide)

def g142p2 : Rule (edge g142) :=
  labelled_rule g142 g22 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg22) (by exact @boundg143) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 12 :=
  by_window ([g142p5, g142p2] : List (Rule (edge g142))).get 12 0 6 (by decide) (by decide)

def g140p8 : Rule (edge g140) :=
  labelled_rule g140 g9 g142 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg142) (by decide) (by decide)

def g144 : Edges 10 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (5,7), (8,5), (9,8)]

def g144p5 : Rule (edge g144) :=
  labelled_rule g144 g46 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg46) (by exact @boundg141) (by decide) (by decide)

def g144p8 : Rule (edge g144) :=
  labelled_rule g144 g2 g142 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0]).get
    1 12 (by exact @boundg2) (by exact @boundg142) (by decide) (by decide)

def g145 : Edges 9 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (5,7), (8,5)]

def g145p5 : Rule (edge g145) :=
  labelled_rule g145 g2 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg141) (by decide) (by decide)

def g146 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg146 : Universal (edge g146) 5 :=
  LeafCertificates.relabel g146 g43 ([1, 2, 3, 0]).get true (by decide) (by decide) (by exact @boundg43) (by decide)

def g145p2 : Rule (edge g145) :=
  labelled_rule g145 g146 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg146) (by exact @boundg143) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 13 :=
  by_window ([g145p5, g145p2] : List (Rule (edge g145))).get 13 1 6 (by decide) (by decide)

def g144p9 : Rule (edge g144) :=
  labelled_rule g144 g4 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ())]).get
    0 13 (by exact @boundg4) (by exact @boundg145) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 14 :=
  by_window ([g144p5, g144p8, g144p9] : List (Rule (edge g144))).get 14 0 7 (by decide) (by decide)

def g140p9 : Rule (edge g140) :=
  labelled_rule g140 g4 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg144) (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 16 :=
  by_window ([g140p5, g140p8, g140p9] : List (Rule (edge g140))).get 16 0 7 (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 16 :=
  combine_pieces g139 g140 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg140) (by exact @boundg2) (by decide) (by decide)

def g138p2 : Rule (edge g138) :=
  labelled_rule g138 g109 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 16 (by exact @boundg109) (by exact @boundg139) (by decide) (by decide)

def g147 : Edges 17 := [(0,1), (0,9), (0,10), (2,1), (2,7), (3,2), (4,2), (5,2), (6,2), (8,0), (11,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g148 : Edges 13 := [(0,1), (0,9), (0,10), (2,1), (2,7), (3,2), (4,2), (5,2), (6,2), (8,0)]

def g149 : Edges 11 := [(0,1), (0,9), (0,10), (2,1), (2,7), (3,2), (4,2), (5,2), (6,2), (8,0)]

def g150 : Edges 6 := [(0,1), (0,4), (0,5), (3,0)]

theorem boundg150 : Universal (edge g150) 7 :=
  LeafCertificates.relabel g150 PortBatch.g373 ([1, 2, 5, 0, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g149p2 : Rule (edge g149) :=
  labelled_rule g149 g16 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg16) (by exact @boundg150) (by decide) (by decide)

def g151 : Edges 9 := [(1,0), (1,6), (2,1), (3,1), (4,1), (5,1)]

theorem boundg151 : Universal (edge g151) 11 :=
  LeafCertificates.relabel g151 PendantCases.g763 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg763) (by decide)

def g149p0 : Rule (edge g149) :=
  labelled_rule g149 g2 g151 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @boundg2) (by exact @boundg151) (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 15 :=
  by_window ([g149p2, g149p0] : List (Rule (edge g149))).get 15 1 7 (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 15 :=
  combine_pieces g148 g149 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    15 2 (by exact @boundg149) (by exact @boundg9) (by decide) (by decide)

def g147p11 : Rule (edge g147) :=
  labelled_rule g147 g7 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 15 (by exact @boundg7) (by exact @boundg148) (by decide) (by decide)

def g147p0 : Rule (edge g147) :=
  labelled_rule g147 g13 g151 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg13) (by exact @boundg151) (by decide) (by decide)

def g152 : Edges 16 := [(0,1), (0,8), (0,9), (2,1), (2,6), (3,2), (4,2), (5,2), (7,0), (10,7), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g153 : Edges 12 := [(0,1), (0,8), (0,9), (2,1), (2,6), (3,2), (4,2), (5,2), (7,0)]

def g154 : Edges 10 := [(0,1), (0,8), (0,9), (2,1), (2,6), (3,2), (4,2), (5,2), (7,0)]

theorem boundg154 : Universal (edge g154) 13 :=
  LeafCertificates.relabel g154 PendantCases.g381 ([1, 0, 5, 6, 7, 8, 9, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg381) (by decide)

theorem boundg153 : Universal (edge g153) 13 :=
  combine_pieces g153 g154 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    13 2 (by exact @boundg154) (by exact @boundg9) (by decide) (by decide)

def g152p10 : Rule (edge g152) :=
  labelled_rule g152 g7 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg7) (by exact @boundg153) (by decide) (by decide)

def g155 : Edges 8 := [(1,0), (1,5), (2,1), (3,1), (4,1)]

theorem boundg155 : Universal (edge g155) 9 :=
  LeafCertificates.relabel g155 PendantCases.g141 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @PendantCases.boundg141) (by decide)

def g152p0 : Rule (edge g152) :=
  labelled_rule g152 g13 g155 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 9 (by exact @boundg13) (by exact @boundg155) (by decide) (by decide)

def g156 : Edges 13 := [(0,1), (0,8), (0,9), (2,1), (2,6), (3,2), (4,2), (5,2), (7,0), (10,7), (10,11), (10,12)]

def g156p10 : Rule (edge g156) :=
  labelled_rule g156 g4 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg4) (by exact @boundg153) (by decide) (by decide)

def g156p0 : Rule (edge g156) :=
  labelled_rule g156 g57 g155 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inl 1, .inl 2, .inl 3]).get
    6 9 (by exact @boundg57) (by exact @boundg155) (by decide) (by decide)

def g157 : Edges 9 := [(0,1), (0,4), (0,5), (3,0), (6,3), (6,7), (6,8)]

theorem boundg157 : Universal (edge g157) 12 :=
  combine_pieces g157 g142 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg142) (by exact @boundg2) (by decide) (by decide)

def g156p2 : Rule (edge g156) :=
  labelled_rule g156 g115 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg115) (by exact @boundg157) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 18 :=
  by_window ([g156p10, g156p0, g156p2] : List (Rule (edge g156))).get 18 0 9 (by decide) (by decide)

def g152p13 : Rule (edge g152) :=
  labelled_rule g152 g9 g156 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @boundg9) (by exact @boundg156) (by decide) (by decide)

def g158 : Edges 9 := [(0,1), (0,7), (0,8), (2,1), (2,6), (3,2), (4,2), (5,2)]

theorem boundg158 : Universal (edge g158) 12 :=
  LeafCertificates.relabel g158 PendantCases.g140 ([0, 1, 4, 5, 6, 7, 8, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg140) (by decide)

def g152p7 : Rule (edge g152) :=
  labelled_rule g152 g38 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 12 (by exact @boundg38) (by exact @boundg158) (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 22 :=
  by_window ([g152p10, g152p0, g152p13, g152p7] : List (Rule (edge g152))).get 22 2 9 (by decide) (by decide)

def g147p3 : Rule (edge g147) :=
  labelled_rule g147 g4 g152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg152) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 26 :=
  by_window ([g147p11, g147p0, g147p3] : List (Rule (edge g147))).get 26 0 11 (by decide) (by decide)

def g138p3 : Rule (edge g138) :=
  labelled_rule g138 g4 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg147) (by decide) (by decide)

theorem proofr51s0 : Universal (edge g138) 32 :=
  by_window ([g138p2, g138p3] : List (Rule (edge g138))).get 32 0 16 (by decide) (by decide)

theorem fixed51s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g114) 9 2 false) 32 :=
  SingleCatalog.placed _ g138 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr51s0) (by decide)

def cell51s1 : ShortWindow.Cell := ⟨51,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g113) 10 false (edge ForkSavingsGroup2.g114) 9
    ForkSavingsGroup2.site051Labels ForkSavingsGroup2.site051Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed51s0)⟩

def g159 : Edges 18 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g160 : Edges 12 := [(0,1), (0,4), (0,5), (3,0), (6,3), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g161 : Edges 11 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g161p5 : Rule (edge g161) :=
  labelled_rule g161 g22 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg22) (by exact @boundg141) (by decide) (by decide)

def g162 : Edges 10 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (5,7)]

theorem boundg162 : Universal (edge g162) 12 :=
  combine_pieces g162 g142 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg142) (by exact @boundg9) (by decide) (by decide)

def g161p8 : Rule (edge g161) :=
  labelled_rule g161 g4 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg162) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 16 :=
  by_window ([g161p5, g161p8] : List (Rule (edge g161))).get 16 0 7 (by decide) (by decide)

theorem boundg160 : Universal (edge g160) 16 :=
  combine_pieces g160 g161 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg161) (by exact @boundg2) (by decide) (by decide)

def g159p2 : Rule (edge g159) :=
  labelled_rule g159 g109 g160 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 16 (by exact @boundg109) (by exact @boundg160) (by decide) (by decide)

def g163 : Edges 17 := [(0,1), (0,9), (0,10), (2,1), (2,7), (3,2), (4,2), (5,2), (6,2), (8,0), (11,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g163p11 : Rule (edge g163) :=
  labelled_rule g163 g22 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 15 (by exact @boundg22) (by exact @boundg148) (by decide) (by decide)

def g163p0 : Rule (edge g163) :=
  labelled_rule g163 g25 g151 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg25) (by exact @boundg151) (by decide) (by decide)

def g164 : Edges 16 := [(0,1), (0,8), (0,9), (2,1), (2,6), (3,2), (4,2), (5,2), (7,0), (10,7), (10,11), (10,12), (13,10), (13,14), (13,15)]

def g164p10 : Rule (edge g164) :=
  labelled_rule g164 g22 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg22) (by exact @boundg153) (by decide) (by decide)

def g165 : Edges 15 := [(0,1), (0,8), (0,9), (2,1), (2,6), (3,2), (4,2), (5,2), (7,0), (10,7), (10,11), (10,12)]

theorem boundg165 : Universal (edge g165) 18 :=
  combine_pieces g165 g156 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg156) (by exact @boundg9) (by decide) (by decide)

def g164p13 : Rule (edge g164) :=
  labelled_rule g164 g4 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg4) (by exact @boundg165) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g25 g155 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 9 (by exact @boundg25) (by exact @boundg155) (by decide) (by decide)

def g164p7 : Rule (edge g164) :=
  labelled_rule g164 g50 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 12 (by exact @boundg50) (by exact @boundg158) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 22 :=
  by_window ([g164p10, g164p13, g164p0, g164p7] : List (Rule (edge g164))).get 22 0 9 (by decide) (by decide)

def g163p3 : Rule (edge g163) :=
  labelled_rule g163 g4 g164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg164) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 26 :=
  by_window ([g163p11, g163p0, g163p3] : List (Rule (edge g163))).get 26 0 11 (by decide) (by decide)

def g159p3 : Rule (edge g159) :=
  labelled_rule g159 g4 g163 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg163) (by decide) (by decide)

theorem proofr51s1 : Universal (edge g159) 32 :=
  by_window ([g159p2, g159p3] : List (Rule (edge g159))).get 32 0 16 (by decide) (by decide)

theorem fixed51s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g114) 9 2 true) 32 :=
  SingleCatalog.placed _ g159 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr51s1) (by decide)

def cell51s0 : ShortWindow.Cell := ⟨51,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g113) 10 false (edge ForkSavingsGroup2.g114) 9
    ForkSavingsGroup2.site051Labels ForkSavingsGroup2.site051Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed51s1)⟩

def g166 : Edges 18 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

noncomputable def middle3grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g166) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g166) middle3grade 32 13 17 {12}
    [(1,12,true,0), (13,12,true,0), (15,12,false,0), (0,1,false,0), (2,1,false,0), (16,15,false,0), (17,15,false,0), (7,0,true,0), (9,0,false,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,true,0), (6,2,false,0), (11,0,false,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g166) (edge g2) middle3grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g167 : Edges 17 := [(0,6), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,0), (10,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g168 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g169 : Edges 12 := [(0,1), (1,2), (3,0), (4,0), (5,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg168 : Universal (edge g168) 8 :=
  LeafCertificates.relabel g168 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g170 : Edges 6 := [(0,1), (1,2), (3,0), (4,0), (5,0)]

theorem boundg170 : Universal (edge g170) 8 :=
  LeafCertificates.relabel g170 PortBatch.g119 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg169 : Universal (edge g169) 14 :=
  combine_pieces g169 g170 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg170) (by exact @boundg38) (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 19 :=
  combine_pieces g167 g168 g169 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg168) (by exact @boundg169) (by decide) (by decide)

def g166p1 : Rule (edge g166) :=
  labelled_rule g166 g167 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg167) (by exact @boundg4) (by decide) (by decide)

def g171 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g172 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g173 : Edges 2 := [(0,1)]

def g174 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg174 : Universal (edge g174) 9 :=
  LeafCertificates.relabel g174 PendantCases.g68 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg68) (by decide)

def g172p6 : Rule (edge g172) :=
  labelled_rule g172 g7 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg7) (by exact @boundg174) (by decide) (by decide)

def g175 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g176 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg176 : Universal (edge g176) 7 :=
  LeafCertificates.relabel g176 g141 ([2, 0, 1, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg141) (by decide)

def g175p5 : Rule (edge g175) :=
  labelled_rule g175 g7 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg176) (by decide) (by decide)

def g177 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g178 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg178 : Universal (edge g178) 6 :=
  LeafCertificates.relabel g178 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g177p4 : Rule (edge g177) :=
  labelled_rule g177 g7 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg178) (by decide) (by decide)

def g177p1 : Rule (edge g177) :=
  labelled_rule g177 g9 g13 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg9) (by exact @boundg13) (by decide) (by decide)

def g179 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g179p4 : Rule (edge g179) :=
  labelled_rule g179 g46 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg46) (by exact @boundg178) (by decide) (by decide)

def g180 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g181 : Edges 5 := [(1,0), (2,1)]

theorem boundg181 : Universal (edge g181) 5 :=
  LeafCertificates.relabel g181 PortBatch.g393 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g180p3 : Rule (edge g180) :=
  labelled_rule g180 g46 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg46) (by exact @boundg181) (by decide) (by decide)

def g182 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg182 : Universal (edge g182) 8 :=
  LeafCertificates.relabel g182 g170 ([3, 0, 4, 5, 1, 2]).get true (by decide) (by decide) (by exact @boundg170) (by decide)

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g2 g182 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg2) (by exact @boundg182) (by decide) (by decide)

def g183 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg183 : Universal (edge g183) 9 :=
  LeafCertificates.relabel g183 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g180p7 : Rule (edge g180) :=
  labelled_rule g180 g4 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg4) (by exact @boundg183) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 10 :=
  by_window ([g180p3, g180p1, g180p7] : List (Rule (edge g180))).get 10 0 5 (by decide) (by decide)

def g179p2 : Rule (edge g179) :=
  labelled_rule g179 g4 g180 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg180) (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 12 :=
  by_window ([g179p4, g179p2] : List (Rule (edge g179))).get 12 0 6 (by decide) (by decide)

def g177p8 : Rule (edge g177) :=
  labelled_rule g177 g4 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg179) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 14 :=
  by_window ([g177p4, g177p1, g177p8] : List (Rule (edge g177))).get 14 0 6 (by decide) (by decide)

def g175p2 : Rule (edge g175) :=
  labelled_rule g175 g4 g177 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg177) (by decide) (by decide)

def g184 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g184p5 : Rule (edge g184) :=
  labelled_rule g184 g4 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg176) (by decide) (by decide)

def g184p1 : Rule (edge g184) :=
  labelled_rule g184 g115 g57 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg115) (by exact @boundg57) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 12 :=
  by_window ([g184p5, g184p1] : List (Rule (edge g184))).get 12 0 6 (by decide) (by decide)

def g175p8 : Rule (edge g175) :=
  labelled_rule g175 g9 g184 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg184) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 16 :=
  by_window ([g175p5, g175p2, g175p8] : List (Rule (edge g175))).get 16 0 7 (by decide) (by decide)

def g172p2 : Rule (edge g172) :=
  labelled_rule g172 g4 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg175) (by decide) (by decide)

def g185 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8)]

theorem boundg185 : Universal (edge g185) 13 :=
  LeafCertificates.relabel g185 PendantCases.g67 ([1, 2, 3, 4, 5, 6, 0, 7, 8]).get false (by decide) (by decide) (by exact @PendantCases.boundg67) (by decide)

def g172p9 : Rule (edge g172) :=
  labelled_rule g172 g9 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 13 (by exact @boundg9) (by exact @boundg185) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 18 :=
  by_window ([g172p6, g172p2, g172p9] : List (Rule (edge g172))).get 18 0 9 (by decide) (by decide)

theorem boundg173 : Universal (edge g173) 2 :=
  LeafCertificates.relabel g173 g46 ([1, 0]).get false (by decide) (by decide) (by exact @boundg46) (by decide)

theorem boundg171 : Universal (edge g171) 18 :=
  combine_pieces g171 g172 g173 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg172) (by exact @boundg173) (by decide) (by decide)

def g166p0 : Rule (edge g166) :=
  labelled_rule g166 g115 g171 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 18 (by exact @boundg115) (by exact @boundg171) (by decide) (by decide)

def g186 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g187 : Edges 17 := [(0,8), (0,9), (0,10), (1,0), (1,2), (1,11), (2,3), (2,4), (2,5), (6,0), (7,6), (11,14), (12,11), (13,11), (14,15), (14,16)]

noncomputable def middle4grade : Fin 17 → ℕ := ([14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g187) 28 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g187) middle4grade 28 12 17 {0}
    [(1,0,false,0), (6,0,false,0), (2,1,true,0), (11,1,true,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (14,11,true,0), (12,11,false,0), (13,11,false,0), (15,14,true,0), (16,14,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g187) (edge g2) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g188 : Edges 16 := [(0,5), (2,1), (3,1), (4,1), (5,6), (7,0), (8,0), (9,0), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g189 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g190 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg190 : Universal (edge g190) 6 :=
  LeafCertificates.relabel g190 g143 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg143) (by decide)

theorem boundg189 : Universal (edge g189) 12 :=
  combine_pieces g189 g190 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg190) (by exact @boundg38) (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 18 :=
  combine_pieces g188 g170 g189 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg170) (by exact @boundg189) (by decide) (by decide)

def g186p1 : Rule (edge g186) :=
  labelled_rule g186 g188 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg188) (by exact @boundg4) (by decide) (by decide)

def g191 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg191 : Universal (edge g191) 16 :=
  combine_pieces g191 g175 g173 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg175) (by exact @boundg173) (by decide) (by decide)

def g186p0 : Rule (edge g186) :=
  labelled_rule g186 g115 g191 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @boundg115) (by exact @boundg191) (by decide) (by decide)

def g192 : Edges 16 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,0), (10,1), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g193 : Edges 16 := [(0,7), (0,8), (0,9), (1,0), (1,2), (1,10), (2,3), (2,4), (5,0), (6,5), (10,13), (11,10), (12,10), (13,14), (13,15)]

noncomputable def middle5grade : Fin 16 → ℕ := ([13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g193) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g193) middle5grade 26 12 15 {0}
    [(7,0,true,0), (1,0,false,0), (5,0,false,0), (2,1,true,0), (10,1,true,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (13,10,true,0), (11,10,false,0), (12,10,false,0), (14,13,true,0), (15,13,true,0), (8,0,true,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g193) (edge g2) middle5grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g194 : Edges 15 := [(0,4), (2,1), (3,1), (4,5), (6,0), (7,0), (8,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

def g195 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg195 : Universal (edge g195) 10 :=
  combine_pieces g195 g38 g7 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg38) (by exact @boundg7) (by decide) (by decide)

theorem boundg194 : Universal (edge g194) 16 :=
  combine_pieces g194 g170 g195 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 10 (by exact @boundg170) (by exact @boundg195) (by decide) (by decide)

def g192p1 : Rule (edge g192) :=
  labelled_rule g192 g194 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg194) (by exact @boundg4) (by decide) (by decide)

def g196 : Edges 12 := [(1,0), (2,1), (3,1), (4,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg196 : Universal (edge g196) 14 :=
  combine_pieces g196 g177 g173 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg177) (by exact @boundg173) (by decide) (by decide)

def g192p0 : Rule (edge g192) :=
  labelled_rule g192 g115 g196 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 14 (by exact @boundg115) (by exact @boundg196) (by decide) (by decide)

def g197 : Edges 15 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,0), (9,1), (9,10), (9,11), (12,9), (13,12), (14,12)]

def g198 : Edges 11 := [(1,0), (2,1), (3,4), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g199 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g199p3 : Rule (edge g199) :=
  labelled_rule g199 g7 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg7) (by exact @boundg181) (by decide) (by decide)

def g200 : Edges 6 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

noncomputable def middle6grade : Fin 6 → ℕ := ([0, 0, 0, 4, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g200) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g200) middle6grade 9 4 4 {3}
    [(0,3,true,0), (4,3,true,0), (5,3,true,0), (1,0,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g200) (edge g2) middle6grade {3} ([0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g201 : Edges 5 := [(1,0), (2,3), (2,4)]

theorem boundg201 : Universal (edge g201) 5 :=
  LeafCertificates.relabel g201 PortPilot.g35 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g200p0 : Rule (edge g200) :=
  labelled_rule g200 g201 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg201) (by exact @boundg4) (by decide) (by decide)

def g200p3 : Rule (edge g200) :=
  labelled_rule g200 g4 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg181) (by decide) (by decide)

theorem boundg200 : Universal (edge g200) 9 :=
  ScoreSeed.by_scores ([g200p0, g200p3] : List (Rule (edge g200))).get 9 4 4 (by decide) middle6

def g199p6 : Rule (edge g199) :=
  labelled_rule g199 g9 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg200) (by decide) (by decide)

theorem boundg199 : Universal (edge g199) 13 :=
  by_window ([g199p3, g199p6] : List (Rule (edge g199))).get 13 2 5 (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 13 :=
  combine_pieces g198 g199 g173 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg199) (by exact @boundg173) (by decide) (by decide)

def g197p0 : Rule (edge g197) :=
  labelled_rule g197 g115 g198 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 13 (by exact @boundg115) (by exact @boundg198) (by decide) (by decide)

def g202 : Edges 14 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g203 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0)]

def g204 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0)]

def g205 : Edges 5 := [(1,0), (2,1), (3,4)]

theorem boundg205 : Universal (edge g205) 5 :=
  LeafCertificates.relabel g205 PortPilot.g21 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g204p0 : Rule (edge g204) :=
  labelled_rule g204 g9 g205 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg205) (by decide) (by decide)

def g206 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (5,0)]

theorem boundg206 : Universal (edge g206) 7 :=
  LeafCertificates.relabel g206 PortBatch.g116 ([1, 2, 0, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

def g204p2 : Rule (edge g204) :=
  labelled_rule g204 g2 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @boundg2) (by exact @boundg206) (by decide) (by decide)

def g207 : Edges 7 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0)]

theorem boundg207 : Universal (edge g207) 9 :=
  LeafCertificates.relabel g207 PendantCorners06.g104 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg104) (by decide)

def g204p3 : Rule (edge g204) :=
  labelled_rule g204 g4 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg4) (by exact @boundg207) (by decide) (by decide)

theorem boundg204 : Universal (edge g204) 10 :=
  by_window ([g204p0, g204p2, g204p3] : List (Rule (edge g204))).get 10 0 5 (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 10 :=
  combine_pieces g203 g204 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg204) (by exact @boundg9) (by decide) (by decide)

def g202p8 : Rule (edge g202) :=
  labelled_rule g202 g7 g203 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg7) (by exact @boundg203) (by decide) (by decide)

def g202p0 : Rule (edge g202) :=
  labelled_rule g202 g9 g198 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @boundg9) (by exact @boundg198) (by decide) (by decide)

def g208 : Edges 13 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g209 : Edges 9 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0)]

theorem boundg209 : Universal (edge g209) 9 :=
  combine_pieces g209 g207 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg207) (by exact @boundg9) (by decide) (by decide)

def g208p7 : Rule (edge g208) :=
  labelled_rule g208 g7 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg7) (by exact @boundg209) (by decide) (by decide)

def g210 : Edges 10 := [(1,0), (2,3), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g211 : Edges 8 := [(1,0), (2,0), (2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg211 : Universal (edge g211) 12 :=
  LeafCertificates.relabel g211 g5 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg210 : Universal (edge g210) 12 :=
  combine_pieces g210 g211 g173 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg211) (by exact @boundg173) (by decide) (by decide)

def g208p0 : Rule (edge g208) :=
  labelled_rule g208 g9 g210 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 12 (by exact @boundg9) (by exact @boundg210) (by decide) (by decide)

def g212 : Edges 12 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g213 : Edges 8 := [(0,1), (0,3), (2,1), (3,4), (5,0)]

theorem boundg213 : Universal (edge g213) 8 :=
  LeafCertificates.relabel g213 PortBatch.g186 ([0, 1, 2, 3, 6, 7, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg186) (by decide)

def g212p6 : Rule (edge g212) :=
  labelled_rule g212 g7 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg7) (by exact @boundg213) (by decide) (by decide)

def g212p0 : Rule (edge g212) :=
  labelled_rule g212 g2 g210 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg2) (by exact @boundg210) (by decide) (by decide)

def g214 : Edges 11 := [(0,1), (0,2), (2,3), (4,0), (5,1), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g215 : Edges 9 := [(1,2), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg215 : Universal (edge g215) 10 :=
  combine_pieces g215 g13 g173 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg13) (by exact @boundg173) (by decide) (by decide)

def g214p0 : Rule (edge g214) :=
  labelled_rule g214 g2 g215 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg2) (by exact @boundg215) (by decide) (by decide)

def g216 : Edges 7 := [(0,1), (0,2), (2,3), (4,0)]

theorem boundg216 : Universal (edge g216) 7 :=
  LeafCertificates.relabel g216 PortBatch.g99 ([0, 1, 2, 5, 6, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg99) (by decide)

def g214p5 : Rule (edge g214) :=
  labelled_rule g214 g7 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg216) (by decide) (by decide)

theorem boundg214 : Universal (edge g214) 15 :=
  by_window ([g214p0, g214p5] : List (Rule (edge g214))).get 15 1 7 (by decide) (by decide)

def g212p2 : Rule (edge g212) :=
  labelled_rule g212 g4 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg4) (by exact @boundg214) (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 16 :=
  by_window ([g212p6, g212p0, g212p2] : List (Rule (edge g212))).get 16 0 8 (by decide) (by decide)

def g208p5 : Rule (edge g208) :=
  labelled_rule g208 g4 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg212) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 18 :=
  by_window ([g208p7, g208p0, g208p5] : List (Rule (edge g208))).get 18 0 9 (by decide) (by decide)

def g202p3 : Rule (edge g202) :=
  labelled_rule g202 g4 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg208) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 20 :=
  by_window ([g202p8, g202p0, g202p3] : List (Rule (edge g202))).get 20 0 10 (by decide) (by decide)

def g197p6 : Rule (edge g197) :=
  labelled_rule g197 g4 g202 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg4) (by exact @boundg202) (by decide) (by decide)

def g217 : Edges 11 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,0)]

def g218 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,0)]

def g218p0 : Rule (edge g218) :=
  labelled_rule g218 g115 g205 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @boundg115) (by exact @boundg205) (by decide) (by decide)

def g219 : Edges 7 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0)]

theorem boundg219 : Universal (edge g219) 9 :=
  LeafCertificates.relabel g219 PortBatch.g114 ([1, 2, 0, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

def g218p2 : Rule (edge g218) :=
  labelled_rule g218 g2 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 9 (by exact @boundg2) (by exact @boundg219) (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 12 :=
  by_window ([g218p0, g218p2] : List (Rule (edge g218))).get 12 1 5 (by decide) (by decide)

theorem boundg217 : Universal (edge g217) 12 :=
  combine_pieces g217 g218 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg218) (by exact @boundg9) (by decide) (by decide)

def g197p9 : Rule (edge g197) :=
  labelled_rule g197 g7 g217 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg7) (by exact @boundg217) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 24 :=
  by_window ([g197p0, g197p6, g197p9] : List (Rule (edge g197))).get 24 0 12 (by decide) (by decide)

def g192p3 : Rule (edge g192) :=
  labelled_rule g192 g4 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg4) (by exact @boundg197) (by decide) (by decide)

def g220 : Edges 13 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g220p0 : Rule (edge g220) :=
  labelled_rule g220 g115 g215 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg115) (by exact @boundg215) (by decide) (by decide)

def g221 : Edges 12 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (7,8), (7,9), (10,7), (11,10)]

def g222 : Edges 8 := [(1,2), (3,0), (3,4), (3,5), (6,3), (7,6)]

theorem boundg222 : Universal (edge g222) 8 :=
  combine_pieces g222 g182 g173 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg182) (by exact @boundg173) (by decide) (by decide)

def g221p0 : Rule (edge g221) :=
  labelled_rule g221 g115 g222 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg115) (by exact @boundg222) (by decide) (by decide)

def g223 : Edges 10 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (7,8), (7,9)]

def g224 : Edges 6 := [(1,2), (3,0), (3,4), (3,5)]

theorem boundg224 : Universal (edge g224) 6 :=
  LeafCertificates.relabel g224 g83 ([1, 0, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg83) (by decide)

def g223p0 : Rule (edge g223) :=
  labelled_rule g223 g115 g224 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg115) (by exact @boundg224) (by decide) (by decide)

def g225 : Edges 9 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0)]

theorem boundg225 : Universal (edge g225) 9 :=
  LeafCertificates.relabel g225 PendantCorners61.g27 ([1, 5, 0, 8, 2, 3, 4, 6, 7]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg27) (by decide)

def g223p7 : Rule (edge g223) :=
  labelled_rule g223 g4 g225 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg225) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 12 :=
  by_window ([g223p0, g223p7] : List (Rule (edge g223))).get 12 0 6 (by decide) (by decide)

def g221p10 : Rule (edge g221) :=
  labelled_rule g221 g2 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0]).get
    1 12 (by exact @boundg2) (by exact @boundg223) (by decide) (by decide)

def g226 : Edges 11 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (7,8), (7,9), (10,7)]

def g227 : Edges 7 := [(1,2), (3,0), (3,4), (3,5), (6,3)]

theorem boundg227 : Universal (edge g227) 7 :=
  LeafCertificates.relabel g227 PortPilot.g9 ([2, 6, 0, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g226p0 : Rule (edge g226) :=
  labelled_rule g226 g115 g227 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @boundg115) (by exact @boundg227) (by decide) (by decide)

def g226p7 : Rule (edge g226) :=
  labelled_rule g226 g2 g225 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg2) (by exact @boundg225) (by decide) (by decide)

def g228 : Edges 10 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,1), (6,7), (6,8), (9,6)]

noncomputable def middle7grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 6, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g228) 13 3 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g228) middle7grade 13 3 6 {6}
    [(1,6,true,0), (0,1,false,0), (2,0,true,0), (3,2,true,0), (7,6,true,0), (8,6,true,0), (4,0,false,0), (5,0,false,0), (9,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g228) (edge g2) middle7grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g228p0 : Rule (edge g228) :=
  labelled_rule g228 g9 g227 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg9) (by exact @boundg227) (by decide) (by decide)

def g229 : Edges 9 := [(0,1), (1,2), (3,0), (4,0), (5,6), (5,7), (8,5)]

def g230 : Edges 5 := [(0,1), (1,2), (3,0), (4,0)]

theorem boundg230 : Universal (edge g230) 6 :=
  LeafCertificates.relabel g230 g120 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @boundg120) (by decide)

theorem boundg229 : Universal (edge g229) 10 :=
  combine_pieces g229 g230 g146 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 5 (by exact @boundg230) (by exact @boundg146) (by decide) (by decide)

def g228p1 : Rule (edge g228) :=
  labelled_rule g228 g229 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg229) (by exact @boundg4) (by decide) (by decide)

def g231 : Edges 8 := [(0,1), (0,2), (2,3), (4,0), (5,0)]

theorem boundg231 : Universal (edge g231) 8 :=
  LeafCertificates.relabel g231 PendantCases.g500 ([4, 5, 0, 1, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg500) (by decide)

def g228p6 : Rule (edge g228) :=
  labelled_rule g228 g2 g231 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg231) (by decide) (by decide)

def g232 : Edges 9 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,1), (6,7), (6,8)]

def g232p0 : Rule (edge g232) :=
  labelled_rule g232 g9 g224 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg9) (by exact @boundg224) (by decide) (by decide)

def g232p6 : Rule (edge g232) :=
  labelled_rule g232 g4 g231 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg231) (by decide) (by decide)

theorem boundg232 : Universal (edge g232) 12 :=
  by_window ([g232p0, g232p6] : List (Rule (edge g232))).get 12 0 6 (by decide) (by decide)

def g228p9 : Rule (edge g228) :=
  labelled_rule g228 g4 g232 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ())]).get
    0 12 (by exact @boundg4) (by exact @boundg232) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 13 :=
  ScoreSeed.by_scores ([g228p0, g228p1, g228p6, g228p9] : List (Rule (edge g228))).get 13 3 6 (by decide) middle7

def g226p4 : Rule (edge g226) :=
  labelled_rule g226 g4 g228 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg228) (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 14 :=
  by_window ([g226p0, g226p7, g226p4] : List (Rule (edge g226))).get 14 0 7 (by decide) (by decide)

def g221p11 : Rule (edge g221) :=
  labelled_rule g221 g4 g226 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ())]).get
    0 14 (by exact @boundg4) (by exact @boundg226) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 16 :=
  by_window ([g221p0, g221p10, g221p11] : List (Rule (edge g221))).get 16 0 8 (by decide) (by decide)

def g220p11 : Rule (edge g220) :=
  labelled_rule g220 g4 g221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg221) (by decide) (by decide)

def g220p7 : Rule (edge g220) :=
  labelled_rule g220 g7 g225 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg7) (by exact @boundg225) (by decide) (by decide)

def g220p10 : Rule (edge g220) :=
  labelled_rule g220 g9 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg223) (by decide) (by decide)

theorem boundg220 : Universal (edge g220) 18 :=
  by_window ([g220p0, g220p11, g220p7, g220p10] : List (Rule (edge g220))).get 18 0 9 (by decide) (by decide)

def g192p2 : Rule (edge g192) :=
  labelled_rule g192 g9 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 18 (by exact @boundg9) (by exact @boundg220) (by decide) (by decide)

theorem boundg192 : Universal (edge g192) 26 :=
  ScoreSeed.by_scores ([g192p1, g192p0, g192p3, g192p2] : List (Rule (edge g192))).get 26 10 13 (by decide) (PortOrder.turn_middle (D:=edge g192) (E:=edge g193) (by decide) middle5 (by decide))

def g186p3 : Rule (edge g186) :=
  labelled_rule g186 g4 g192 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @boundg4) (by exact @boundg192) (by decide) (by decide)

def g233 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0), (11,1), (11,12), (11,13)]

def g234 : Edges 14 := [(0,8), (0,9), (0,10), (1,0), (1,2), (1,11), (2,3), (2,4), (2,5), (6,0), (7,6), (12,11), (13,11)]

noncomputable def middle8grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g234) 22 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g234) middle8grade 22 10 13 {0}
    [(8,0,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (11,1,true,0), (7,6,false,0), (12,11,false,0), (13,11,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g234) (edge g2) middle8grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g235 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (5,6), (7,0), (8,0), (9,0), (10,11), (10,12)]

def g236 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg236 : Universal (edge g236) 8 :=
  LeafCertificates.relabel g236 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg235 : Universal (edge g235) 14 :=
  combine_pieces g235 g170 g236 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg170) (by exact @boundg236) (by decide) (by decide)

def g233p1 : Rule (edge g233) :=
  labelled_rule g233 g235 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg235) (by exact @boundg4) (by decide) (by decide)

def g237 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,6), (7,0), (7,8), (7,9)]

theorem boundg237 : Universal (edge g237) 12 :=
  combine_pieces g237 g184 g173 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg184) (by exact @boundg173) (by decide) (by decide)

def g233p0 : Rule (edge g233) :=
  labelled_rule g233 g115 g237 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @boundg115) (by exact @boundg237) (by decide) (by decide)

def g238 : Edges 13 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0)]

def g239 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0)]

def g240 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,6)]

theorem boundg240 : Universal (edge g240) 7 :=
  LeafCertificates.relabel g240 g227 ([6, 3, 0, 4, 5, 2, 1]).get true (by decide) (by decide) (by exact @boundg227) (by decide)

def g239p0 : Rule (edge g239) :=
  labelled_rule g239 g115 g240 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    3 7 (by exact @boundg115) (by exact @boundg240) (by decide) (by decide)

def g241 : Edges 10 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,0)]

def g242 : Edges 6 := [(1,0), (2,1), (3,1), (4,5)]

theorem boundg242 : Universal (edge g242) 6 :=
  LeafCertificates.relabel g242 PortPilot.g15 ([4, 1, 2, 3, 0, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

def g241p0 : Rule (edge g241) :=
  labelled_rule g241 g115 g242 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg115) (by exact @boundg242) (by decide) (by decide)

def g241p3 : Rule (edge g241) :=
  labelled_rule g241 g4 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg218) (by decide) (by decide)

def g241p2 : Rule (edge g241) :=
  labelled_rule g241 g9 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 9 (by exact @boundg9) (by exact @boundg219) (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 14 :=
  by_window ([g241p0, g241p3, g241p2] : List (Rule (edge g241))).get 14 0 6 (by decide) (by decide)

def g239p3 : Rule (edge g239) :=
  labelled_rule g239 g4 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg241) (by decide) (by decide)

theorem boundg239 : Universal (edge g239) 17 :=
  by_window ([g239p0, g239p3] : List (Rule (edge g239))).get 17 0 7 (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 17 :=
  combine_pieces g238 g239 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    17 2 (by exact @boundg239) (by exact @boundg9) (by decide) (by decide)

def g233p11 : Rule (edge g233) :=
  labelled_rule g233 g4 g238 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg4) (by exact @boundg238) (by decide) (by decide)

theorem boundg233 : Universal (edge g233) 22 :=
  ScoreSeed.by_scores ([g233p1, g233p0, g233p11] : List (Rule (edge g233))).get 22 8 11 (by decide) (PortOrder.turn_middle (D:=edge g233) (E:=edge g234) (by decide) middle8 (by decide))

def g186p14 : Rule (edge g186) :=
  labelled_rule g186 g9 g233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 22 (by exact @boundg9) (by exact @boundg233) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 28 :=
  ScoreSeed.by_scores ([g186p1, g186p0, g186p3, g186p14] : List (Rule (edge g186))).get 28 10 15 (by decide) (PortOrder.turn_middle (D:=edge g186) (E:=edge g187) (by decide) middle4 (by decide))

def g166p3 : Rule (edge g166) :=
  labelled_rule g166 g4 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 28 (by exact @boundg4) (by exact @boundg186) (by decide) (by decide)

theorem proofr52s0 : Universal (edge g166) 32 :=
  ScoreSeed.by_scores ([g166p1, g166p0, g166p3] : List (Rule (edge g166))).get 32 13 17 (by decide) middle3

theorem fixed52s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g122) 1 2 false) 32 :=
  SingleCatalog.placed _ g166 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr52s0) (by decide)

def cell52s0 : ShortWindow.Cell := ⟨52,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g121) 7 true (edge ForkSavingsGroup2.g122) 1
    ForkSavingsGroup2.site052Labels ForkSavingsGroup2.site052Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed52s0)⟩

def g243 : Edges 18 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

noncomputable def middle9grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g243) 32 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g243) middle9grade 32 13 17 {12}
    [(1,12,true,0), (13,12,true,0), (15,12,false,0), (0,1,false,0), (2,1,false,0), (16,15,true,0), (17,15,true,0), (7,0,true,0), (9,0,false,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,true,0), (6,2,false,0), (11,0,false,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g243) (edge g2) middle9grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g244 : Edges 17 := [(0,6), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,0), (10,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g245 : Edges 12 := [(0,1), (1,2), (3,0), (4,0), (5,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg245 : Universal (edge g245) 14 :=
  combine_pieces g245 g170 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg170) (by exact @boundg50) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 19 :=
  combine_pieces g244 g168 g245 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg168) (by exact @boundg245) (by decide) (by decide)

def g243p1 : Rule (edge g243) :=
  labelled_rule g243 g244 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg244) (by exact @boundg4) (by decide) (by decide)

def g246 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g247 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g247p6 : Rule (edge g247) :=
  labelled_rule g247 g22 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg22) (by exact @boundg174) (by decide) (by decide)

def g248 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8)]

theorem boundg248 : Universal (edge g248) 13 :=
  combine_pieces g248 g185 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    13 2 (by exact @boundg185) (by exact @boundg9) (by decide) (by decide)

def g247p9 : Rule (edge g247) :=
  labelled_rule g247 g4 g248 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg248) (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 18 :=
  by_window ([g247p6, g247p9] : List (Rule (edge g247))).get 18 0 9 (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 18 :=
  combine_pieces g246 g247 g173 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg247) (by exact @boundg173) (by decide) (by decide)

def g243p0 : Rule (edge g243) :=
  labelled_rule g243 g115 g246 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 18 (by exact @boundg115) (by exact @boundg246) (by decide) (by decide)

def g249 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g250 : Edges 17 := [(0,8), (0,9), (0,10), (1,0), (1,2), (1,11), (2,3), (2,4), (2,5), (6,0), (7,6), (11,14), (12,11), (13,11), (15,14), (16,14)]

noncomputable def middle10grade : Fin 17 → ℕ := ([14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g250) 28 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g250) middle10grade 28 13 17 {0}
    [(8,0,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (11,1,true,0), (7,6,false,0), (14,11,true,0), (12,11,false,0), (15,14,false,0), (16,14,false,0), (13,11,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g250) (edge g2) middle10grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g251 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,6), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g252 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g252p5 : Rule (edge g252) :=
  labelled_rule g252 g22 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg22) (by exact @boundg176) (by decide) (by decide)

def g253 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg253 : Universal (edge g253) 12 :=
  combine_pieces g253 g184 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg184) (by exact @boundg9) (by decide) (by decide)

def g252p8 : Rule (edge g252) :=
  labelled_rule g252 g4 g253 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg253) (by decide) (by decide)

def g252p1 : Rule (edge g252) :=
  labelled_rule g252 g115 g25 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg115) (by exact @boundg25) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 15 :=
  by_window ([g252p5, g252p8, g252p1] : List (Rule (edge g252))).get 15 0 7 (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 15 :=
  combine_pieces g251 g252 g173 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg252) (by exact @boundg173) (by decide) (by decide)

def g249p0 : Rule (edge g249) :=
  labelled_rule g249 g115 g251 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 15 (by exact @boundg115) (by exact @boundg251) (by decide) (by decide)

def g254 : Edges 16 := [(0,5), (2,1), (3,1), (4,1), (5,6), (7,0), (8,0), (9,0), (10,11), (10,12), (13,10), (13,14), (13,15)]

def g255 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg255 : Universal (edge g255) 12 :=
  combine_pieces g255 g190 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg190) (by exact @boundg50) (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 18 :=
  combine_pieces g254 g170 g255 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg170) (by exact @boundg255) (by decide) (by decide)

def g249p1 : Rule (edge g249) :=
  labelled_rule g249 g254 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg254) (by exact @boundg4) (by decide) (by decide)

def g256 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0), (11,1), (11,12), (11,13)]

theorem boundg256 : Universal (edge g256) 22 :=
  combine_pieces g256 g233 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    22 2 (by exact @boundg233) (by exact @boundg9) (by decide) (by decide)

def g249p14 : Rule (edge g249) :=
  labelled_rule g249 g4 g256 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg256) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 28 :=
  ScoreSeed.by_scores ([g249p0, g249p1, g249p14] : List (Rule (edge g249))).get 28 10 14 (by decide) (PortOrder.turn_middle (D:=edge g249) (E:=edge g250) (by decide) middle10 (by decide))

def g243p3 : Rule (edge g243) :=
  labelled_rule g243 g4 g249 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 28 (by exact @boundg4) (by exact @boundg249) (by decide) (by decide)

theorem proofr52s1 : Universal (edge g243) 32 :=
  ScoreSeed.by_scores ([g243p1, g243p0, g243p3] : List (Rule (edge g243))).get 32 13 17 (by decide) middle9

theorem fixed52s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g122) 1 2 true) 32 :=
  SingleCatalog.placed _ g243 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr52s1) (by decide)

def cell52s1 : ShortWindow.Cell := ⟨52,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g121) 7 true (edge ForkSavingsGroup2.g122) 1
    ForkSavingsGroup2.site052Labels ForkSavingsGroup2.site052Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed52s1)⟩

def g257 : Edges 18 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g258 : Edges 18 := [(0,1), (0,6), (0,12), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle11grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g258) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g258) middle11grade 32 11 17 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (12,0,true,0), (7,6,false,0), (15,12,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,15,true,0), (17,15,true,0), (4,2,true,0), (13,12,false,0), (14,12,false,0), (5,2,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g258) (edge g2) middle11grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g259 : Edges 16 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g260 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g261 : Edges 11 := [(0,1), (2,1), (3,1), (4,1), (5,6), (5,7), (8,5), (9,8), (10,8)]

theorem boundg260 : Universal (edge g260) 8 :=
  LeafCertificates.relabel g260 g168 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg168) (by decide)

theorem boundg261 : Universal (edge g261) 13 :=
  LeafCertificates.relabel g261 PortBatch.g846 ([7, 6, 8, 9, 10, 1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg846) (by decide)

theorem boundg259 : Universal (edge g259) 18 :=
  combine_pieces g259 g260 g261 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg260) (by exact @boundg261) (by decide) (by decide)

def g257p0 : Rule (edge g257) :=
  labelled_rule g257 g259 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg259) (by exact @boundg2) (by decide) (by decide)

def g262 : Edges 17 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g263 : Edges 13 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

noncomputable def middle12grade : Fin 13 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g263) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g263) middle12grade 21 9 10 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (9,7,true,0), (10,7,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,false,0), (12,10,false,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g263) (edge g2) middle12grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g264 : Edges 12 := [(0,5), (1,0), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g265 : Edges 9 := [(0,2), (1,0), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g266 : Edges 5 := [(0,2), (1,0)]

theorem boundg266 : Universal (edge g266) 5 :=
  LeafCertificates.relabel g266 g181 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @boundg181) (by decide)

def g265p3 : Rule (edge g265) :=
  labelled_rule g265 g7 g266 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg7) (by exact @boundg266) (by decide) (by decide)

def g267 : Edges 6 := [(0,2), (1,0), (3,0), (3,4), (3,5)]

theorem boundg267 : Universal (edge g267) 8 :=
  LeafCertificates.relabel g267 PortBatch.g901 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

def g265p6 : Rule (edge g265) :=
  labelled_rule g265 g9 g267 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg267) (by decide) (by decide)

def g268 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g268p3 : Rule (edge g268) :=
  labelled_rule g268 g46 g266 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg46) (by exact @boundg266) (by decide) (by decide)

def g269 : Edges 7 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5)]

def g269p2 : Rule (edge g269) :=
  labelled_rule g269 g46 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg46) (by exact @boundg8) (by decide) (by decide)

def g270 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg270 : Universal (edge g270) 7 :=
  LeafCertificates.relabel g270 g87 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg87) (by decide)

def g269p5 : Rule (edge g269) :=
  labelled_rule g269 g2 g270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg270) (by decide) (by decide)

theorem boundg269 : Universal (edge g269) 9 :=
  by_window ([g269p2, g269p5] : List (Rule (edge g269))).get 9 1 4 (by decide) (by decide)

def g268p1 : Rule (edge g268) :=
  labelled_rule g268 g4 g269 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg4) (by exact @boundg269) (by decide) (by decide)

def g268p6 : Rule (edge g268) :=
  labelled_rule g268 g2 g267 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg267) (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 10 :=
  by_window ([g268p3, g268p1, g268p6] : List (Rule (edge g268))).get 10 0 5 (by decide) (by decide)

def g265p7 : Rule (edge g265) :=
  labelled_rule g265 g4 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg268) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 12 :=
  by_window ([g265p3, g265p6, g265p7] : List (Rule (edge g265))).get 12 0 5 (by decide) (by decide)

theorem boundg264 : Universal (edge g264) 12 :=
  combine_pieces g264 g265 g115 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg265) (by exact @boundg115) (by decide) (by decide)

def g263p2 : Rule (edge g263) :=
  labelled_rule g263 g264 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg264) (by exact @boundg4) (by decide) (by decide)

def g271 : Edges 12 := [(0,5), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg271 : Universal (edge g271) 14 :=
  LeafCertificates.relabel g271 g80 ([5, 2, 1, 3, 4, 0, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg80) (by decide)

def g263p1 : Rule (edge g263) :=
  labelled_rule g263 g4 g271 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg271) (by decide) (by decide)

def g272 : Edges 9 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2)]

def g273 : Edges 7 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg273 : Universal (edge g273) 11 :=
  LeafCertificates.relabel g273 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg272 : Universal (edge g272) 11 :=
  combine_pieces g272 g273 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg273) (by exact @boundg9) (by decide) (by decide)

def g263p7 : Rule (edge g263) :=
  labelled_rule g263 g7 g272 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg7) (by exact @boundg272) (by decide) (by decide)

theorem boundg263 : Universal (edge g263) 21 :=
  ScoreSeed.by_scores ([g263p2, g263p1, g263p7] : List (Rule (edge g263))).get 21 9 10 (by decide) middle12

theorem boundg262 : Universal (edge g262) 21 :=
  combine_pieces g262 g263 g190 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 6 (by exact @boundg263) (by exact @boundg190) (by decide) (by decide)

def g257p1 : Rule (edge g257) :=
  labelled_rule g257 g4 g262 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg4) (by exact @boundg262) (by decide) (by decide)

def g274 : Edges 17 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g275 : Edges 14 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle13grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g275) 23 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g275) middle13grade 23 10 11 {0}
    [(1,0,false,0), (2,0,false,0), (8,0,false,0), (3,2,true,0), (9,8,true,0), (10,8,true,0), (11,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (12,11,false,0), (13,11,false,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g275) (edge g2) middle13grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g276 : Edges 12 := [(1,2), (3,2), (4,2), (5,2), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g277 : Edges 7 := [(1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg277 : Universal (edge g277) 8 :=
  combine_pieces g277 g38 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg38) (by exact @boundg2) (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 13 :=
  combine_pieces g276 g260 g277 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg260) (by exact @boundg277) (by decide) (by decide)

def g275p0 : Rule (edge g275) :=
  labelled_rule g275 g276 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg276) (by exact @boundg2) (by decide) (by decide)

def g278 : Edges 13 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg278 : Universal (edge g278) 15 :=
  combine_pieces g278 g265 g190 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg265) (by exact @boundg190) (by decide) (by decide)

def g275p2 : Rule (edge g275) :=
  labelled_rule g275 g4 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg4) (by exact @boundg278) (by decide) (by decide)

def g279 : Edges 10 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

def g280 : Edges 8 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg280 : Universal (edge g280) 12 :=
  LeafCertificates.relabel g280 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

theorem boundg279 : Universal (edge g279) 12 :=
  combine_pieces g279 g280 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg280) (by exact @boundg9) (by decide) (by decide)

def g275p8 : Rule (edge g275) :=
  labelled_rule g275 g7 g279 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg7) (by exact @boundg279) (by decide) (by decide)

def g281 : Edges 13 := [(0,6), (1,0), (2,0), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g282 : Edges 10 := [(0,3), (1,0), (2,0), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g283 : Edges 8 := [(2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg283 : Universal (edge g283) 8 :=
  combine_pieces g283 g38 g9 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg38) (by exact @boundg9) (by decide) (by decide)

def g282p0 : Rule (edge g282) :=
  labelled_rule g282 g283 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg283) (by exact @boundg2) (by decide) (by decide)

def g284 : Edges 6 := [(0,3), (1,0), (2,0)]

theorem boundg284 : Universal (edge g284) 6 :=
  LeafCertificates.relabel g284 g178 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @boundg178) (by decide)

def g282p4 : Rule (edge g282) :=
  labelled_rule g282 g7 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg284) (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 14 :=
  by_window ([g282p0, g282p4] : List (Rule (edge g282))).get 14 4 1 (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 14 :=
  combine_pieces g281 g282 g115 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg282) (by exact @boundg115) (by decide) (by decide)

def g275p3 : Rule (edge g275) :=
  labelled_rule g275 g281 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg281) (by exact @boundg4) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 23 :=
  ScoreSeed.by_scores ([g275p0, g275p2, g275p8, g275p3] : List (Rule (edge g275))).get 23 10 11 (by decide) middle13

theorem boundg274 : Universal (edge g274) 23 :=
  combine_pieces g274 g275 g115 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 3 (by exact @boundg275) (by exact @boundg115) (by decide) (by decide)

def g257p2 : Rule (edge g257) :=
  labelled_rule g257 g274 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    23 0 (by exact @boundg274) (by exact @boundg4) (by decide) (by decide)

theorem proofr53s0 : Universal (edge g257) 32 :=
  ScoreSeed.by_scores ([g257p0, g257p1, g257p2] : List (Rule (edge g257))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g257) (E:=edge g258) (by decide) middle11 (by decide))

theorem fixed53s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g132) 0 2 false) 32 :=
  SingleCatalog.placed _ g257 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr53s0) (by decide)

def cell53s1 : ShortWindow.Cell := ⟨53,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g131) 11 false (edge ForkSavingsGroup2.g132) 0
    ForkSavingsGroup2.site053Labels ForkSavingsGroup2.site053Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed53s0)⟩

def g285 : Edges 18 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

noncomputable def middle14grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g285) 32 14 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge g285) middle14grade 32 14 20 {12}
    [(0,12,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (15,12,false,0), (16,15,true,0), (17,15,true,0), (13,12,true,0), (14,12,true,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g285) (edge g2) middle14grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 20 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g286 : Edges 16 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (10,11), (10,12), (13,10), (13,14), (13,15)]

def g287 : Edges 11 := [(0,1), (2,1), (3,1), (4,1), (5,6), (5,7), (8,5), (8,9), (8,10)]

theorem boundg287 : Universal (edge g287) 13 :=
  combine_pieces g287 g260 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg260) (by exact @boundg50) (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 18 :=
  combine_pieces g286 g260 g287 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg260) (by exact @boundg287) (by decide) (by decide)

def g285p0 : Rule (edge g285) :=
  labelled_rule g285 g286 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg286) (by exact @boundg2) (by decide) (by decide)

def g288 : Edges 17 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g289 : Edges 13 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g290 : Edges 12 := [(0,5), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg290 : Universal (edge g290) 14 :=
  LeafCertificates.relabel g290 g95 ([5, 2, 1, 3, 4, 0, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg95) (by decide)

def g289p1 : Rule (edge g289) :=
  labelled_rule g289 g4 g290 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg290) (by decide) (by decide)

def g289p7 : Rule (edge g289) :=
  labelled_rule g289 g22 g272 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg22) (by exact @boundg272) (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 22 :=
  by_window ([g289p1, g289p7] : List (Rule (edge g289))).get 22 0 11 (by decide) (by decide)

theorem boundg288 : Universal (edge g288) 22 :=
  combine_pieces g288 g289 g190 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 6 (by exact @boundg289) (by exact @boundg190) (by decide) (by decide)

def g285p1 : Rule (edge g285) :=
  labelled_rule g285 g4 g288 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg288) (by decide) (by decide)

def g291 : Edges 17 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g292 : Edges 14 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

noncomputable def middle15grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g292) 23 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g292) middle15grade 23 10 11 {8}
    [(0,8,true,0), (9,8,true,0), (11,8,false,0), (1,0,false,0), (2,0,false,0), (12,11,true,0), (13,11,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,8,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g292) (edge g2) middle15grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g293 : Edges 12 := [(1,2), (3,2), (4,2), (5,2), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g294 : Edges 7 := [(1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg294 : Universal (edge g294) 8 :=
  LeafCertificates.relabel g294 PendantCases.g651 ([4, 1, 2, 3, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg651) (by decide)

theorem boundg293 : Universal (edge g293) 13 :=
  combine_pieces g293 g260 g294 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg260) (by exact @boundg294) (by decide) (by decide)

def g292p0 : Rule (edge g292) :=
  labelled_rule g292 g293 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg293) (by exact @boundg2) (by decide) (by decide)

def g295 : Edges 13 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g296 : Edges 9 := [(0,2), (1,0), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g297 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (3,5)]

theorem boundg297 : Universal (edge g297) 8 :=
  LeafCertificates.relabel g297 PendantCases.g852 ([1, 3, 2, 0, 6, 7, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg852) (by decide)

def g296p6 : Rule (edge g296) :=
  labelled_rule g296 g4 g297 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg297) (by decide) (by decide)

def g296p3 : Rule (edge g296) :=
  labelled_rule g296 g22 g266 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg22) (by exact @boundg266) (by decide) (by decide)

theorem boundg296 : Universal (edge g296) 12 :=
  by_window ([g296p6, g296p3] : List (Rule (edge g296))).get 12 0 5 (by decide) (by decide)

theorem boundg295 : Universal (edge g295) 15 :=
  combine_pieces g295 g296 g190 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg296) (by exact @boundg190) (by decide) (by decide)

def g292p2 : Rule (edge g292) :=
  labelled_rule g292 g4 g295 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg4) (by exact @boundg295) (by decide) (by decide)

def g292p8 : Rule (edge g292) :=
  labelled_rule g292 g22 g279 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg22) (by exact @boundg279) (by decide) (by decide)

def g298 : Edges 13 := [(0,6), (1,0), (2,0), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g299 : Edges 10 := [(0,3), (1,0), (2,0), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g299p4 : Rule (edge g299) :=
  labelled_rule g299 g22 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg22) (by exact @boundg284) (by decide) (by decide)

def g300 : Edges 9 := [(0,3), (1,0), (2,0), (4,0), (4,5), (4,6)]

theorem boundg300 : Universal (edge g300) 10 :=
  LeafCertificates.relabel g300 PendantCases.g900 ([1, 3, 4, 2, 0, 7, 8, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg900) (by decide)

def g299p7 : Rule (edge g299) :=
  labelled_rule g299 g4 g300 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg300) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 14 :=
  by_window ([g299p4, g299p7] : List (Rule (edge g299))).get 14 0 6 (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 14 :=
  combine_pieces g298 g299 g115 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg299) (by exact @boundg115) (by decide) (by decide)

def g292p3 : Rule (edge g292) :=
  labelled_rule g292 g298 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg298) (by exact @boundg4) (by decide) (by decide)

theorem boundg292 : Universal (edge g292) 23 :=
  ScoreSeed.by_scores ([g292p0, g292p2, g292p8, g292p3] : List (Rule (edge g292))).get 23 10 11 (by decide) middle15

theorem boundg291 : Universal (edge g291) 23 :=
  combine_pieces g291 g292 g115 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 3 (by exact @boundg292) (by exact @boundg115) (by decide) (by decide)

def g285p2 : Rule (edge g285) :=
  labelled_rule g285 g291 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    23 0 (by exact @boundg291) (by exact @boundg4) (by decide) (by decide)

def g301 : Edges 14 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7)]

def g302 : Edges 12 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7)]

def g303 : Edges 12 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0)]

noncomputable def middle16grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g303) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g303) middle16grade 21 8 11 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g303) (edge g2) middle16grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g304 : Edges 11 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6)]

theorem boundg304 : Universal (edge g304) 12 :=
  combine_pieces g304 g280 g115 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg280) (by exact @boundg115) (by decide) (by decide)

def g302p2 : Rule (edge g302) :=
  labelled_rule g302 g304 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg304) (by exact @boundg4) (by decide) (by decide)

def g305 : Edges 11 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6)]

theorem boundg305 : Universal (edge g305) 13 :=
  combine_pieces g305 g273 g190 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @boundg273) (by exact @boundg190) (by decide) (by decide)

def g302p1 : Rule (edge g302) :=
  labelled_rule g302 g4 g305 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg305) (by decide) (by decide)

theorem boundg302 : Universal (edge g302) 21 :=
  ScoreSeed.by_scores ([g302p2, g302p1] : List (Rule (edge g302))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge g302) (E:=edge g303) (by decide) middle16 (by decide))

theorem boundg301 : Universal (edge g301) 21 :=
  combine_pieces g301 g302 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    21 2 (by exact @boundg302) (by exact @boundg9) (by decide) (by decide)

def g285p12 : Rule (edge g285) :=
  labelled_rule g285 g22 g301 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg22) (by exact @boundg301) (by decide) (by decide)

theorem proofr53s1 : Universal (edge g285) 32 :=
  ScoreSeed.by_scores ([g285p0, g285p1, g285p2, g285p12] : List (Rule (edge g285))).get 32 14 20 (by decide) middle14

theorem fixed53s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g132) 0 2 true) 32 :=
  SingleCatalog.placed _ g285 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr53s1) (by decide)

def cell53s0 : ShortWindow.Cell := ⟨53,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g131) 11 false (edge ForkSavingsGroup2.g132) 0
    ForkSavingsGroup2.site053Labels ForkSavingsGroup2.site053Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed53s1)⟩

def g306 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g307 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (10,9), (10,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle17grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g307) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g307) middle17grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (11,10,true,0), (6,5,true,0), (13,12,false,0), (7,6,false,0), (8,6,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g307) (edge g2) middle17grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g308 : Edges 17 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (10,9), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g309 : Edges 13 := [(1,0), (1,2), (1,3), (4,5), (6,5), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g310 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg310 : Universal (edge g310) 10 :=
  LeafCertificates.relabel g310 g195 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg195) (by decide)

theorem boundg309 : Universal (edge g309) 14 :=
  combine_pieces g309 g57 g310 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg57) (by exact @boundg310) (by decide) (by decide)

theorem boundg308 : Universal (edge g308) 18 :=
  combine_pieces g308 g41 g309 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg41) (by exact @boundg309) (by decide) (by decide)

def g306p0 : Rule (edge g306) :=
  labelled_rule g306 g308 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg308) (by exact @boundg4) (by decide) (by decide)

def g311 : Edges 17 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (10,9), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g312 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g313 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g314 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g315 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (6,5)]

theorem boundg315 : Universal (edge g315) 7 :=
  LeafCertificates.relabel g315 PortPilot.g86 ([4, 0, 1, 2, 3, 6, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g314p5 : Rule (edge g314) :=
  labelled_rule g314 g4 g315 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg315) (by decide) (by decide)

def g316 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg316 : Universal (edge g316) 4 :=
  LeafCertificates.relabel g316 g103 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg103) (by decide)

def g314p1 : Rule (edge g314) :=
  labelled_rule g314 g22 g316 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg22) (by exact @boundg316) (by decide) (by decide)

theorem boundg314 : Universal (edge g314) 11 :=
  by_window ([g314p5, g314p1] : List (Rule (edge g314))).get 11 0 4 (by decide) (by decide)

theorem boundg313 : Universal (edge g313) 11 :=
  combine_pieces g313 g314 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg314) (by exact @boundg9) (by decide) (by decide)

def g312p8 : Rule (edge g312) :=
  labelled_rule g312 g7 g313 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg7) (by exact @boundg313) (by decide) (by decide)

def g317 : Edges 13 := [(1,0), (4,0), (4,5), (6,5), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g318 : Edges 11 := [(1,0), (2,0), (2,3), (4,3), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g319 : Edges 10 := [(1,0), (3,2), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg319 : Universal (edge g319) 12 :=
  LeafCertificates.relabel g319 g210 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg210) (by decide)

def g318p2 : Rule (edge g318) :=
  labelled_rule g318 g4 g319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg319) (by decide) (by decide)

def g320 : Edges 7 := [(1,0), (2,0), (2,3), (4,3)]

def g321 : Edges 5 := [(1,0), (2,0), (2,3), (4,3)]

theorem boundg321 : Universal (edge g321) 8 :=
  LeafCertificates.relabel g321 PortBatch.g603 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg603) (by decide)

theorem boundg320 : Universal (edge g320) 8 :=
  combine_pieces g320 g321 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    8 2 (by exact @boundg321) (by exact @boundg9) (by decide) (by decide)

def g318p5 : Rule (edge g318) :=
  labelled_rule g318 g7 g320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg7) (by exact @boundg320) (by decide) (by decide)

theorem boundg318 : Universal (edge g318) 16 :=
  by_window ([g318p2, g318p5] : List (Rule (edge g318))).get 16 0 8 (by decide) (by decide)

theorem boundg317 : Universal (edge g317) 16 :=
  combine_pieces g317 g318 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg318) (by exact @boundg9) (by decide) (by decide)

def g312p2 : Rule (edge g312) :=
  labelled_rule g312 g4 g317 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg317) (by decide) (by decide)

theorem boundg312 : Universal (edge g312) 22 :=
  by_window ([g312p8, g312p2] : List (Rule (edge g312))).get 22 0 11 (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 22 :=
  combine_pieces g311 g312 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @boundg312) (by exact @boundg7) (by decide) (by decide)

def g306p1 : Rule (edge g306) :=
  labelled_rule g306 g4 g311 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg311) (by decide) (by decide)

theorem proofr56s0 : Universal (edge g306) 32 :=
  ScoreSeed.by_scores ([g306p0, g306p1] : List (Rule (edge g306))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g306) (E:=edge g307) (by decide) middle17 (by decide))

theorem fixed56s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g19) 0 2 false) 32 :=
  SingleCatalog.placed _ g306 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr56s0) (by decide)

def cell56s0 : ShortWindow.Cell := ⟨56,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g18) 12 true (edge ForkSavingsGroup3.g19) 0
    ForkSavingsGroup3.site056Labels ForkSavingsGroup3.site056Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed56s0)⟩

def g322 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g323 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (9,10), (11,10), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle18grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g323) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g323) middle18grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (10,9,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g323) (edge g2) middle18grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g324 : Edges 17 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg324 : Universal (edge g324) 18 :=
  LeafCertificates.relabel g324 g308 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg308) (by decide)

def g322p0 : Rule (edge g322) :=
  labelled_rule g322 g324 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg324) (by exact @boundg4) (by decide) (by decide)

def g325 : Edges 17 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (9,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g326 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g327 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g328 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g329 : Edges 7 := [(1,0), (4,0), (5,4), (5,6)]

def g330 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg330 : Universal (edge g330) 5 :=
  LeafCertificates.relabel g330 g45 ([3, 4, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg45) (by decide)

theorem boundg329 : Universal (edge g329) 7 :=
  combine_pieces g329 g330 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg330) (by exact @boundg9) (by decide) (by decide)

def g328p2 : Rule (edge g328) :=
  labelled_rule g328 g4 g329 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg329) (by decide) (by decide)

def g331 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg331 : Universal (edge g331) 4 :=
  LeafCertificates.relabel g331 g60 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg60) (by decide)

def g328p1 : Rule (edge g328) :=
  labelled_rule g328 g22 g331 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg22) (by exact @boundg331) (by decide) (by decide)

theorem boundg328 : Universal (edge g328) 11 :=
  by_window ([g328p2, g328p1] : List (Rule (edge g328))).get 11 0 4 (by decide) (by decide)

theorem boundg327 : Universal (edge g327) 11 :=
  combine_pieces g327 g328 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg328) (by exact @boundg9) (by decide) (by decide)

def g326p8 : Rule (edge g326) :=
  labelled_rule g326 g7 g327 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg7) (by exact @boundg327) (by decide) (by decide)

def g332 : Edges 13 := [(1,0), (4,0), (5,4), (5,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g333 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g334 : Edges 7 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg334 : Universal (edge g334) 7 :=
  LeafCertificates.relabel g334 g329 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @boundg329) (by decide)

def g333p5 : Rule (edge g333) :=
  labelled_rule g333 g7 g334 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg334) (by decide) (by decide)

def g335 : Edges 10 := [(1,0), (2,0), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g336 : Edges 9 := [(1,0), (2,0), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g336p0 : Rule (edge g336) :=
  labelled_rule g336 g283 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg283) (by exact @boundg4) (by decide) (by decide)

def g337 : Edges 5 := [(1,0), (2,0)]

theorem boundg337 : Universal (edge g337) 5 :=
  LeafCertificates.relabel g337 PendantCases.g701 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PendantCases.boundg701) (by decide)

def g336p3 : Rule (edge g336) :=
  labelled_rule g336 g7 g337 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg7) (by exact @boundg337) (by decide) (by decide)

theorem boundg336 : Universal (edge g336) 13 :=
  by_window ([g336p0, g336p3] : List (Rule (edge g336))).get 13 4 0 (by decide) (by decide)

theorem boundg335 : Universal (edge g335) 13 :=
  combine_pieces g335 g336 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg336) (by exact @boundg2) (by decide) (by decide)

def g333p3 : Rule (edge g333) :=
  labelled_rule g333 g4 g335 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg335) (by decide) (by decide)

def g333p2 : Rule (edge g333) :=
  labelled_rule g333 g173 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 12 (by exact @boundg173) (by exact @boundg211) (by decide) (by decide)

theorem boundg333 : Universal (edge g333) 16 :=
  by_window ([g333p5, g333p3, g333p2] : List (Rule (edge g333))).get 16 0 7 (by decide) (by decide)

theorem boundg332 : Universal (edge g332) 16 :=
  combine_pieces g332 g333 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg333) (by exact @boundg9) (by decide) (by decide)

def g326p2 : Rule (edge g326) :=
  labelled_rule g326 g4 g332 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg332) (by decide) (by decide)

theorem boundg326 : Universal (edge g326) 22 :=
  by_window ([g326p8, g326p2] : List (Rule (edge g326))).get 22 0 11 (by decide) (by decide)

theorem boundg325 : Universal (edge g325) 22 :=
  combine_pieces g325 g326 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @boundg326) (by exact @boundg7) (by decide) (by decide)

def g322p1 : Rule (edge g322) :=
  labelled_rule g322 g4 g325 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg325) (by decide) (by decide)

theorem proofr57s0 : Universal (edge g322) 32 :=
  ScoreSeed.by_scores ([g322p0, g322p1] : List (Rule (edge g322))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g322) (E:=edge g323) (by decide) middle18 (by decide))

theorem fixed57s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g28) 0 2 false) 32 :=
  SingleCatalog.placed _ g322 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr57s0) (by decide)

def cell57s0 : ShortWindow.Cell := ⟨57,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g27) 12 true (edge ForkSavingsGroup3.g28) 0
    ForkSavingsGroup3.site057Labels ForkSavingsGroup3.site057Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed57s0)⟩

def g338 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g339 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (10,9), (10,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle19grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g339) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g339) middle19grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,false,0), (11,10,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g339) (edge g2) middle19grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g340 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (10,9), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg340 : Universal (edge g340) 18 :=
  combine_pieces g340 g57 g309 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg57) (by exact @boundg309) (by decide) (by decide)

def g338p0 : Rule (edge g338) :=
  labelled_rule g338 g340 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg340) (by exact @boundg4) (by decide) (by decide)

def g338p1 : Rule (edge g338) :=
  labelled_rule g338 g22 g312 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 22 (by exact @boundg22) (by exact @boundg312) (by decide) (by decide)

def g341 : Edges 17 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (10,9), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g342 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

noncomputable def middle20grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g342) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g342) middle20grade 26 12 15 {9}
    [(0,9,true,0), (12,9,false,0), (1,0,false,0), (2,0,false,0), (6,0,false,0), (13,12,false,0), (14,12,false,0), (3,2,false,0), (7,6,true,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g342) (edge g2) middle20grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g343 : Edges 14 := [(2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g344 : Edges 10 := [(1,2), (3,2), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g345 : Edges 4 := [(1,2), (3,2)]

theorem boundg345 : Universal (edge g345) 4 :=
  LeafCertificates.relabel g345 PortBatch.g550 ([0, 2, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg344 : Universal (edge g344) 10 :=
  combine_pieces g344 g38 g345 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg38) (by exact @boundg345) (by decide) (by decide)

theorem boundg343 : Universal (edge g343) 14 :=
  combine_pieces g343 g57 g344 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 10 (by exact @boundg57) (by exact @boundg344) (by decide) (by decide)

def g342p0 : Rule (edge g342) :=
  labelled_rule g342 g343 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg343) (by exact @boundg4) (by decide) (by decide)

def g346 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (3,5), (7,6), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g347 : Edges 12 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g348 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g349 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg349 : Universal (edge g349) 8 :=
  LeafCertificates.relabel g349 g44 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg44) (by decide)

theorem boundg348 : Universal (edge g348) 8 :=
  combine_pieces g348 g349 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg349) (by exact @boundg9) (by decide) (by decide)

def g347p6 : Rule (edge g347) :=
  labelled_rule g347 g7 g348 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg7) (by exact @boundg348) (by decide) (by decide)

def g350 : Edges 11 := [(1,0), (2,0), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

theorem boundg350 : Universal (edge g350) 13 :=
  combine_pieces g350 g336 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg336) (by exact @boundg9) (by decide) (by decide)

def g347p3 : Rule (edge g347) :=
  labelled_rule g347 g4 g350 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg350) (by decide) (by decide)

theorem boundg347 : Universal (edge g347) 17 :=
  by_window ([g347p6, g347p3] : List (Rule (edge g347))).get 17 0 8 (by decide) (by decide)

theorem boundg346 : Universal (edge g346) 17 :=
  combine_pieces g346 g347 g46 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg347) (by exact @boundg46) (by decide) (by decide)

def g342p6 : Rule (edge g342) :=
  labelled_rule g342 g4 g346 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg4) (by exact @boundg346) (by decide) (by decide)

def g342p2 : Rule (edge g342) :=
  labelled_rule g342 g22 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @boundg22) (by exact @boundg318) (by decide) (by decide)

theorem boundg342 : Universal (edge g342) 26 :=
  ScoreSeed.by_scores ([g342p0, g342p6, g342p2] : List (Rule (edge g342))).get 26 12 15 (by decide) middle20

theorem boundg341 : Universal (edge g341) 26 :=
  combine_pieces g341 g342 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg342) (by exact @boundg9) (by decide) (by decide)

def g338p2 : Rule (edge g338) :=
  labelled_rule g338 g4 g341 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg341) (by decide) (by decide)

theorem proofr58s0 : Universal (edge g338) 32 :=
  ScoreSeed.by_scores ([g338p0, g338p1, g338p2] : List (Rule (edge g338))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g338) (E:=edge g339) (by decide) middle19 (by decide))

theorem fixed58s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g35) 0 2 false) 32 :=
  SingleCatalog.placed _ g338 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr58s0) (by decide)

def cell58s0 : ShortWindow.Cell := ⟨58,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g34) 12 true (edge ForkSavingsGroup3.g35) 0
    ForkSavingsGroup3.site058Labels ForkSavingsGroup3.site058Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed58s0)⟩

def g351 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g352 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (9,10), (11,10), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle21grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g352) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g352) middle21grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g352) (edge g2) middle21grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g353 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g354 : Edges 13 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g355 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg355 : Universal (edge g355) 10 :=
  LeafCertificates.relabel g355 g310 ([0, 1, 2, 6, 7, 8, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg310) (by decide)

theorem boundg354 : Universal (edge g354) 14 :=
  combine_pieces g354 g57 g355 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg57) (by exact @boundg355) (by decide) (by decide)

theorem boundg353 : Universal (edge g353) 18 :=
  combine_pieces g353 g57 g354 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg57) (by exact @boundg354) (by decide) (by decide)

def g351p0 : Rule (edge g351) :=
  labelled_rule g351 g353 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg353) (by exact @boundg4) (by decide) (by decide)

def g356 : Edges 17 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (9,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g357 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

def g358 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8)]

def g359 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8)]

def g360 : Edges 8 := [(1,0), (2,0), (5,0), (6,5), (6,7)]

theorem boundg360 : Universal (edge g360) 8 :=
  LeafCertificates.relabel g360 g348 ([3, 4, 5, 6, 7, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg348) (by decide)

def g359p3 : Rule (edge g359) :=
  labelled_rule g359 g4 g360 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg360) (by decide) (by decide)

def g359p2 : Rule (edge g359) :=
  labelled_rule g359 g22 g330 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg22) (by exact @boundg330) (by decide) (by decide)

theorem boundg359 : Universal (edge g359) 12 :=
  by_window ([g359p3, g359p2] : List (Rule (edge g359))).get 12 0 5 (by decide) (by decide)

theorem boundg358 : Universal (edge g358) 12 :=
  combine_pieces g358 g359 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg359) (by exact @boundg9) (by decide) (by decide)

def g357p9 : Rule (edge g357) :=
  labelled_rule g357 g7 g358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg7) (by exact @boundg358) (by decide) (by decide)

def g361 : Edges 14 := [(1,0), (2,0), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g362 : Edges 12 := [(1,0), (2,0), (3,0), (4,3), (4,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g363 : Edges 8 := [(1,0), (2,0), (3,0), (4,3), (4,5)]

theorem boundg363 : Universal (edge g363) 8 :=
  LeafCertificates.relabel g363 g360 ([0, 1, 2, 5, 6, 7, 3, 4]).get false (by decide) (by decide) (by exact @boundg360) (by decide)

def g362p6 : Rule (edge g362) :=
  labelled_rule g362 g7 g363 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg7) (by exact @boundg363) (by decide) (by decide)

def g362p3 : Rule (edge g362) :=
  labelled_rule g362 g173 g336 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @boundg173) (by exact @boundg336) (by decide) (by decide)

def g364 : Edges 11 := [(1,0), (2,0), (3,0), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g365 : Edges 10 := [(1,0), (2,0), (3,0), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g366 : Edges 9 := [(3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg366 : Universal (edge g366) 9 :=
  combine_pieces g366 g38 g115 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg38) (by exact @boundg115) (by decide) (by decide)

def g365p0 : Rule (edge g365) :=
  labelled_rule g365 g366 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg366) (by exact @boundg4) (by decide) (by decide)

def g367 : Edges 6 := [(1,0), (2,0), (3,0)]

theorem boundg367 : Universal (edge g367) 6 :=
  LeafCertificates.relabel g367 PendantCases.g171 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg171) (by decide)

def g365p4 : Rule (edge g365) :=
  labelled_rule g365 g7 g367 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg367) (by decide) (by decide)

theorem boundg365 : Universal (edge g365) 15 :=
  by_window ([g365p0, g365p4] : List (Rule (edge g365))).get 15 4 0 (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 15 :=
  combine_pieces g364 g365 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @boundg365) (by exact @boundg2) (by decide) (by decide)

def g362p4 : Rule (edge g362) :=
  labelled_rule g362 g4 g364 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg4) (by exact @boundg364) (by decide) (by decide)

theorem boundg362 : Universal (edge g362) 17 :=
  by_window ([g362p6, g362p3, g362p4] : List (Rule (edge g362))).get 17 0 8 (by decide) (by decide)

theorem boundg361 : Universal (edge g361) 17 :=
  combine_pieces g361 g362 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg362) (by exact @boundg9) (by decide) (by decide)

def g357p3 : Rule (edge g357) :=
  labelled_rule g357 g4 g361 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg4) (by exact @boundg361) (by decide) (by decide)

theorem boundg357 : Universal (edge g357) 24 :=
  by_window ([g357p9, g357p3] : List (Rule (edge g357))).get 24 0 12 (by decide) (by decide)

theorem boundg356 : Universal (edge g356) 24 :=
  combine_pieces g356 g357 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @boundg357) (by exact @boundg9) (by decide) (by decide)

def g351p2 : Rule (edge g351) :=
  labelled_rule g351 g4 g356 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg356) (by decide) (by decide)

def g351p1 : Rule (edge g351) :=
  labelled_rule g351 g22 g326 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 22 (by exact @boundg22) (by exact @boundg326) (by decide) (by decide)

theorem proofr59s0 : Universal (edge g351) 32 :=
  ScoreSeed.by_scores ([g351p0, g351p2, g351p1] : List (Rule (edge g351))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g351) (E:=edge g352) (by decide) middle21 (by decide))

theorem fixed59s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g42) 0 2 false) 32 :=
  SingleCatalog.placed _ g351 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr59s0) (by decide)

def cell59s0 : ShortWindow.Cell := ⟨59,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g41) 12 true (edge ForkSavingsGroup3.g42) 0
    ForkSavingsGroup3.site059Labels ForkSavingsGroup3.site059Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed59s0)⟩

def cells : List ShortWindow.Cell := [cell40s0, cell40s1, cell41s0, cell41s1, cell42s0, cell42s1, cell43s0, cell43s1, cell44s0, cell45s0, cell45s1, cell46s0, cell46s1, cell50s0, cell50s1, cell51s1, cell51s0, cell52s0, cell52s1, cell53s1, cell53s0, cell56s0, cell57s0, cell58s0, cell59s0]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group2
