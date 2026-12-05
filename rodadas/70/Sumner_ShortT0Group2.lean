import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group2
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (14,13), (15,13)]

def g1 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,13), (13,14), (13,15)]

def targetg0at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg0at28mid : PortOrder.Middle (edge g1) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) targetg0at28grade 28 12 15 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) targetg0at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 0 := []

def g4 : Edges 15 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (13,12), (14,12)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g5 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g6 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

def g7 : Edges 9 := [(1,0), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g8 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,2)]

def g9 : Edges 2 := []

theorem boundg8 : Universal (edge g8) 10 :=
  LeafCertificates.relabel g8 PendantCorners09.g54 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg54) (by decide)

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg7 : Universal (edge g7) 10 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g5p2 : Rule (edge g5) :=
  labelled_rule g5 g3 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg7) (by decide) (by decide)

def g10 : Edges 4 := []

def g11 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg11 : Universal (edge g11) 7 :=
  LeafCertificates.relabel g11 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g5p5 : Rule (edge g5) :=
  labelled_rule g5 g10 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 14 :=
  by_window ([g5p2, g5p5] : List (Rule (edge g5))).get 14 0 7 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg4 : Universal (edge g4) 16 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 6 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g12 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (12,11), (13,12), (14,12)]

def g13 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g14 : Edges 4 := [(1,0), (2,1), (3,1)]

def g15 : Edges 10 := [(1,0), (2,0), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g16 : Edges 8 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,3), (7,3)]

theorem boundg16 : Universal (edge g16) 12 :=
  LeafCertificates.relabel g16 PendantCases.g56 ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  combine_pieces g15 g16 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg16) (by exact @boundg9) (by decide) (by decide)

def g13p3 : Rule (edge g13) :=
  labelled_rule g13 g3 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg15) (by decide) (by decide)

def g17 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g18 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg18 : Universal (edge g18) 5 :=
  PortSmall.certified g18 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g17p4 : Rule (edge g17) :=
  labelled_rule g17 g18 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg18) (by exact @boundg3) (by decide) (by decide)

def g19 : Edges 3 := [(0,1), (0,2)]

def g20 : Edges 2 := [(1,0)]

theorem boundg19 : Universal (edge g19) 4 :=
  LeafCertificates.relabel g19 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg20 : Universal (edge g20) 2 :=
  LeafCertificates.relabel g20 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g19 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg19) (by exact @boundg20) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 8 :=
  by_window ([g17p4, g17p2] : List (Rule (edge g17))).get 8 4 0 (by decide) (by decide)

def g13p6 : Rule (edge g13) :=
  labelled_rule g13 g10 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg10) (by exact @boundg17) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 16 :=
  by_window ([g13p3, g13p6] : List (Rule (edge g13))).get 16 0 8 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 5 :=
  LeafCertificates.relabel g14 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg12 : Universal (edge g12) 16 :=
  combine_pieces g12 g13 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 5 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g12 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg12) (by exact @boundg3) (by decide) (by decide)

theorem targetg0at28 : Universal (edge g0) 28 :=
  ScoreSeed.by_scores ([g0p1, g0p2] : List (Rule (edge g0))).get 28 12 15 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) targetg0at28mid (by decide))

theorem fixed40s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g35) 2 0 false) 28 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg0at28) (by decide)

def cell40s0 : ShortWindow.Cell := ⟨40,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g34) 3 true (edge ForkSavingsGroup2.g35) 2
    ForkSavingsGroup2.site040Labels ForkSavingsGroup2.site040Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed40s0)⟩

def g21 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (13,14), (13,15)]

def g22 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,13), (14,13), (15,13)]

def targetg21at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg21at28mid : PortOrder.Middle (edge g22) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g22) targetg21at28grade 28 11 16 {7}
    [(0,7,false,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (13,12,true,0), (14,13,false,0), (15,13,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g22) (edge g2) targetg21at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g23 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

def g24 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g25 : Edges 10 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,6), (7,8), (7,9)]

theorem boundg24 : Universal (edge g24) 8 :=
  LeafCertificates.relabel g24 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g26 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

def g27 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 g17 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg27 : Universal (edge g27) 6 :=
  LeafCertificates.relabel g27 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg25 : Universal (edge g25) 12 :=
  combine_pieces g25 g26 g27 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 17 :=
  combine_pieces g23 g24 g25 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g21p0 : Rule (edge g21) :=
  labelled_rule g21 g23 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg23) (by exact @boundg3) (by decide) (by decide)

def g28 : Edges 15 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

theorem boundg28 : Universal (edge g28) 17 :=
  combine_pieces g28 g5 g11 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 7 (by exact @boundg5) (by exact @boundg11) (by decide) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g3 g28 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg3) (by exact @boundg28) (by decide) (by decide)

theorem targetg21at28 : Universal (edge g21) 28 :=
  ScoreSeed.by_scores ([g21p0, g21p1] : List (Rule (edge g21))).get 28 11 16 (by decide) (PortOrder.turn_middle (D:=edge g21) (E:=edge g22) (by decide) targetg21at28mid (by decide))

theorem fixed40s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g35) 2 0 true) 28 :=
  SingleCatalog.placed _ g21 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg21at28) (by decide)

def cell40s1 : ShortWindow.Cell := ⟨40,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g34) 3 true (edge ForkSavingsGroup2.g35) 2
    ForkSavingsGroup2.site040Labels ForkSavingsGroup2.site040Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed40s1)⟩

def g29 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (13,12), (14,13), (15,13)]

def g30 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (4,5), (4,6), (8,7), (9,7), (10,7), (11,7), (12,13), (13,14), (13,15)]

def targetg29at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg29at28mid : PortOrder.Middle (edge g30) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g30) targetg29at28grade 28 12 15 {4}
    [(3,4,false,0), (0,3,false,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (12,2,true,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (5,4,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g30) (edge g2) targetg29at28grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g31 : Edges 15 := [(0,1), (3,2), (4,3), (5,3), (6,7), (6,8), (6,9), (6,10), (11,1), (12,11), (13,12), (14,12)]

def g32 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g33 : Edges 10 := [(0,1), (3,2), (4,3), (5,3), (6,1), (7,6), (8,7), (9,7)]

theorem boundg32 : Universal (edge g32) 8 :=
  LeafCertificates.relabel g32 g24 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

def g34 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g35 : Edges 5 := [(0,1), (2,1), (3,2), (4,3)]

theorem boundg35 : Universal (edge g35) 5 :=
  PortSmall.certified g35 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 3, 2]).get, ([0, 4, 3, 2, 1]).get, ([1, 2, 0, 4, 3]).get, ([3, 4, 1, 0, 2]).get] (by decide) (by decide) (by decide)

def g34p4 : Rule (edge g34) :=
  labelled_rule g34 g3 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg35) (by decide) (by decide)

def g36 : Edges 3 := [(0,1), (2,1)]

theorem boundg36 : Universal (edge g36) 4 :=
  LeafCertificates.relabel g36 g19 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

def g34p3 : Rule (edge g34) :=
  labelled_rule g34 g9 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg36) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 8 :=
  by_window ([g34p4, g34p3] : List (Rule (edge g34))).get 8 0 4 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 11 :=
  combine_pieces g33 g34 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg34) (by exact @boundg14) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 16 :=
  combine_pieces g31 g32 g33 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg32) (by exact @boundg33) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g31 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg31) (by exact @boundg3) (by decide) (by decide)

def g37 : Edges 15 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (11,2), (12,11), (13,12), (14,12)]

def g38 : Edges 11 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,2), (8,7), (9,8), (10,8)]

def g39 : Edges 10 := [(2,0), (3,2), (4,3), (5,3), (6,1), (7,6), (8,7), (9,7)]

theorem boundg39 : Universal (edge g39) 11 :=
  combine_pieces g39 g6 g6 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg6) (by exact @boundg6) (by decide) (by decide)

def g38p1 : Rule (edge g38) :=
  labelled_rule g38 g3 g39 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 3 := [(1,0), (2,0)]

def g41 : Edges 7 := [(1,0), (1,2), (3,2), (4,3), (5,4), (6,4)]

theorem boundg40 : Universal (edge g40) 4 :=
  LeafCertificates.relabel g40 g36 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg36) (by decide)

def g42 : Edges 6 := [(2,1), (3,2), (4,3), (5,3)]

theorem boundg42 : Universal (edge g42) 6 :=
  LeafCertificates.relabel g42 PortBatch.g306 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g41p1 : Rule (edge g41) :=
  labelled_rule g41 g3 g42 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg42) (by decide) (by decide)

def g43 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg43 : Universal (edge g43) 4 :=
  LeafCertificates.relabel g43 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g41p4 : Rule (edge g41) :=
  labelled_rule g41 g9 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg43) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 8 :=
  by_window ([g41p1, g41p4] : List (Rule (edge g41))).get 8 0 4 (by decide) (by decide)

def g38p3 : Rule (edge g38) :=
  labelled_rule g38 g40 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg40) (by exact @boundg41) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 16 :=
  by_window ([g38p1, g38p3] : List (Rule (edge g38))).get 16 0 8 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 16 :=
  combine_pieces g37 g38 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg38) (by exact @boundg10) (by decide) (by decide)

def g29p7 : Rule (edge g29) :=
  labelled_rule g29 g3 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg3) (by exact @boundg37) (by decide) (by decide)

theorem targetg29at28 : Universal (edge g29) 28 :=
  ScoreSeed.by_scores ([g29p0, g29p7] : List (Rule (edge g29))).get 28 12 15 (by decide) (PortOrder.turn_middle (D:=edge g29) (E:=edge g30) (by decide) targetg29at28mid (by decide))

theorem fixed41s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g42) 2 0 false) 28 :=
  SingleCatalog.placed _ g29 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg29at28) (by decide)

def cell41s0 : ShortWindow.Cell := ⟨41,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g41) 3 true (edge ForkSavingsGroup2.g42) 2
    ForkSavingsGroup2.site041Labels ForkSavingsGroup2.site041Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed41s0)⟩

def g44 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (13,12), (14,13), (15,13)]

def g45 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (3,2), (3,4), (3,5), (6,7), (7,8), (8,9), (8,10), (11,12), (12,13), (13,14), (13,15)]

def targetg44at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg44at28mid : PortOrder.Middle (edge g45) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g45) targetg44at28grade 28 12 15 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,true,0), (3,2,false,0), (13,12,true,0), (4,3,true,0), (5,3,true,0), (14,13,true,0), (15,13,true,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g45) (edge g2) targetg44at28grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g46 : Edges 15 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7), (11,10), (12,11), (13,12), (14,12)]

def g47 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

def g48 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg47 : Universal (edge g47) 7 :=
  LeafCertificates.relabel g47 g11 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

theorem boundg48 : Universal (edge g48) 11 :=
  LeafCertificates.relabel g48 g39 ([0, 2, 3, 4, 5, 1, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg39) (by decide)

theorem boundg46 : Universal (edge g46) 16 :=
  combine_pieces g46 g47 g48 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    7 11 (by exact @boundg47) (by exact @boundg48) (by decide) (by decide)

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g46 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg46) (by exact @boundg3) (by decide) (by decide)

def g49 : Edges 15 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (12,11), (13,12), (14,12)]

def g50 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g51 : Edges 4 := [(0,1), (2,1), (3,1)]

def g52 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5), (7,5)]

def g53 : Edges 5 := [(1,0), (2,1), (3,0), (4,3)]

theorem boundg53 : Universal (edge g53) 5 :=
  LeafCertificates.relabel g53 PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

def g52p5 : Rule (edge g52) :=
  labelled_rule g52 g9 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg53) (by decide) (by decide)

def g54 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5)]

def g55 : Edges 5 := [(1,0), (2,1), (3,2), (4,3)]

theorem boundg55 : Universal (edge g55) 5 :=
  LeafCertificates.relabel g55 PortBatch.g585 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g2 g55 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 3 := [(1,0), (2,1)]

theorem boundg56 : Universal (edge g56) 3 :=
  LeafCertificates.relabel g56 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g56 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg56) (by exact @boundg56) (by decide) (by decide)

def g57 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg57 : Universal (edge g57) 4 :=
  LeafCertificates.relabel g57 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g54p4 : Rule (edge g54) :=
  labelled_rule g54 g20 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg20) (by exact @boundg57) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 7 :=
  by_window ([g54p1, g54p3, g54p4] : List (Rule (edge g54))).get 7 1 3 (by decide) (by decide)

def g52p6 : Rule (edge g52) :=
  labelled_rule g52 g3 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg54) (by decide) (by decide)

def g52p4 : Rule (edge g52) :=
  labelled_rule g52 g40 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg40) (by exact @boundg57) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 9 :=
  by_window ([g52p5, g52p6, g52p4] : List (Rule (edge g52))).get 9 0 4 (by decide) (by decide)

def g50p3 : Rule (edge g50) :=
  labelled_rule g50 g9 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @boundg9) (by exact @boundg52) (by decide) (by decide)

def g58 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg58 : Universal (edge g58) 7 :=
  LeafCertificates.relabel g58 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g14 g58 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg14) (by exact @boundg58) (by decide) (by decide)

def g59 : Edges 10 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5), (7,6), (8,7), (9,7)]

def g60 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5)]

theorem boundg60 : Universal (edge g60) 7 :=
  LeafCertificates.relabel g60 g54 ([0, 3, 4, 5, 6, 1, 2]).get false (by decide) (by decide) (by exact @boundg54) (by decide)

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g9 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg60) (by decide) (by decide)

def g61 : Edges 9 := [(1,0), (2,1), (3,2), (4,0), (5,4), (6,5), (7,6), (8,6)]

def g62 : Edges 6 := [(1,0), (2,1), (3,2), (4,0), (5,4)]

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g20 g56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg20) (by exact @boundg56) (by decide) (by decide)

def g63 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg63 : Universal (edge g63) 4 :=
  LeafCertificates.relabel g63 g57 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @boundg57) (by decide)

def g62p2 : Rule (edge g62) :=
  labelled_rule g62 g2 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg63) (by decide) (by decide)

def g62p3 : Rule (edge g62) :=
  labelled_rule g62 g3 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg53) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 6 :=
  by_window ([g62p1, g62p2, g62p3] : List (Rule (edge g62))).get 6 0 3 (by decide) (by decide)

def g61p6 : Rule (edge g61) :=
  labelled_rule g61 g9 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg62) (by decide) (by decide)

def g64 : Edges 8 := [(1,0), (2,1), (3,2), (4,0), (5,4), (6,5), (7,6)]

def g64p1 : Rule (edge g64) :=
  labelled_rule g64 g20 g55 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg20) (by exact @boundg55) (by decide) (by decide)

def g64p3 : Rule (edge g64) :=
  labelled_rule g64 g3 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg54) (by decide) (by decide)

def g65 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg65 : Universal (edge g65) 4 :=
  LeafCertificates.relabel g65 PortPilot.g12 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g64p4 : Rule (edge g64) :=
  labelled_rule g64 g56 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg56) (by exact @boundg65) (by decide) (by decide)

def g64p6 : Rule (edge g64) :=
  labelled_rule g64 g2 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 6 (by exact @boundg2) (by exact @boundg62) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 8 :=
  by_window ([g64p1, g64p3, g64p4, g64p6] : List (Rule (edge g64))).get 8 0 4 (by decide) (by decide)

def g61p7 : Rule (edge g61) :=
  labelled_rule g61 g3 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg64) (by decide) (by decide)

def g66 : Edges 5 := [(1,0), (2,1), (3,2), (4,0)]

theorem boundg66 : Universal (edge g66) 5 :=
  LeafCertificates.relabel g66 g35 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @boundg35) (by decide)

def g61p5 : Rule (edge g61) :=
  labelled_rule g61 g40 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg40) (by exact @boundg66) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 10 :=
  by_window ([g61p6, g61p7, g61p5] : List (Rule (edge g61))).get 10 0 5 (by decide) (by decide)

def g59p4 : Rule (edge g59) :=
  labelled_rule g59 g3 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg61) (by decide) (by decide)

def g59p5 : Rule (edge g59) :=
  labelled_rule g59 g14 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 5 (by exact @boundg14) (by exact @boundg55) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 12 :=
  by_window ([g59p7, g59p4, g59p5] : List (Rule (edge g59))).get 12 0 5 (by decide) (by decide)

def g50p4 : Rule (edge g50) :=
  labelled_rule g50 g3 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg59) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 14 :=
  by_window ([g50p3, g50p1, g50p4] : List (Rule (edge g50))).get 14 0 7 (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 6 :=
  LeafCertificates.relabel g51 g27 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg49 : Universal (edge g49) 17 :=
  combine_pieces g49 g50 g51 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @boundg50) (by exact @boundg51) (by decide) (by decide)

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g3 g49 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg3) (by exact @boundg49) (by decide) (by decide)

def g67 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g68 : Edges 10 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7)]

theorem boundg68 : Universal (edge g68) 11 :=
  combine_pieces g68 g51 g58 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 7 (by exact @boundg51) (by exact @boundg58) (by decide) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g3 g68 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg68) (by decide) (by decide)

def g69 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,3)]

theorem boundg69 : Universal (edge g69) 8 :=
  LeafCertificates.relabel g69 g26 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg26) (by decide)

def g67p6 : Rule (edge g67) :=
  labelled_rule g67 g14 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg14) (by exact @boundg69) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 16 :=
  by_window ([g67p1, g67p6] : List (Rule (edge g67))).get 16 0 8 (by decide) (by decide)

def g44p6 : Rule (edge g44) :=
  labelled_rule g44 g14 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 16 (by exact @boundg14) (by exact @boundg67) (by decide) (by decide)

theorem targetg44at28 : Universal (edge g44) 28 :=
  ScoreSeed.by_scores ([g44p0, g44p1, g44p6] : List (Rule (edge g44))).get 28 12 15 (by decide) (PortOrder.turn_middle (D:=edge g44) (E:=edge g45) (by decide) targetg44at28mid (by decide))

theorem fixed42s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g50) 11 0 false) 28 :=
  SingleCatalog.placed _ g44 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg44at28) (by decide)

def cell42s0 : ShortWindow.Cell := ⟨42,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g49) 12 true (edge ForkSavingsGroup2.g50) 11
    ForkSavingsGroup2.site042Labels ForkSavingsGroup2.site042Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed42s0)⟩

def g70 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (13,12), (14,13), (15,13)]

def g71 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (3,2), (3,4), (3,5), (7,6), (7,8), (7,10), (8,9), (11,12), (12,13), (13,14), (13,15)]

def targetg70at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0]).get

theorem targetg70at28mid : PortOrder.Middle (edge g71) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g71) targetg70at28grade 28 12 15 {13}
    [(12,13,false,0), (11,12,false,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (14,13,true,0), (15,13,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g71) (edge g2) targetg70at28grade {13} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g72 : Edges 15 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (11,10), (12,11), (13,12), (14,12)]

theorem boundg72 : Universal (edge g72) 16 :=
  LeafCertificates.relabel g72 PortBatch.g589 ([8, 7, 6, 5, 9, 10, 11, 12, 13, 14, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg589) (by decide)

def g70p0 : Rule (edge g70) :=
  labelled_rule g70 g72 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg72) (by exact @boundg3) (by decide) (by decide)

def g73 : Edges 15 := [(1,0), (1,2), (2,3), (4,3), (5,3), (7,6), (8,7), (9,6), (10,0), (11,10), (12,11), (13,12), (14,12)]

theorem boundg73 : Universal (edge g73) 16 :=
  combine_pieces g73 g67 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg67) (by exact @boundg57) (by decide) (by decide)

def g70p6 : Rule (edge g70) :=
  labelled_rule g70 g3 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg3) (by exact @boundg73) (by decide) (by decide)

theorem targetg70at28 : Universal (edge g70) 28 :=
  ScoreSeed.by_scores ([g70p0, g70p6] : List (Rule (edge g70))).get 28 12 15 (by decide) (PortOrder.turn_middle (D:=edge g70) (E:=edge g71) (by decide) targetg70at28mid (by decide))

theorem fixed45s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g75) 11 0 false) 28 :=
  SingleCatalog.placed _ g70 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg70at28) (by decide)

def cell45s0 : ShortWindow.Cell := ⟨45,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g74) 12 true (edge ForkSavingsGroup2.g75) 11
    ForkSavingsGroup2.site045Labels ForkSavingsGroup2.site045Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed45s0)⟩

def g74 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (13,12), (14,13), (15,13)]

def g75 : Edges 5 := []

def g76 : Edges 10 := [(0,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,7), (9,7)]

theorem boundg75 : Universal (edge g75) 5 :=
  LeafCertificates.relabel g75 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g77 : Edges 9 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5), (7,6), (8,6)]

def g78 : Edges 4 := [(0,1)]

theorem boundg78 : Universal (edge g78) 4 :=
  LeafCertificates.relabel g78 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g77p2 : Rule (edge g77) :=
  labelled_rule g77 g14 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg14) (by exact @boundg78) (by decide) (by decide)

def g79 : Edges 6 := [(0,1), (2,0), (2,3), (2,4), (5,2)]

theorem boundg79 : Universal (edge g79) 8 :=
  LeafCertificates.relabel g79 PortPilot.g62 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

def g77p6 : Rule (edge g77) :=
  labelled_rule g77 g9 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg79) (by decide) (by decide)

def g80 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg80 : Universal (edge g80) 7 :=
  LeafCertificates.relabel g80 g47 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg47) (by decide)

def g77p5 : Rule (edge g77) :=
  labelled_rule g77 g40 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg40) (by exact @boundg80) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 12 :=
  by_window ([g77p2, g77p6, g77p5] : List (Rule (edge g77))).get 12 2 4 (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 12 :=
  combine_pieces g76 g77 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg77) (by exact @boundg2) (by decide) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g75 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 12 (by exact @boundg75) (by exact @boundg76) (by decide) (by decide)

def g81 : Edges 13 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9)]

def g82 : Edges 7 := [(0,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg82 : Universal (edge g82) 8 :=
  LeafCertificates.relabel g82 PendantCorners61.g24 ([0, 6, 1, 2, 4, 5, 3]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg24) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g75 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @boundg75) (by exact @boundg82) (by decide) (by decide)

def g83 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

theorem boundg83 : Universal (edge g83) 14 :=
  LeafCertificates.relabel g83 PendantCases.g772 ([10, 0, 1, 7, 2, 3, 4, 5, 6, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg772) (by decide)

def g81p9 : Rule (edge g81) :=
  labelled_rule g81 g2 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 14 (by exact @boundg2) (by exact @boundg83) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 19 :=
  by_window ([g81p2, g81p9] : List (Rule (edge g81))).get 19 1 8 (by decide) (by decide)

def g74p13 : Rule (edge g74) :=
  labelled_rule g74 g9 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inl 1]).get
    2 19 (by exact @boundg9) (by exact @boundg81) (by decide) (by decide)

theorem targetg74at28 : Universal (edge g74) 28 :=
  by_window ([g74p2, g74p13] : List (Rule (edge g74))).get 28 2 12 (by decide) (by decide)

theorem fixed50s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g101) 9 0 false) 28 :=
  SingleCatalog.placed _ g74 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg74at28) (by decide)

def cell50s0 : ShortWindow.Cell := ⟨50,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g100) 10 true (edge ForkSavingsGroup2.g101) 9
    ForkSavingsGroup2.site050Labels ForkSavingsGroup2.site050Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed50s0)⟩

def g84 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (13,12), (13,14), (13,15)]

def g85 : Edges 10 := [(0,1), (3,0), (3,4), (3,5), (6,3), (7,6), (7,8), (7,9)]

def g86 : Edges 9 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5), (6,7), (6,8)]

def g87 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2)]

theorem boundg87 : Universal (edge g87) 8 :=
  LeafCertificates.relabel g87 PortBatch.g496 ([1, 2, 0, 3, 7, 6, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg496) (by decide)

def g86p6 : Rule (edge g86) :=
  labelled_rule g86 g3 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg87) (by decide) (by decide)

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g27 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg27) (by exact @boundg78) (by decide) (by decide)

def g86p5 : Rule (edge g86) :=
  labelled_rule g86 g19 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg19) (by exact @boundg80) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 13 :=
  by_window ([g86p6, g86p2, g86p5] : List (Rule (edge g86))).get 13 0 4 (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 13 :=
  combine_pieces g85 g86 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg86) (by exact @boundg2) (by decide) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g75 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 13 (by exact @boundg75) (by exact @boundg85) (by decide) (by decide)

def g88 : Edges 15 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9)]

theorem boundg88 : Universal (edge g88) 19 :=
  combine_pieces g88 g81 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg81) (by exact @boundg9) (by decide) (by decide)

def g84p13 : Rule (edge g84) :=
  labelled_rule g84 g3 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg3) (by exact @boundg88) (by decide) (by decide)

theorem targetg84at28 : Universal (edge g84) 28 :=
  by_window ([g84p2, g84p13] : List (Rule (edge g84))).get 28 0 13 (by decide) (by decide)

theorem fixed50s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g101) 9 0 true) 28 :=
  SingleCatalog.placed _ g84 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg84at28) (by decide)

def cell50s1 : ShortWindow.Cell := ⟨50,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g100) 10 true (edge ForkSavingsGroup2.g101) 9
    ForkSavingsGroup2.site050Labels ForkSavingsGroup2.site050Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed50s1)⟩

def g89 : Edges 16 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (13,12), (14,13), (15,13)]

def g90 : Edges 10 := [(0,1), (0,4), (0,5), (3,0), (6,3), (7,6), (8,7), (9,7)]

def g91 : Edges 9 := [(0,1), (0,3), (0,4), (2,0), (5,2), (6,5), (7,6), (8,6)]

def g92 : Edges 6 := [(0,1), (0,3), (0,4), (2,0), (5,2)]

theorem boundg92 : Universal (edge g92) 8 :=
  LeafCertificates.relabel g92 PortBatch.g119 ([1, 2, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g91p6 : Rule (edge g91) :=
  labelled_rule g91 g9 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg92) (by decide) (by decide)

def g93 : Edges 8 := [(0,1), (0,3), (0,4), (2,0), (5,2), (6,5), (7,6)]

def g94 : Edges 3 := []

theorem boundg94 : Universal (edge g94) 3 :=
  LeafCertificates.relabel g94 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g65 g94 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg65) (by exact @boundg94) (by decide) (by decide)

def g95 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg95 : Universal (edge g95) 6 :=
  LeafCertificates.relabel g95 g51 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg51) (by decide)

def g93p2 : Rule (edge g93) :=
  labelled_rule g93 g56 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg56) (by exact @boundg95) (by decide) (by decide)

def g96 : Edges 5 := [(0,1), (0,3), (0,4), (2,0)]

theorem boundg96 : Universal (edge g96) 7 :=
  LeafCertificates.relabel g96 PortPilot.g3 ([0, 1, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g93p5 : Rule (edge g93) :=
  labelled_rule g93 g20 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg20) (by exact @boundg96) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 10 :=
  by_window ([g93p0, g93p2, g93p5] : List (Rule (edge g93))).get 10 2 3 (by decide) (by decide)

def g91p7 : Rule (edge g91) :=
  labelled_rule g91 g3 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg93) (by decide) (by decide)

def g91p2 : Rule (edge g91) :=
  labelled_rule g91 g14 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg14) (by exact @boundg95) (by decide) (by decide)

def g91p5 : Rule (edge g91) :=
  labelled_rule g91 g40 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg40) (by exact @boundg96) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 12 :=
  by_window ([g91p6, g91p7, g91p2, g91p5] : List (Rule (edge g91))).get 12 0 6 (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 12 :=
  combine_pieces g90 g91 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg91) (by exact @boundg2) (by decide) (by decide)

def g89p2 : Rule (edge g89) :=
  labelled_rule g89 g75 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 12 (by exact @boundg75) (by exact @boundg90) (by decide) (by decide)

def g97 : Edges 13 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9)]

def g98 : Edges 7 := [(0,1), (0,4), (0,5), (3,0), (6,3)]

theorem boundg98 : Universal (edge g98) 8 :=
  LeafCertificates.relabel g98 PortBatch.g304 ([1, 2, 6, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g97p2 : Rule (edge g97) :=
  labelled_rule g97 g75 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @boundg75) (by exact @boundg98) (by decide) (by decide)

def g99 : Edges 10 := [(1,0), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg99 : Universal (edge g99) 13 :=
  LeafCertificates.relabel g99 PendantCases.g760 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg760) (by decide)

def g97p0 : Rule (edge g97) :=
  labelled_rule g97 g20 g99 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inl 1]).get
    2 13 (by exact @boundg20) (by exact @boundg99) (by decide) (by decide)

def g100 : Edges 11 := [(0,1), (0,9), (0,10), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2)]

def g101 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (9,0), (10,0)]

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g101) 16 3 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g101) middle0grade 16 3 10 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (9,0,false,0), (10,0,false,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (7,2,true,0), (8,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g101) (edge g2) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g102 : Edges 10 := [(0,8), (0,9), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1)]

def g103 : Edges 7 := [(0,6), (1,0), (2,0), (3,0), (4,0), (5,0)]

theorem boundg103 : Universal (edge g103) 11 :=
  LeafCertificates.relabel g103 PendantCases.g669 ([1, 2, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PendantCases.boundg669) (by decide)

theorem boundg102 : Universal (edge g102) 11 :=
  combine_pieces g102 g103 g19 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2]).get
    11 4 (by exact @boundg103) (by exact @boundg19) (by decide) (by decide)

def g100p1 : Rule (edge g100) :=
  labelled_rule g100 g102 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg102) (by exact @boundg3) (by decide) (by decide)

def g100p0 : Rule (edge g100) :=
  labelled_rule g100 g3 g99 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg3) (by exact @boundg99) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 16 :=
  ScoreSeed.by_scores ([g100p1, g100p0] : List (Rule (edge g100))).get 16 5 12 (by decide) (PortOrder.turn_middle (D:=edge g100) (E:=edge g101) (by decide) middle0 (by decide))

def g97p9 : Rule (edge g97) :=
  labelled_rule g97 g2 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 16 (by exact @boundg2) (by exact @boundg100) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 18 :=
  by_window ([g97p2, g97p0, g97p9] : List (Rule (edge g97))).get 18 1 8 (by decide) (by decide)

def g89p13 : Rule (edge g89) :=
  labelled_rule g89 g9 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @boundg9) (by exact @boundg97) (by decide) (by decide)

theorem targetg89at28 : Universal (edge g89) 28 :=
  by_window ([g89p2, g89p13] : List (Rule (edge g89))).get 28 2 12 (by decide) (by decide)

theorem fixed51s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g114) 9 0 false) 28 :=
  SingleCatalog.placed _ g89 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg89at28) (by decide)

def cell51s1 : ShortWindow.Cell := ⟨51,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g113) 10 false (edge ForkSavingsGroup2.g114) 9
    ForkSavingsGroup2.site051Labels ForkSavingsGroup2.site051Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed51s0)⟩

def g104 : Edges 16 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (13,12), (13,14), (13,15)]

def g105 : Edges 10 := [(0,1), (0,4), (0,5), (3,0), (6,3), (7,6), (7,8), (7,9)]

def g106 : Edges 9 := [(0,1), (0,3), (0,4), (2,0), (5,2), (6,5), (6,7), (6,8)]

def g107 : Edges 8 := [(0,1), (0,3), (0,4), (2,0), (5,2)]

theorem boundg107 : Universal (edge g107) 8 :=
  LeafCertificates.relabel g107 PendantCorners06.g118 ([0, 5, 1, 6, 7, 4, 2, 3]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg118) (by decide)

def g106p6 : Rule (edge g106) :=
  labelled_rule g106 g3 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg107) (by decide) (by decide)

def g106p2 : Rule (edge g106) :=
  labelled_rule g106 g27 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg27) (by exact @boundg95) (by decide) (by decide)

def g106p5 : Rule (edge g106) :=
  labelled_rule g106 g19 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg19) (by exact @boundg96) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 13 :=
  by_window ([g106p6, g106p2, g106p5] : List (Rule (edge g106))).get 13 0 6 (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 13 :=
  combine_pieces g105 g106 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg106) (by exact @boundg2) (by decide) (by decide)

def g104p2 : Rule (edge g104) :=
  labelled_rule g104 g75 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 13 (by exact @boundg75) (by exact @boundg105) (by decide) (by decide)

def g108 : Edges 15 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9)]

theorem boundg108 : Universal (edge g108) 18 :=
  combine_pieces g108 g97 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg97) (by exact @boundg9) (by decide) (by decide)

def g104p13 : Rule (edge g104) :=
  labelled_rule g104 g3 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg108) (by decide) (by decide)

theorem targetg104at28 : Universal (edge g104) 28 :=
  by_window ([g104p2, g104p13] : List (Rule (edge g104))).get 28 0 13 (by decide) (by decide)

theorem fixed51s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g114) 9 0 true) 28 :=
  SingleCatalog.placed _ g104 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg104at28) (by decide)

def cell51s0 : ShortWindow.Cell := ⟨51,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g113) 10 false (edge ForkSavingsGroup2.g114) 9
    ForkSavingsGroup2.site051Labels ForkSavingsGroup2.site051Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed51s1)⟩

def g109 : Edges 16 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (13,12), (14,13), (15,13)]

def g110 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,8), (10,9), (11,9)]

def g111 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (7,6), (8,7), (9,7)]

def g112 : Edges 2 := [(0,1)]

def g111p1 : Rule (edge g111) :=
  labelled_rule g111 g10 g6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 6 (by exact @boundg10) (by exact @boundg6) (by decide) (by decide)

def g113 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

def g113p1 : Rule (edge g113) :=
  labelled_rule g113 g94 g6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @boundg94) (by exact @boundg6) (by decide) (by decide)

def g114 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5), (7,5)]

def g115 : Edges 5 := [(1,0), (2,1), (3,1), (4,0)]

theorem boundg115 : Universal (edge g115) 5 :=
  LeafCertificates.relabel g115 PortBatch.g358 ([1, 0, 3, 4, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g114p5 : Rule (edge g114) :=
  labelled_rule g114 g9 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg115) (by decide) (by decide)

def g116 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,4)]

def g116p4 : Rule (edge g116) :=
  labelled_rule g116 g9 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg57) (by decide) (by decide)

def g117 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (5,4)]

theorem boundg117 : Universal (edge g117) 6 :=
  LeafCertificates.relabel g117 g62 ([0, 4, 5, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg62) (by decide)

def g116p5 : Rule (edge g116) :=
  labelled_rule g116 g3 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg117) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 8 :=
  by_window ([g116p4, g116p5] : List (Rule (edge g116))).get 8 0 4 (by decide) (by decide)

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g3 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg116) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 10 :=
  by_window ([g114p5, g114p2] : List (Rule (edge g114))).get 10 0 5 (by decide) (by decide)

def g113p2 : Rule (edge g113) :=
  labelled_rule g113 g3 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg114) (by decide) (by decide)

def g118 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

def g118p1 : Rule (edge g118) :=
  labelled_rule g118 g94 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg94) (by exact @boundg20) (by decide) (by decide)

def g118p2 : Rule (edge g118) :=
  labelled_rule g118 g3 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg115) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 8 :=
  by_window ([g118p1, g118p2] : List (Rule (edge g118))).get 8 0 2 (by decide) (by decide)

def g113p6 : Rule (edge g113) :=
  labelled_rule g113 g9 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg118) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 12 :=
  by_window ([g113p1, g113p2, g113p6] : List (Rule (edge g113))).get 12 0 6 (by decide) (by decide)

def g111p2 : Rule (edge g111) :=
  labelled_rule g111 g3 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg113) (by decide) (by decide)

def g119 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0)]

theorem boundg119 : Universal (edge g119) 10 :=
  LeafCertificates.relabel g119 g8 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

def g111p7 : Rule (edge g111) :=
  labelled_rule g111 g9 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg119) (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 14 :=
  by_window ([g111p1, g111p2, g111p7] : List (Rule (edge g111))).get 14 0 6 (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 2 :=
  LeafCertificates.relabel g112 g20 ([1, 0]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg110 : Universal (edge g110) 14 :=
  combine_pieces g110 g111 g112 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg111) (by exact @boundg112) (by decide) (by decide)

def g109p0 : Rule (edge g109) :=
  labelled_rule g109 g94 g110 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 14 (by exact @boundg94) (by exact @boundg110) (by decide) (by decide)

def g120 : Edges 15 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0), (11,1), (12,11), (13,12), (14,12)]

def g121 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,6), (7,0), (8,7), (9,8), (10,8)]

theorem boundg121 : Universal (edge g121) 12 :=
  combine_pieces g121 g113 g112 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg113) (by exact @boundg112) (by decide) (by decide)

def g120p0 : Rule (edge g120) :=
  labelled_rule g120 g94 g121 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 12 (by exact @boundg94) (by exact @boundg121) (by decide) (by decide)

def g122 : Edges 14 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,0), (10,1), (11,10), (12,11), (13,11)]

def g123 : Edges 10 := [(1,0), (2,1), (3,1), (4,5), (6,0), (7,6), (8,7), (9,7)]

theorem boundg123 : Universal (edge g123) 10 :=
  combine_pieces g123 g114 g112 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg114) (by exact @boundg112) (by decide) (by decide)

def g122p0 : Rule (edge g122) :=
  labelled_rule g122 g94 g123 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @boundg94) (by exact @boundg123) (by decide) (by decide)

def g124 : Edges 13 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,0), (9,1), (10,9), (11,10), (12,10)]

def g125 : Edges 9 := [(1,0), (2,1), (3,4), (5,0), (6,5), (7,6), (8,6)]

theorem boundg125 : Universal (edge g125) 9 :=
  combine_pieces g125 g116 g112 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg116) (by exact @boundg112) (by decide) (by decide)

def g124p0 : Rule (edge g124) :=
  labelled_rule g124 g94 g125 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @boundg94) (by exact @boundg125) (by decide) (by decide)

def g126 : Edges 11 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (8,7), (9,8), (10,8)]

def g127 : Edges 7 := [(1,2), (3,0), (4,3), (5,4), (6,4)]

theorem boundg127 : Universal (edge g127) 7 :=
  LeafCertificates.relabel g127 PortBatch.g257 ([4, 5, 6, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

def g126p0 : Rule (edge g126) :=
  labelled_rule g126 g94 g127 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @boundg94) (by exact @boundg127) (by decide) (by decide)

def g128 : Edges 10 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (8,7), (9,8)]

def g129 : Edges 6 := [(1,2), (3,0), (4,3), (5,4)]

theorem boundg129 : Universal (edge g129) 6 :=
  LeafCertificates.relabel g129 PortPilot.g70 ([3, 4, 5, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg70) (by decide)

def g128p0 : Rule (edge g128) :=
  labelled_rule g128 g94 g129 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg94) (by exact @boundg129) (by decide) (by decide)

def g130 : Edges 7 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0)]

theorem boundg130 : Universal (edge g130) 9 :=
  LeafCertificates.relabel g130 PortBatch.g114 ([1, 2, 0, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

def g128p7 : Rule (edge g128) :=
  labelled_rule g128 g20 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg20) (by exact @boundg130) (by decide) (by decide)

def g131 : Edges 8 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1)]

def g132 : Edges 8 := [(0,4), (0,5), (0,6), (1,0), (1,7), (2,0), (3,2)]

noncomputable def middle1grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g132) 11 2 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g132) middle1grade 11 2 7 {0}
    [(1,0,false,0), (7,1,true,0), (2,0,false,0), (3,2,false,0), (4,0,true,0), (5,0,true,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g132) (edge g2) middle1grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g133 : Edges 7 := [(0,1), (1,2), (3,0), (4,0), (5,0)]

theorem boundg133 : Universal (edge g133) 8 :=
  LeafCertificates.relabel g133 g98 ([0, 3, 6, 1, 4, 5, 2]).get true (by decide) (by decide) (by exact @boundg98) (by decide)

def g131p1 : Rule (edge g131) :=
  labelled_rule g131 g133 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg133) (by exact @boundg3) (by decide) (by decide)

def g134 : Edges 7 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,1)]

theorem boundg134 : Universal (edge g134) 9 :=
  LeafCertificates.relabel g134 PendantCorners06.g104 ([0, 1, 3, 4, 5, 6, 2]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg104) (by decide)

def g131p4 : Rule (edge g131) :=
  labelled_rule g131 g3 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg134) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 11 :=
  ScoreSeed.by_scores ([g131p1, g131p4] : List (Rule (edge g131))).get 11 3 8 (by decide) (PortOrder.turn_middle (D:=edge g131) (E:=edge g132) (by decide) middle1 (by decide))

def g128p8 : Rule (edge g128) :=
  labelled_rule g128 g2 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0]).get
    1 11 (by exact @boundg2) (by exact @boundg131) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 13 :=
  by_window ([g128p0, g128p7, g128p8] : List (Rule (edge g128))).get 13 1 6 (by decide) (by decide)

def g126p9 : Rule (edge g126) :=
  labelled_rule g126 g3 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg3) (by exact @boundg128) (by decide) (by decide)

def g126p8 : Rule (edge g126) :=
  labelled_rule g126 g9 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 11 (by exact @boundg9) (by exact @boundg131) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 15 :=
  by_window ([g126p0, g126p9, g126p8] : List (Rule (edge g126))).get 15 0 7 (by decide) (by decide)

def g124p2 : Rule (edge g124) :=
  labelled_rule g124 g2 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 15 (by exact @boundg2) (by exact @boundg126) (by decide) (by decide)

def g135 : Edges 12 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0), (7,0), (8,1), (9,8), (10,9), (11,9)]

def g136 : Edges 8 := [(1,0), (2,3), (4,0), (5,4), (6,5), (7,5)]

def g137 : Edges 6 := [(1,0), (2,0), (3,2), (4,3), (5,3)]

theorem boundg137 : Universal (edge g137) 8 :=
  LeafCertificates.relabel g137 g34 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg34) (by decide)

theorem boundg136 : Universal (edge g136) 8 :=
  combine_pieces g136 g137 g112 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg137) (by exact @boundg112) (by decide) (by decide)

def g135p0 : Rule (edge g135) :=
  labelled_rule g135 g94 g136 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg94) (by exact @boundg136) (by decide) (by decide)

def g135p2 : Rule (edge g135) :=
  labelled_rule g135 g3 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg3) (by exact @boundg126) (by decide) (by decide)

def g138 : Edges 9 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0), (7,0), (8,1)]

def g139 : Edges 5 := [(1,0), (2,3), (4,0)]

theorem boundg139 : Universal (edge g139) 5 :=
  LeafCertificates.relabel g139 PortPilot.g35 ([1, 2, 0, 4, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g138p0 : Rule (edge g138) :=
  labelled_rule g138 g94 g139 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @boundg94) (by exact @boundg139) (by decide) (by decide)

def g140 : Edges 8 := [(0,2), (2,3), (4,0), (5,0), (6,0)]

theorem boundg140 : Universal (edge g140) 8 :=
  LeafCertificates.relabel g140 g107 ([0, 6, 2, 5, 1, 3, 4, 7]).get true (by decide) (by decide) (by exact @boundg107) (by decide)

def g138p1 : Rule (edge g138) :=
  labelled_rule g138 g140 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg140) (by exact @boundg3) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 13 :=
  by_window ([g138p0, g138p1] : List (Rule (edge g138))).get 13 3 0 (by decide) (by decide)

def g135p9 : Rule (edge g135) :=
  labelled_rule g135 g9 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 13 (by exact @boundg9) (by exact @boundg138) (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 17 :=
  by_window ([g135p0, g135p2, g135p9] : List (Rule (edge g135))).get 17 0 8 (by decide) (by decide)

def g124p3 : Rule (edge g124) :=
  labelled_rule g124 g3 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg135) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 18 :=
  by_window ([g124p0, g124p2, g124p3] : List (Rule (edge g124))).get 18 0 9 (by decide) (by decide)

def g122p3 : Rule (edge g122) :=
  labelled_rule g122 g3 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg3) (by exact @boundg124) (by decide) (by decide)

def g122p2 : Rule (edge g122) :=
  labelled_rule g122 g9 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 15 (by exact @boundg9) (by exact @boundg126) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 20 :=
  by_window ([g122p0, g122p3, g122p2] : List (Rule (edge g122))).get 20 0 10 (by decide) (by decide)

def g120p3 : Rule (edge g120) :=
  labelled_rule g120 g3 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg3) (by exact @boundg122) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 24 :=
  by_window ([g120p0, g120p3] : List (Rule (edge g120))).get 24 0 12 (by decide) (by decide)

def g109p3 : Rule (edge g109) :=
  labelled_rule g109 g3 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg3) (by exact @boundg120) (by decide) (by decide)

theorem proofr52s0 : Universal (edge g109) 28 :=
  by_window ([g109p0, g109p3] : List (Rule (edge g109))).get 28 0 14 (by decide) (by decide)

theorem fixed52s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g122) 1 0 false) 28 :=
  SingleCatalog.placed _ g109 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr52s0) (by decide)

def cell52s0 : ShortWindow.Cell := ⟨52,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g121) 7 true (edge ForkSavingsGroup2.g122) 1
    ForkSavingsGroup2.site052Labels ForkSavingsGroup2.site052Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed52s0)⟩

def g141 : Edges 16 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (13,12), (13,14), (13,15)]

def g142 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,8), (9,10), (9,11)]

def g143 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (7,6), (7,8), (7,9)]

theorem boundg143 : Universal (edge g143) 14 :=
  LeafCertificates.relabel g143 g5 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg142 : Universal (edge g142) 14 :=
  combine_pieces g142 g143 g112 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg143) (by exact @boundg112) (by decide) (by decide)

def g141p0 : Rule (edge g141) :=
  labelled_rule g141 g94 g142 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 14 (by exact @boundg94) (by exact @boundg142) (by decide) (by decide)

def g144 : Edges 15 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1)]

def g145 : Edges 13 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1)]

def g146 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0)]

theorem boundg146 : Universal (edge g146) 10 :=
  combine_pieces g146 g119 g112 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    10 2 (by exact @boundg119) (by exact @boundg112) (by decide) (by decide)

def g145p0 : Rule (edge g145) :=
  labelled_rule g145 g94 g146 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 10 (by exact @boundg94) (by exact @boundg146) (by decide) (by decide)

def g147 : Edges 12 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,1)]

def g147p0 : Rule (edge g147) :=
  labelled_rule g147 g9 g146 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8)]).get
    2 10 (by exact @boundg9) (by exact @boundg146) (by decide) (by decide)

def g148 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,1)]

def g149 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,6), (7,0)]

theorem boundg149 : Universal (edge g149) 8 :=
  combine_pieces g149 g118 g112 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    8 2 (by exact @boundg118) (by exact @boundg112) (by decide) (by decide)

def g148p0 : Rule (edge g148) :=
  labelled_rule g148 g9 g149 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 8 (by exact @boundg9) (by exact @boundg149) (by decide) (by decide)

def g150 : Edges 10 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,1)]

def g151 : Edges 7 := [(1,0), (2,1), (3,1), (4,5), (6,0)]

theorem boundg151 : Universal (edge g151) 7 :=
  combine_pieces g151 g115 g112 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg115) (by exact @boundg112) (by decide) (by decide)

def g150p0 : Rule (edge g150) :=
  labelled_rule g150 g9 g151 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6)]).get
    2 7 (by exact @boundg9) (by exact @boundg151) (by decide) (by decide)

def g152 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,1)]

def g153 : Edges 6 := [(1,0), (2,1), (3,4), (5,0)]

theorem boundg153 : Universal (edge g153) 6 :=
  LeafCertificates.relabel g153 PortPilot.g82 ([1, 0, 3, 5, 4, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g152p0 : Rule (edge g152) :=
  labelled_rule g152 g9 g153 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5)]).get
    2 6 (by exact @boundg9) (by exact @boundg153) (by decide) (by decide)

def g154 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0)]

def g155 : Edges 5 := [(1,0), (2,1), (3,4)]

theorem boundg155 : Universal (edge g155) 5 :=
  LeafCertificates.relabel g155 PortPilot.g21 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g154p0 : Rule (edge g154) :=
  labelled_rule g154 g9 g155 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg155) (by decide) (by decide)

def g156 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (5,0)]

theorem boundg156 : Universal (edge g156) 7 :=
  LeafCertificates.relabel g156 PortBatch.g116 ([1, 2, 0, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

def g154p2 : Rule (edge g154) :=
  labelled_rule g154 g2 g156 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @boundg2) (by exact @boundg156) (by decide) (by decide)

def g157 : Edges 7 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0)]

theorem boundg157 : Universal (edge g157) 9 :=
  LeafCertificates.relabel g157 g134 ([0, 1, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg134) (by decide)

def g154p3 : Rule (edge g154) :=
  labelled_rule g154 g3 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg157) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 10 :=
  by_window ([g154p0, g154p2, g154p3] : List (Rule (edge g154))).get 10 0 5 (by decide) (by decide)

def g152p8 : Rule (edge g152) :=
  labelled_rule g152 g3 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ())]).get
    0 10 (by exact @boundg3) (by exact @boundg154) (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 12 :=
  by_window ([g152p0, g152p8] : List (Rule (edge g152))).get 12 0 6 (by decide) (by decide)

def g150p3 : Rule (edge g150) :=
  labelled_rule g150 g3 g152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg152) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 14 :=
  by_window ([g150p0, g150p3] : List (Rule (edge g150))).get 14 0 7 (by decide) (by decide)

def g148p3 : Rule (edge g148) :=
  labelled_rule g148 g3 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg150) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 16 :=
  by_window ([g148p0, g148p3] : List (Rule (edge g148))).get 16 0 8 (by decide) (by decide)

def g147p3 : Rule (edge g147) :=
  labelled_rule g147 g3 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg148) (by decide) (by decide)

def g147p2 : Rule (edge g147) :=
  labelled_rule g147 g10 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg10) (by exact @boundg134) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 18 :=
  by_window ([g147p0, g147p3, g147p2] : List (Rule (edge g147))).get 18 0 9 (by decide) (by decide)

def g145p9 : Rule (edge g145) :=
  labelled_rule g145 g3 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg3) (by exact @boundg147) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 21 :=
  by_window ([g145p0, g145p9] : List (Rule (edge g145))).get 21 0 10 (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 21 :=
  combine_pieces g144 g145 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    21 2 (by exact @boundg145) (by exact @boundg9) (by decide) (by decide)

def g141p13 : Rule (edge g141) :=
  labelled_rule g141 g3 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @boundg3) (by exact @boundg144) (by decide) (by decide)

theorem targetg141at28 : Universal (edge g141) 28 :=
  by_window ([g141p0, g141p13] : List (Rule (edge g141))).get 28 0 14 (by decide) (by decide)

theorem fixed52s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g122) 1 0 true) 28 :=
  SingleCatalog.placed _ g141 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg141at28) (by decide)

def cell52s1 : ShortWindow.Cell := ⟨52,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g121) 7 true (edge ForkSavingsGroup2.g122) 1
    ForkSavingsGroup2.site052Labels ForkSavingsGroup2.site052Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed52s1)⟩

def g158 : Edges 16 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (13,12), (14,13), (15,13)]

def g159 : Edges 16 := [(0,1), (0,6), (0,12), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,13), (13,14), (13,15)]

def targetg158at28grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg158at28mid : PortOrder.Middle (edge g159) 28 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g159) targetg158at28grade 28 10 14 {2}
    [(1,2,true,0), (0,1,false,0), (6,0,true,0), (12,0,true,0), (7,6,false,0), (13,12,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,13,true,0), (15,13,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g159) (edge g2) targetg158at28grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g160 : Edges 14 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (11,10), (12,11), (13,11)]

def g161 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g162 : Edges 9 := [(0,1), (2,1), (3,1), (4,1), (6,5), (7,6), (8,6)]

theorem boundg161 : Universal (edge g161) 8 :=
  LeafCertificates.relabel g161 g32 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg32) (by decide)

theorem boundg162 : Universal (edge g162) 10 :=
  LeafCertificates.relabel g162 PendantCases.g575 ([5, 4, 6, 7, 8, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg575) (by decide)

theorem boundg160 : Universal (edge g160) 15 :=
  combine_pieces g160 g161 g162 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 10 (by exact @boundg161) (by exact @boundg162) (by decide) (by decide)

def g158p0 : Rule (edge g158) :=
  labelled_rule g158 g160 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 1 (by exact @boundg160) (by exact @boundg2) (by decide) (by decide)

def g163 : Edges 15 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (12,11), (13,12), (14,12)]

def g164 : Edges 11 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2), (7,0), (8,7), (9,8), (10,8)]

def g165 : Edges 4 := [(1,0), (2,0), (3,0)]

def g166 : Edges 11 := [(0,1), (0,7), (2,1), (2,3), (2,4), (2,5), (6,0), (7,8), (8,9), (8,10)]

noncomputable def middle2grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g166) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g166) middle2grade 18 7 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (9,8,true,0), (10,8,true,0), (5,2,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g166) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g167 : Edges 10 := [(0,5), (1,0), (6,0), (7,6), (8,7), (9,7)]

def g168 : Edges 7 := [(0,2), (1,0), (3,0), (4,3), (5,4), (6,4)]

def g169 : Edges 3 := [(0,2), (1,0)]

theorem boundg169 : Universal (edge g169) 3 :=
  LeafCertificates.relabel g169 g56 ([1, 2, 0]).get false (by decide) (by decide) (by exact @boundg56) (by decide)

def g168p3 : Rule (edge g168) :=
  labelled_rule g168 g40 g169 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg40) (by exact @boundg169) (by decide) (by decide)

def g170 : Edges 4 := [(0,2), (1,0), (3,0)]

theorem boundg170 : Universal (edge g170) 5 :=
  LeafCertificates.relabel g170 g14 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

def g168p4 : Rule (edge g168) :=
  labelled_rule g168 g9 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg170) (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 9 :=
  by_window ([g168p3, g168p4] : List (Rule (edge g168))).get 9 2 3 (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 10 :=
  combine_pieces g167 g168 g94 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg168) (by exact @boundg94) (by decide) (by decide)

def g164p2 : Rule (edge g164) :=
  labelled_rule g164 g167 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg167) (by exact @boundg3) (by decide) (by decide)

def g171 : Edges 10 := [(0,5), (2,1), (3,1), (4,1), (6,0), (7,6), (8,7), (9,7)]

theorem boundg171 : Universal (edge g171) 11 :=
  LeafCertificates.relabel g171 g68 ([5, 2, 1, 3, 4, 0, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg68) (by decide)

def g164p1 : Rule (edge g164) :=
  labelled_rule g164 g3 g171 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg171) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 18 :=
  ScoreSeed.by_scores ([g164p2, g164p1] : List (Rule (edge g164))).get 18 8 10 (by decide) (PortOrder.turn_middle (D:=edge g164) (E:=edge g166) (by decide) middle2 (by decide))

theorem boundg165 : Universal (edge g165) 6 :=
  LeafCertificates.relabel g165 g95 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg95) (by decide)

theorem boundg163 : Universal (edge g163) 18 :=
  combine_pieces g163 g164 g165 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg164) (by exact @boundg165) (by decide) (by decide)

def g158p1 : Rule (edge g158) :=
  labelled_rule g158 g3 g163 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg163) (by decide) (by decide)

def g172 : Edges 15 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (12,11), (13,12), (14,12)]

def g173 : Edges 12 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (9,8), (10,9), (11,9)]

def g174 : Edges 10 := [(1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7)]

def g175 : Edges 5 := [(2,1), (3,2), (4,2)]

theorem boundg175 : Universal (edge g175) 5 :=
  LeafCertificates.relabel g175 PortBatch.g350 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem boundg174 : Universal (edge g174) 10 :=
  combine_pieces g174 g161 g175 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 5 (by exact @boundg161) (by exact @boundg175) (by decide) (by decide)

def g173p0 : Rule (edge g173) :=
  labelled_rule g173 g174 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 1 (by exact @boundg174) (by exact @boundg2) (by decide) (by decide)

def g176 : Edges 11 := [(0,6), (1,0), (2,0), (7,0), (8,7), (9,8), (10,8)]

def g177 : Edges 8 := [(0,3), (1,0), (2,0), (4,0), (5,4), (6,5), (7,5)]

def g178 : Edges 6 := [(3,2), (4,3), (5,3)]

theorem boundg178 : Universal (edge g178) 6 :=
  LeafCertificates.relabel g178 PortBatch.g389 ([2, 3, 1, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g177p0 : Rule (edge g177) :=
  labelled_rule g177 g178 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg178) (by exact @boundg2) (by decide) (by decide)

def g179 : Edges 4 := [(0,3), (1,0), (2,0)]

theorem boundg179 : Universal (edge g179) 5 :=
  LeafCertificates.relabel g179 g170 ([0, 1, 3, 2]).get false (by decide) (by decide) (by exact @boundg170) (by decide)

def g177p4 : Rule (edge g177) :=
  labelled_rule g177 g40 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg40) (by exact @boundg179) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 11 :=
  by_window ([g177p0, g177p4] : List (Rule (edge g177))).get 11 4 1 (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 11 :=
  combine_pieces g176 g177 g94 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg177) (by exact @boundg94) (by decide) (by decide)

def g173p3 : Rule (edge g173) :=
  labelled_rule g173 g176 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg176) (by exact @boundg3) (by decide) (by decide)

theorem boundg173 : Universal (edge g173) 20 :=
  by_window ([g173p0, g173p3] : List (Rule (edge g173))).get 20 10 0 (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 20 :=
  combine_pieces g172 g173 g94 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg173) (by exact @boundg94) (by decide) (by decide)

def g158p2 : Rule (edge g158) :=
  labelled_rule g158 g172 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    20 0 (by exact @boundg172) (by exact @boundg3) (by decide) (by decide)

theorem targetg158at28 : Universal (edge g158) 28 :=
  ScoreSeed.by_scores ([g158p0, g158p1, g158p2] : List (Rule (edge g158))).get 28 13 17 (by decide) (PortOrder.turn_middle (D:=edge g158) (E:=edge g159) (by decide) targetg158at28mid (by decide))

theorem fixed53s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g132) 0 0 false) 28 :=
  SingleCatalog.placed _ g158 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg158at28) (by decide)

def cell53s1 : ShortWindow.Cell := ⟨53,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g131) 11 false (edge ForkSavingsGroup2.g132) 0
    ForkSavingsGroup2.site053Labels ForkSavingsGroup2.site053Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed53s0)⟩

def g180 : Edges 16 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (13,12), (13,14), (13,15)]

def g181 : Edges 16 := [(0,1), (0,6), (0,12), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,13), (14,13), (15,13)]

def targetg180at28grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg180at28mid : PortOrder.Middle (edge g181) 28 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g181) targetg180at28grade 28 10 15 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (12,0,true,0), (7,6,false,0), (13,12,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,13,false,0), (15,13,false,0), (4,2,true,0), (5,2,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g181) (edge g2) targetg180at28grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g182 : Edges 14 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13)]

theorem boundg182 : Universal (edge g182) 16 :=
  LeafCertificates.relabel g182 PendantCorners08.g109 ([4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 1, 0, 2, 13]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg109) (by decide)

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g182 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg182) (by exact @boundg2) (by decide) (by decide)

def g183 : Edges 15 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (12,11), (12,13), (12,14)]

def g184 : Edges 11 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2), (7,0), (8,7), (8,9), (8,10)]

noncomputable def middle3grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g184) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g184) middle3grade 18 8 10 {8}
    [(7,8,true,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,true,0), (10,8,true,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g184) (edge g2) middle3grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g185 : Edges 10 := [(0,5), (1,0), (6,0), (7,6), (7,8), (7,9)]

def g186 : Edges 7 := [(0,2), (1,0), (3,0), (4,3), (4,5), (4,6)]

def g187 : Edges 5 := [(2,1), (2,3), (2,4)]

theorem boundg187 : Universal (edge g187) 6 :=
  LeafCertificates.relabel g187 PortBatch.g446 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g186p0 : Rule (edge g186) :=
  labelled_rule g186 g187 g2 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 1 (by exact @boundg187) (by exact @boundg2) (by decide) (by decide)

def g186p3 : Rule (edge g186) :=
  labelled_rule g186 g19 g169 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg19) (by exact @boundg169) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 9 :=
  by_window ([g186p0, g186p3] : List (Rule (edge g186))).get 9 4 1 (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 10 :=
  combine_pieces g185 g186 g94 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg186) (by exact @boundg94) (by decide) (by decide)

def g184p2 : Rule (edge g184) :=
  labelled_rule g184 g185 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg185) (by exact @boundg3) (by decide) (by decide)

def g188 : Edges 10 := [(0,5), (2,1), (3,1), (4,1), (6,0), (7,6), (7,8), (7,9)]

def g189 : Edges 6 := [(0,1), (2,0), (3,2), (3,4), (3,5)]

def g190 : Edges 5 := [(0,1), (2,0), (3,2), (3,4)]

theorem boundg190 : Universal (edge g190) 5 :=
  LeafCertificates.relabel g190 g66 ([2, 3, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg66) (by decide)

def g189p4 : Rule (edge g189) :=
  labelled_rule g189 g190 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg190) (by exact @boundg3) (by decide) (by decide)

def g189p2 : Rule (edge g189) :=
  labelled_rule g189 g19 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg19) (by exact @boundg112) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 8 :=
  by_window ([g189p4, g189p2] : List (Rule (edge g189))).get 8 4 0 (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 12 :=
  combine_pieces g188 g189 g165 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg189) (by exact @boundg165) (by decide) (by decide)

def g184p1 : Rule (edge g184) :=
  labelled_rule g184 g3 g188 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg188) (by decide) (by decide)

def g191 : Edges 7 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg191 : Universal (edge g191) 11 :=
  LeafCertificates.relabel g191 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

def g184p7 : Rule (edge g184) :=
  labelled_rule g184 g19 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg19) (by exact @boundg191) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 18 :=
  ScoreSeed.by_scores ([g184p2, g184p1, g184p7] : List (Rule (edge g184))).get 18 8 10 (by decide) middle3

theorem boundg183 : Universal (edge g183) 18 :=
  combine_pieces g183 g184 g165 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg184) (by exact @boundg165) (by decide) (by decide)

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g3 g183 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg183) (by decide) (by decide)

def g192 : Edges 15 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (12,11), (12,13), (12,14)]

def g193 : Edges 12 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (9,8), (9,10), (9,11)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g193) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g193) middle4grade 20 9 11 {9}
    [(8,9,true,0), (0,8,true,0), (1,0,false,0), (2,0,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,9,true,0), (11,9,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g193) (edge g2) middle4grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g194 : Edges 11 := [(0,6), (1,0), (2,0), (7,0), (8,7), (8,9), (8,10)]

def g195 : Edges 8 := [(0,3), (1,0), (2,0), (4,0), (5,4), (5,6), (5,7)]

def g196 : Edges 7 := [(0,3), (1,0), (2,0), (4,0)]

theorem boundg196 : Universal (edge g196) 7 :=
  LeafCertificates.relabel g196 PendantCases.g477 ([1, 0, 2, 4, 3, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg477) (by decide)

def g195p5 : Rule (edge g195) :=
  labelled_rule g195 g3 g196 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg196) (by decide) (by decide)

def g195p4 : Rule (edge g195) :=
  labelled_rule g195 g19 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg19) (by exact @boundg179) (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 11 :=
  by_window ([g195p5, g195p4] : List (Rule (edge g195))).get 11 0 5 (by decide) (by decide)

theorem boundg194 : Universal (edge g194) 11 :=
  combine_pieces g194 g195 g94 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg195) (by exact @boundg94) (by decide) (by decide)

def g193p3 : Rule (edge g193) :=
  labelled_rule g193 g194 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg194) (by exact @boundg3) (by decide) (by decide)

def g197 : Edges 11 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (8,7), (8,9), (8,10)]

theorem boundg197 : Universal (edge g197) 13 :=
  combine_pieces g197 g186 g165 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg186) (by exact @boundg165) (by decide) (by decide)

def g193p2 : Rule (edge g193) :=
  labelled_rule g193 g3 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg197) (by decide) (by decide)

def g198 : Edges 8 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg198 : Universal (edge g198) 12 :=
  LeafCertificates.relabel g198 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

def g193p8 : Rule (edge g193) :=
  labelled_rule g193 g19 g198 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg19) (by exact @boundg198) (by decide) (by decide)

theorem boundg193 : Universal (edge g193) 20 :=
  ScoreSeed.by_scores ([g193p3, g193p2, g193p8] : List (Rule (edge g193))).get 20 9 11 (by decide) middle4

theorem boundg192 : Universal (edge g192) 20 :=
  combine_pieces g192 g193 g94 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg193) (by exact @boundg94) (by decide) (by decide)

def g180p2 : Rule (edge g180) :=
  labelled_rule g180 g192 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    20 0 (by exact @boundg192) (by exact @boundg3) (by decide) (by decide)

theorem targetg180at28 : Universal (edge g180) 28 :=
  ScoreSeed.by_scores ([g180p0, g180p1, g180p2] : List (Rule (edge g180))).get 28 12 17 (by decide) (PortOrder.turn_middle (D:=edge g180) (E:=edge g181) (by decide) targetg180at28mid (by decide))

theorem fixed53s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g132) 0 0 true) 28 :=
  SingleCatalog.placed _ g180 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg180at28) (by decide)

def cell53s0 : ShortWindow.Cell := ⟨53,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g131) 11 false (edge ForkSavingsGroup2.g132) 0
    ForkSavingsGroup2.site053Labels ForkSavingsGroup2.site053Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed53s1)⟩

def cells : List ShortWindow.Cell := [cell40s0, cell40s1, cell41s0, cell42s0, cell45s0, cell50s0, cell50s1, cell51s1, cell51s0, cell52s0, cell52s1, cell53s1, cell53s0]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group2
