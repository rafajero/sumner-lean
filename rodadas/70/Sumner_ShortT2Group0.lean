import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group0
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,12), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg0at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg0at32mid : PortOrder.Middle (edge g1) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) targetg0at32grade 32 12 17 {15}
    [(12,15,false,0), (11,12,false,0), (13,12,false,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (8,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (9,8,false,0), (10,8,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) targetg0at32grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 17 := [(1,0), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,0), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g4 : Edges 0 := []

def g5 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g6 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (5,6), (5,7)]

def g7 : Edges 3 := [(1,0), (2,0)]

def g8 : Edges 5 := [(1,0), (2,0)]

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg8 : Universal (edge g8) 5 :=
  LeafCertificates.relabel g8 PendantCases.g701 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PendantCases.boundg701) (by decide)

def g5p3 : Rule (edge g5) :=
  labelled_rule g5 g7 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g9 : Edges 2 := []

def g10 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g11 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg11 : Universal (edge g11) 5 :=
  PortSmall.certified g11 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g10p4 : Rule (edge g10) :=
  labelled_rule g10 g11 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg11) (by exact @boundg4) (by decide) (by decide)

def g12 : Edges 3 := [(0,1), (0,2)]

def g13 : Edges 2 := [(1,0)]

theorem boundg12 : Universal (edge g12) 4 :=
  LeafCertificates.relabel g12 g7 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg13 : Universal (edge g13) 2 :=
  LeafCertificates.relabel g13 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g10p2 : Rule (edge g10) :=
  labelled_rule g10 g12 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 8 :=
  by_window ([g10p4, g10p2] : List (Rule (edge g10))).get 8 4 0 (by decide) (by decide)

def g5p6 : Rule (edge g5) :=
  labelled_rule g5 g9 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g14 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6)]

def g14p3 : Rule (edge g14) :=
  labelled_rule g14 g13 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg8) (by decide) (by decide)

def g15 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5)]

def g16 : Edges 4 := [(1,0)]

theorem boundg16 : Universal (edge g16) 4 :=
  LeafCertificates.relabel g16 PortPilot.g63 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g13 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg13) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg17 : Universal (edge g17) 7 :=
  LeafCertificates.relabel g17 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g15p5 : Rule (edge g15) :=
  labelled_rule g15 g2 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg17) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 9 :=
  by_window ([g15p2, g15p5] : List (Rule (edge g15))).get 9 1 4 (by decide) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g4 g15 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg4) (by exact @boundg15) (by decide) (by decide)

def g14p6 : Rule (edge g14) :=
  labelled_rule g14 g2 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg10) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  by_window ([g14p3, g14p1, g14p6] : List (Rule (edge g14))).get 10 0 5 (by decide) (by decide)

def g5p7 : Rule (edge g5) :=
  labelled_rule g5 g4 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 12 :=
  by_window ([g5p3, g5p6, g5p7] : List (Rule (edge g5))).get 12 0 5 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 9 :=
  LeafCertificates.relabel g6 PortBatch.g704 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg704) (by decide)

theorem boundg3 : Universal (edge g3) 18 :=
  combine_pieces g3 g5 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 9 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g18 : Edges 17 := [(2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (7,9), (10,0), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g19 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (6,8)]

def g20 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g21 : Edges 8 := [(5,0), (5,6), (5,7)]

def g22 : Edges 4 := [(1,0), (1,2), (1,3)]

def g23 : Edges 4 := []

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg23 : Universal (edge g23) 4 :=
  LeafCertificates.relabel g23 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg21 : Universal (edge g21) 8 :=
  combine_pieces g21 g22 g23 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g4 g21 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 16 :=
  by_window ([g19p1] : List (Rule (edge g19))).get 16 0 8 (by decide) (by decide)

def g20p2 : Rule (edge g20) :=
  labelled_rule g20 g7 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg7) (by exact @boundg16) (by decide) (by decide)

def g20p5 : Rule (edge g20) :=
  labelled_rule g20 g9 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg17) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 11 :=
  by_window ([g20p2, g20p5] : List (Rule (edge g20))).get 11 2 4 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 20 :=
  combine_pieces g18 g19 g20 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 11 (by exact @boundg19) (by exact @boundg20) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g4 g18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  ScoreSeed.by_scores ([g0p2, g0p1] : List (Rule (edge g0))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) targetg0at32mid (by decide))

theorem fixed0s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g1) 11 2 false) 32 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def cell0s0 : ShortWindow.Cell := ⟨0,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g0) 12 true (edge ForkSavingsGroup0.g1) 11
    ForkSavingsGroup0.site000Labels ForkSavingsGroup0.site000Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed0s0)⟩

def g24 : Edges 18 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g25 : Edges 14 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g26 : Edges 3 := []

def g27 : Edges 12 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g28 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5)]

theorem boundg28 : Universal (edge g28) 8 :=
  LeafCertificates.relabel g28 PendantCorners06.g118 ([1, 4, 0, 5, 6, 7, 2, 3]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg118) (by decide)

def g27p6 : Rule (edge g27) :=
  labelled_rule g27 g7 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg7) (by exact @boundg28) (by decide) (by decide)

def g29 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8)]

def g29p6 : Rule (edge g29) :=
  labelled_rule g29 g4 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg28) (by decide) (by decide)

def g30 : Edges 4 := [(1,2), (1,3)]

def g31 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg30 : Universal (edge g30) 4 :=
  LeafCertificates.relabel g30 PortBatch.g550 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg31 : Universal (edge g31) 6 :=
  LeafCertificates.relabel g31 g22 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g30 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg30) (by exact @boundg31) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 12 :=
  by_window ([g29p6, g29p0] : List (Rule (edge g29))).get 12 0 6 (by decide) (by decide)

def g27p9 : Rule (edge g27) :=
  labelled_rule g27 g9 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg29) (by decide) (by decide)

def g32 : Edges 11 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (10,9)]

def g32p6 : Rule (edge g32) :=
  labelled_rule g32 g13 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg13) (by exact @boundg28) (by decide) (by decide)

def g33 : Edges 6 := [(1,2), (1,3), (4,1), (5,4)]

theorem boundg33 : Universal (edge g33) 6 :=
  LeafCertificates.relabel g33 PortBatch.g306 ([5, 1, 2, 3, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g33 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 6 (by exact @boundg33) (by exact @boundg31) (by decide) (by decide)

def g32p9 : Rule (edge g32) :=
  labelled_rule g32 g2 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0]).get
    1 12 (by exact @boundg2) (by exact @boundg29) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 14 :=
  by_window ([g32p6, g32p0, g32p9] : List (Rule (edge g32))).get 14 1 6 (by decide) (by decide)

def g27p10 : Rule (edge g27) :=
  labelled_rule g27 g4 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg32) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 16 :=
  by_window ([g27p6, g27p9, g27p10] : List (Rule (edge g27))).get 16 0 8 (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  combine_pieces g25 g27 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg27) (by exact @boundg9) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 3 :=
  LeafCertificates.relabel g26 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g24p2 : Rule (edge g24) :=
  labelled_rule g24 g25 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 3 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

def g34 : Edges 17 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

noncomputable def middle0grade : Fin 17 → ℕ := ([0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g34) 27 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g34) middle0grade 27 13 15 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,11,false,0), (15,14,false,0), (16,14,false,0), (12,11,true,0), (13,11,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g34) (edge g2) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g35 : Edges 16 := [(0,6), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g36 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g37 : Edges 5 := [(0,3), (0,4), (1,0), (2,0)]

def g38 : Edges 7 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg38 : Universal (edge g38) 7 :=
  LeafCertificates.relabel g38 PendantCases.g477 ([4, 1, 0, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg477) (by decide)

def g36p5 : Rule (edge g36) :=
  labelled_rule g36 g7 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7)]

def g39p5 : Rule (edge g39) :=
  labelled_rule g39 g4 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg38) (by decide) (by decide)

def g39p0 : Rule (edge g39) :=
  labelled_rule g39 g12 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg12) (by exact @boundg31) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 12 :=
  by_window ([g39p5, g39p0] : List (Rule (edge g39))).get 12 0 6 (by decide) (by decide)

def g36p8 : Rule (edge g36) :=
  labelled_rule g36 g9 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,5), (9,8)]

def g40p5 : Rule (edge g40) :=
  labelled_rule g40 g13 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg13) (by exact @boundg38) (by decide) (by decide)

def g40p8 : Rule (edge g40) :=
  labelled_rule g40 g2 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0]).get
    1 12 (by exact @boundg2) (by exact @boundg39) (by decide) (by decide)

def g41 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,5)]

def g41p5 : Rule (edge g41) :=
  labelled_rule g41 g2 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg38) (by decide) (by decide)

def g42 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg42 : Universal (edge g42) 5 :=
  LeafCertificates.relabel g42 PortPilot.g16 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g42 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg42) (by exact @boundg31) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 13 :=
  by_window ([g41p5, g41p0] : List (Rule (edge g41))).get 13 1 6 (by decide) (by decide)

def g40p9 : Rule (edge g40) :=
  labelled_rule g40 g4 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ())]).get
    0 13 (by exact @boundg4) (by exact @boundg41) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 14 :=
  by_window ([g40p5, g40p8, g40p9] : List (Rule (edge g40))).get 14 0 7 (by decide) (by decide)

def g36p9 : Rule (edge g36) :=
  labelled_rule g36 g4 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg40) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 16 :=
  by_window ([g36p5, g36p8, g36p9] : List (Rule (edge g36))).get 16 0 7 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 7 :=
  LeafCertificates.relabel g37 PortBatch.g90 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg35 : Universal (edge g35) 18 :=
  combine_pieces g35 g36 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 7 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g4 g35 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg35) (by decide) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g25 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 2 (by exact @boundg25) (by exact @boundg9) (by decide) (by decide)

def g43 : Edges 12 := [(0,1), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g44 : Edges 6 := [(0,1), (1,4), (1,5), (2,1), (3,1)]

def g45 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg44 : Universal (edge g44) 9 :=
  LeafCertificates.relabel g44 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg45 : Universal (edge g45) 8 :=
  LeafCertificates.relabel g45 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg43 : Universal (edge g43) 14 :=
  combine_pieces g43 g44 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 8 (by exact @boundg44) (by exact @boundg45) (by decide) (by decide)

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g43 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 6 (by exact @boundg43) (by exact @boundg31) (by decide) (by decide)

def g46 : Edges 13 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10)]

def g47 : Edges 11 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10)]

def g48 : Edges 8 := [(0,4), (1,0), (4,5), (4,6), (4,7)]

theorem boundg48 : Universal (edge g48) 8 :=
  LeafCertificates.relabel g48 g28 ([0, 1, 6, 7, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg28) (by decide)

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g48 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg48) (by exact @boundg9) (by decide) (by decide)

def g49 : Edges 10 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9)]

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g48 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

def g50 : Edges 5 := [(0,1), (1,4), (2,1), (3,1)]

theorem boundg50 : Universal (edge g50) 7 :=
  LeafCertificates.relabel g50 PortPilot.g3 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g50 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @boundg50) (by exact @boundg31) (by decide) (by decide)

def g51 : Edges 9 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8)]

noncomputable def middle1grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g51) 13 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g51) middle1grade 13 6 8 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (6,0,true,0), (7,6,true,0), (8,6,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g51) (edge g2) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52 : Edges 7 := [(0,4), (1,0), (4,5), (4,6)]

theorem boundg52 : Universal (edge g52) 7 :=
  LeafCertificates.relabel g52 PendantCorners06.g63 ([1, 4, 2, 3, 0, 5, 6]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg63) (by decide)

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g52 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg52) (by exact @boundg2) (by decide) (by decide)

def g53 : Edges 8 := [(0,5), (1,4), (2,1), (3,1), (5,6), (5,7)]

theorem boundg53 : Universal (edge g53) 9 :=
  LeafCertificates.relabel g53 PortBatch.g443 ([5, 0, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg443) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g4 g53 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg4) (by exact @boundg53) (by decide) (by decide)

def g54 : Edges 8 := [(0,5), (1,0), (1,2), (3,2), (4,2), (5,6), (5,7)]

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g52 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg52) (by exact @boundg4) (by decide) (by decide)

def g55 : Edges 4 := [(0,1), (2,1), (3,1)]

theorem boundg55 : Universal (edge g55) 6 :=
  LeafCertificates.relabel g55 g31 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g55 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    6 4 (by exact @boundg55) (by exact @boundg12) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 12 :=
  by_window ([g54p2, g54p0] : List (Rule (edge g54))).get 12 6 0 (by decide) (by decide)

def g51p5 : Rule (edge g51) :=
  labelled_rule g51 g54 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg54) (by exact @boundg4) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 13 :=
  ScoreSeed.by_scores ([g51p2, g51p1, g51p5] : List (Rule (edge g51))).get 13 6 8 (by decide) middle1

def g49p7 : Rule (edge g49) :=
  labelled_rule g49 g51 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8]).get
    13 0 (by exact @boundg51) (by exact @boundg4) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 14 :=
  by_window ([g49p2, g49p0, g49p7] : List (Rule (edge g49))).get 14 7 0 (by decide) (by decide)

def g47p5 : Rule (edge g47) :=
  labelled_rule g47 g49 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg49) (by exact @boundg4) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 16 :=
  by_window ([g47p2, g47p5] : List (Rule (edge g47))).get 16 8 0 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 16 :=
  combine_pieces g46 g47 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    16 2 (by exact @boundg47) (by exact @boundg9) (by decide) (by decide)

def g34p11 : Rule (edge g34) :=
  labelled_rule g34 g7 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg7) (by exact @boundg46) (by decide) (by decide)

def g56 : Edges 16 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g57 : Edges 13 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g58 : Edges 11 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g59 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

def g60 : Edges 4 := [(1,0), (2,0), (2,3)]

theorem boundg60 : Universal (edge g60) 4 :=
  LeafCertificates.relabel g60 PortBatch.g8 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g59p4 : Rule (edge g59) :=
  labelled_rule g59 g9 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg60) (by decide) (by decide)

def g61 : Edges 6 := [(1,0), (2,0), (2,3), (4,2), (5,4)]

def g62 : Edges 3 := [(1,0)]

theorem boundg62 : Universal (edge g62) 3 :=
  LeafCertificates.relabel g62 PortBatch.g117 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g61p2 : Rule (edge g61) :=
  labelled_rule g61 g13 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg13) (by exact @boundg62) (by decide) (by decide)

def g61p4 : Rule (edge g61) :=
  labelled_rule g61 g2 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg60) (by decide) (by decide)

def g63 : Edges 5 := [(1,0), (2,0), (2,3), (4,2)]

theorem boundg63 : Universal (edge g63) 5 :=
  LeafCertificates.relabel g63 PortBatch.g314 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g61p5 : Rule (edge g61) :=
  labelled_rule g61 g4 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg63) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 6 :=
  by_window ([g61p2, g61p4, g61p5] : List (Rule (edge g61))).get 6 0 3 (by decide) (by decide)

def g59p5 : Rule (edge g59) :=
  labelled_rule g59 g4 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg61) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 8 :=
  by_window ([g59p4, g59p5] : List (Rule (edge g59))).get 8 0 4 (by decide) (by decide)

def g58p2 : Rule (edge g58) :=
  labelled_rule g58 g59 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg59) (by exact @boundg26) (by decide) (by decide)

def g64 : Edges 6 := [(1,2), (3,1), (4,3), (5,3)]

theorem boundg64 : Universal (edge g64) 6 :=
  LeafCertificates.relabel g64 g33 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg33) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g64 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 6 (by exact @boundg64) (by exact @boundg31) (by decide) (by decide)

def g65 : Edges 7 := [(0,2), (1,0), (2,3), (2,4), (2,5)]

theorem boundg65 : Universal (edge g65) 8 :=
  LeafCertificates.relabel g65 PortBatch.g304 ([0, 5, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g58p6 : Rule (edge g58) :=
  labelled_rule g58 g7 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg7) (by exact @boundg65) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 14 :=
  by_window ([g58p2, g58p0, g58p6] : List (Rule (edge g58))).get 14 4 3 (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 14 :=
  combine_pieces g57 g58 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg58) (by exact @boundg9) (by decide) (by decide)

def g56p2 : Rule (edge g56) :=
  labelled_rule g56 g57 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 2 (by exact @boundg57) (by exact @boundg9) (by decide) (by decide)

def g66 : Edges 11 := [(0,1), (1,4), (1,5), (2,1), (3,1), (6,7), (8,6), (9,8), (10,8)]

theorem boundg66 : Universal (edge g66) 12 :=
  LeafCertificates.relabel g66 PortBatch.g461 ([8, 6, 9, 10, 5, 7, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg461) (by decide)

def g56p0 : Rule (edge g56) :=
  labelled_rule g56 g66 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg66) (by exact @boundg31) (by decide) (by decide)

def g67 : Edges 15 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (13,12), (14,12)]

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g57 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg57) (by exact @boundg2) (by decide) (by decide)

def g68 : Edges 10 := [(0,1), (1,4), (2,1), (3,1), (5,6), (7,5), (8,7), (9,7)]

def g69 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg69 : Universal (edge g69) 6 :=
  LeafCertificates.relabel g69 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg68 : Universal (edge g68) 11 :=
  combine_pieces g68 g50 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 6 (by exact @boundg50) (by exact @boundg69) (by decide) (by decide)

def g67p0 : Rule (edge g67) :=
  labelled_rule g67 g68 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg68) (by exact @boundg31) (by decide) (by decide)

def g70 : Edges 14 := [(0,5), (1,0), (1,2), (3,2), (4,2), (5,6), (5,7), (5,8), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g70p2 : Rule (edge g70) :=
  labelled_rule g70 g57 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg57) (by exact @boundg4) (by decide) (by decide)

def g71 : Edges 9 := [(0,1), (2,1), (3,1), (4,5), (6,4), (7,6), (8,6)]

theorem boundg71 : Universal (edge g71) 10 :=
  combine_pieces g71 g55 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg55) (by exact @boundg69) (by decide) (by decide)

def g70p0 : Rule (edge g70) :=
  labelled_rule g70 g71 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg71) (by exact @boundg31) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 20 :=
  by_window ([g70p2, g70p0] : List (Rule (edge g70))).get 20 10 0 (by decide) (by decide)

def g67p5 : Rule (edge g67) :=
  labelled_rule g67 g70 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg70) (by exact @boundg4) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 22 :=
  by_window ([g67p2, g67p0, g67p5] : List (Rule (edge g67))).get 22 11 0 (by decide) (by decide)

def g56p5 : Rule (edge g56) :=
  labelled_rule g56 g67 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg67) (by exact @boundg4) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 24 :=
  by_window ([g56p2, g56p0, g56p5] : List (Rule (edge g56))).get 24 12 0 (by decide) (by decide)

def g34p12 : Rule (edge g34) :=
  labelled_rule g34 g56 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg56) (by exact @boundg4) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 27 :=
  ScoreSeed.by_scores ([g34p1, g34p2, g34p0, g34p11, g34p12] : List (Rule (edge g34))).get 27 13 15 (by decide) middle0

def g24p5 : Rule (edge g24) :=
  labelled_rule g24 g34 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    27 0 (by exact @boundg34) (by exact @boundg4) (by decide) (by decide)

theorem proofr1s0 : Universal (edge g24) 32 :=
  by_window ([g24p2, g24p5] : List (Rule (edge g24))).get 32 16 0 (by decide) (by decide)

theorem fixed1s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g10) 0 2 false) 32 :=
  SingleCatalog.placed _ g24 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr1s0) (by decide)

def cell1s1 : ShortWindow.Cell := ⟨1,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 8 false (edge ForkSavingsGroup0.g10) 0
    ForkSavingsGroup0.site001Labels ForkSavingsGroup0.site001Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed1s0)⟩

def g72 : Edges 18 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g73 : Edges 14 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g74 : Edges 12 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g74p6 : Rule (edge g74) :=
  labelled_rule g74 g12 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg12) (by exact @boundg28) (by decide) (by decide)

def g75 : Edges 11 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8)]

theorem boundg75 : Universal (edge g75) 12 :=
  combine_pieces g75 g29 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg29) (by exact @boundg9) (by decide) (by decide)

def g74p9 : Rule (edge g74) :=
  labelled_rule g74 g4 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg75) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 16 :=
  by_window ([g74p6, g74p9] : List (Rule (edge g74))).get 16 0 8 (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 16 :=
  combine_pieces g73 g74 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg74) (by exact @boundg9) (by decide) (by decide)

def g72p2 : Rule (edge g72) :=
  labelled_rule g72 g73 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 3 (by exact @boundg73) (by exact @boundg26) (by decide) (by decide)

def g76 : Edges 17 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

noncomputable def middle2grade : Fin 17 → ℕ := ([0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g76) 27 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g76) middle2grade 27 13 15 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,11,true,0), (14,11,false,0), (15,14,true,0), (16,14,true,0), (13,11,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g76) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g77 : Edges 16 := [(0,6), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (13,14), (13,15)]

def g78 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g78p5 : Rule (edge g78) :=
  labelled_rule g78 g12 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg12) (by exact @boundg38) (by decide) (by decide)

def g79 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7)]

theorem boundg79 : Universal (edge g79) 12 :=
  combine_pieces g79 g39 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg39) (by exact @boundg9) (by decide) (by decide)

def g78p8 : Rule (edge g78) :=
  labelled_rule g78 g4 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg79) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 16 :=
  by_window ([g78p5, g78p8] : List (Rule (edge g78))).get 16 0 7 (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 18 :=
  combine_pieces g77 g78 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 7 (by exact @boundg78) (by exact @boundg37) (by decide) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g4 g77 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg77) (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g73 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 2 (by exact @boundg73) (by exact @boundg9) (by decide) (by decide)

def g80 : Edges 12 := [(0,1), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g81 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg81 : Universal (edge g81) 8 :=
  LeafCertificates.relabel g81 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg80 : Universal (edge g80) 14 :=
  combine_pieces g80 g44 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 8 (by exact @boundg44) (by exact @boundg81) (by decide) (by decide)

def g76p0 : Rule (edge g76) :=
  labelled_rule g76 g80 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 6 (by exact @boundg80) (by exact @boundg31) (by decide) (by decide)

def g76p11 : Rule (edge g76) :=
  labelled_rule g76 g12 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg12) (by exact @boundg46) (by decide) (by decide)

def g82 : Edges 16 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (13,14), (13,15)]

noncomputable def middle3grade : Fin 16 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g82) 25 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) middle3grade 25 12 15 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,11,false,0), (14,13,true,0), (15,13,true,0), (12,11,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g2) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 15 := [(0,6), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (12,13), (12,14)]

def g84 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g85 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6)]

def g86 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6)]

def g87 : Edges 3 := [(1,0), (1,2)]

theorem boundg87 : Universal (edge g87) 4 :=
  LeafCertificates.relabel g87 g12 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

def g86p1 : Rule (edge g86) :=
  labelled_rule g86 g87 g26 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    4 3 (by exact @boundg87) (by exact @boundg26) (by decide) (by decide)

def g88 : Edges 2 := [(0,1)]

theorem boundg88 : Universal (edge g88) 2 :=
  LeafCertificates.relabel g88 g13 ([1, 0]).get false (by decide) (by decide) (by exact @boundg13) (by decide)

def g86p0 : Rule (edge g86) :=
  labelled_rule g86 g88 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 6 (by exact @boundg88) (by exact @boundg31) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 10 :=
  by_window ([g86p1, g86p0] : List (Rule (edge g86))).get 10 2 3 (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 10 :=
  combine_pieces g85 g86 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg86) (by exact @boundg9) (by decide) (by decide)

def g84p7 : Rule (edge g84) :=
  labelled_rule g84 g4 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg85) (by decide) (by decide)

def g89 : Edges 6 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg89 : Universal (edge g89) 7 :=
  LeafCertificates.relabel g89 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g84p5 : Rule (edge g84) :=
  labelled_rule g84 g12 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg12) (by exact @boundg89) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 14 :=
  by_window ([g84p7, g84p5] : List (Rule (edge g84))).get 14 0 7 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 17 :=
  combine_pieces g83 g84 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 7 (by exact @boundg84) (by exact @boundg37) (by decide) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g4 g83 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg83) (by decide) (by decide)

def g90 : Edges 13 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g91 : Edges 11 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g92 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7)]

def g93 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7)]

def g93p2 : Rule (edge g93) :=
  labelled_rule g93 g60 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg60) (by exact @boundg26) (by decide) (by decide)

def g94 : Edges 3 := [(1,2)]

theorem boundg94 : Universal (edge g94) 3 :=
  LeafCertificates.relabel g94 g62 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg62) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g94 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 6 (by exact @boundg94) (by exact @boundg31) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 11 :=
  by_window ([g93p2, g93p0] : List (Rule (edge g93))).get 11 3 3 (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 11 :=
  combine_pieces g92 g93 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg93) (by exact @boundg9) (by decide) (by decide)

def g91p8 : Rule (edge g91) :=
  labelled_rule g91 g4 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg92) (by decide) (by decide)

def g91p6 : Rule (edge g91) :=
  labelled_rule g91 g12 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg12) (by exact @boundg65) (by decide) (by decide)

def g95 : Edges 6 := [(1,2), (3,1), (3,4), (3,5)]

theorem boundg95 : Universal (edge g95) 7 :=
  LeafCertificates.relabel g95 PendantCases.g656 ([3, 1, 2, 0, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg656) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g95 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 6 (by exact @boundg95) (by exact @boundg31) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 15 :=
  by_window ([g91p8, g91p6, g91p0] : List (Rule (edge g91))).get 15 0 6 (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 15 :=
  combine_pieces g90 g91 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg91) (by exact @boundg9) (by decide) (by decide)

def g82p2 : Rule (edge g82) :=
  labelled_rule g82 g90 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 2 (by exact @boundg90) (by exact @boundg9) (by decide) (by decide)

def g96 : Edges 11 := [(0,1), (1,4), (1,5), (2,1), (3,1), (6,7), (8,6), (8,9), (8,10)]

def g97 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg97 : Universal (edge g97) 7 :=
  LeafCertificates.relabel g97 g17 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg96 : Universal (edge g96) 13 :=
  combine_pieces g96 g44 g97 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg44) (by exact @boundg97) (by decide) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g96 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 6 (by exact @boundg96) (by exact @boundg31) (by decide) (by decide)

def g98 : Edges 15 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14)]

noncomputable def middle4grade : Fin 15 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g98) 23 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g98) middle4grade 23 11 15 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (12,11,false,0), (9,7,true,0), (13,12,true,0), (14,12,true,0), (10,7,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g98) (edge g2) middle4grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g99 : Edges 14 := [(0,6), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12), (11,13)]

def g100 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5), (6,7), (6,8)]

def g101 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg101 : Universal (edge g101) 8 :=
  LeafCertificates.relabel g101 g48 ([0, 4, 5, 6, 7, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

def g100p6 : Rule (edge g100) :=
  labelled_rule g100 g4 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg101) (by decide) (by decide)

def g100p0 : Rule (edge g100) :=
  labelled_rule g100 g22 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg22) (by exact @boundg31) (by decide) (by decide)

def g102 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg102 : Universal (edge g102) 7 :=
  LeafCertificates.relabel g102 g50 ([4, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg50) (by decide)

def g100p5 : Rule (edge g100) :=
  labelled_rule g100 g12 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg12) (by exact @boundg102) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 13 :=
  by_window ([g100p6, g100p0, g100p5] : List (Rule (edge g100))).get 13 0 6 (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 16 :=
  combine_pieces g99 g100 g37 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 7 (by exact @boundg100) (by exact @boundg37) (by decide) (by decide)

def g98p1 : Rule (edge g98) :=
  labelled_rule g98 g4 g99 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg4) (by exact @boundg99) (by decide) (by decide)

def g103 : Edges 12 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8), (9,10), (9,11)]

def g104 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9)]

def g105 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

def g106 : Edges 7 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

theorem boundg106 : Universal (edge g106) 10 :=
  LeafCertificates.relabel g106 PortBatch.g843 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg105 : Universal (edge g105) 10 :=
  combine_pieces g105 g106 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg106) (by exact @boundg9) (by decide) (by decide)

def g104p7 : Rule (edge g104) :=
  labelled_rule g104 g4 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg105) (by decide) (by decide)

def g107 : Edges 5 := [(2,1), (2,3), (2,4)]

theorem boundg107 : Universal (edge g107) 6 :=
  LeafCertificates.relabel g107 PortBatch.g446 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g107 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 6 (by exact @boundg107) (by exact @boundg31) (by decide) (by decide)

def g108 : Edges 6 := [(0,2), (1,0), (2,3), (2,4), (2,5)]

theorem boundg108 : Universal (edge g108) 8 :=
  LeafCertificates.relabel g108 PortBatch.g119 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g104p6 : Rule (edge g104) :=
  labelled_rule g104 g12 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg12) (by exact @boundg108) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 14 :=
  by_window ([g104p7, g104p0, g104p6] : List (Rule (edge g104))).get 14 0 6 (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 14 :=
  combine_pieces g103 g104 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg104) (by exact @boundg9) (by decide) (by decide)

def g98p2 : Rule (edge g98) :=
  labelled_rule g98 g103 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 2 (by exact @boundg103) (by exact @boundg9) (by decide) (by decide)

def g109 : Edges 10 := [(0,1), (1,4), (1,5), (2,1), (3,1), (7,6), (7,8), (7,9)]

theorem boundg109 : Universal (edge g109) 12 :=
  combine_pieces g109 g44 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg44) (by exact @boundg22) (by decide) (by decide)

def g98p0 : Rule (edge g98) :=
  labelled_rule g98 g109 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 6 (by exact @boundg109) (by exact @boundg31) (by decide) (by decide)

def g110 : Edges 14 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13)]

def g111 : Edges 11 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8), (9,10)]

def g112 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8)]

def g113 : Edges 4 := [(2,1), (2,3)]

theorem boundg113 : Universal (edge g113) 4 :=
  LeafCertificates.relabel g113 g30 ([0, 2, 1, 3]).get false (by decide) (by decide) (by exact @boundg30) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g113 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg113) (by exact @boundg31) (by decide) (by decide)

def g112p6 : Rule (edge g112) :=
  labelled_rule g112 g88 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg88) (by exact @boundg108) (by decide) (by decide)

def g114 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

theorem boundg114 : Universal (edge g114) 10 :=
  combine_pieces g114 g106 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg106) (by exact @boundg2) (by decide) (by decide)

def g112p7 : Rule (edge g112) :=
  labelled_rule g112 g4 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg114) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 12 :=
  by_window ([g112p0, g112p6, g112p7] : List (Rule (edge g112))).get 12 0 6 (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 12 :=
  combine_pieces g111 g112 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg112) (by exact @boundg9) (by decide) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g111 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 2 (by exact @boundg111) (by exact @boundg9) (by decide) (by decide)

def g115 : Edges 9 := [(0,1), (1,4), (1,5), (2,1), (3,1), (7,6), (7,8)]

theorem boundg115 : Universal (edge g115) 10 :=
  combine_pieces g115 g44 g87 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @boundg44) (by exact @boundg87) (by decide) (by decide)

def g110p0 : Rule (edge g110) :=
  labelled_rule g110 g115 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg115) (by exact @boundg31) (by decide) (by decide)

def g116 : Edges 13 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12)]

def g116p2 : Rule (edge g116) :=
  labelled_rule g116 g111 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg111) (by exact @boundg2) (by decide) (by decide)

def g117 : Edges 8 := [(0,1), (1,4), (2,1), (3,1), (6,5), (6,7)]

theorem boundg117 : Universal (edge g117) 9 :=
  LeafCertificates.relabel g117 PortBatch.g320 ([2, 1, 3, 4, 5, 6, 0, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg320) (by decide)

def g116p0 : Rule (edge g116) :=
  labelled_rule g116 g117 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7]).get
    9 6 (by exact @boundg117) (by exact @boundg31) (by decide) (by decide)

def g118 : Edges 12 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (11,10)]

def g119 : Edges 10 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8)]

def g120 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6)]

def g121 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg121 : Universal (edge g121) 4 :=
  LeafCertificates.relabel g121 PortPilot.g29 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g120p2 : Rule (edge g120) :=
  labelled_rule g120 g121 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg121) (by exact @boundg26) (by decide) (by decide)

def g122 : Edges 3 := [(2,1)]

theorem boundg122 : Universal (edge g122) 3 :=
  LeafCertificates.relabel g122 g94 ([0, 2, 1]).get false (by decide) (by decide) (by exact @boundg94) (by decide)

def g120p0 : Rule (edge g120) :=
  labelled_rule g120 g122 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 6 (by exact @boundg122) (by exact @boundg31) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 11 :=
  by_window ([g120p2, g120p0] : List (Rule (edge g120))).get 11 3 3 (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 11 :=
  combine_pieces g119 g120 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg120) (by exact @boundg9) (by decide) (by decide)

def g118p2 : Rule (edge g118) :=
  labelled_rule g118 g119 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg119) (by exact @boundg2) (by decide) (by decide)

def g123 : Edges 7 := [(0,1), (1,4), (2,1), (3,1), (6,5)]

theorem boundg123 : Universal (edge g123) 7 :=
  LeafCertificates.relabel g123 PortPilot.g9 ([2, 1, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g118p0 : Rule (edge g118) :=
  labelled_rule g118 g123 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6]).get
    7 6 (by exact @boundg123) (by exact @boundg31) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 17 :=
  by_window ([g118p2, g118p0] : List (Rule (edge g118))).get 17 7 1 (by decide) (by decide)

def g116p12 : Rule (edge g116) :=
  labelled_rule g116 g118 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ())]).get
    17 0 (by exact @boundg118) (by exact @boundg4) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 18 :=
  by_window ([g116p2, g116p0, g116p12] : List (Rule (edge g116))).get 18 9 0 (by decide) (by decide)

def g110p5 : Rule (edge g110) :=
  labelled_rule g110 g116 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg116) (by exact @boundg4) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 20 :=
  by_window ([g110p2, g110p0, g110p5] : List (Rule (edge g110))).get 20 10 0 (by decide) (by decide)

def g98p13 : Rule (edge g98) :=
  labelled_rule g98 g110 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inr ()), .inl 13]).get
    20 0 (by exact @boundg110) (by exact @boundg4) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 23 :=
  ScoreSeed.by_scores ([g98p1, g98p2, g98p0, g98p13] : List (Rule (edge g98))).get 23 11 15 (by decide) middle4

def g82p12 : Rule (edge g82) :=
  labelled_rule g82 g98 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg98) (by exact @boundg4) (by decide) (by decide)

def g124 : Edges 12 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10)]

theorem boundg124 : Universal (edge g124) 16 :=
  combine_pieces g124 g47 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    16 1 (by exact @boundg47) (by exact @boundg2) (by decide) (by decide)

def g82p11 : Rule (edge g82) :=
  labelled_rule g82 g12 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg12) (by exact @boundg124) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 25 :=
  ScoreSeed.by_scores ([g82p1, g82p2, g82p0, g82p12, g82p11] : List (Rule (edge g82))).get 25 12 15 (by decide) middle3

def g76p12 : Rule (edge g76) :=
  labelled_rule g76 g82 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg82) (by exact @boundg4) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 27 :=
  ScoreSeed.by_scores ([g76p1, g76p2, g76p0, g76p11, g76p12] : List (Rule (edge g76))).get 27 13 15 (by decide) middle2

def g72p5 : Rule (edge g72) :=
  labelled_rule g72 g76 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    27 0 (by exact @boundg76) (by exact @boundg4) (by decide) (by decide)

theorem proofr1s1 : Universal (edge g72) 32 :=
  by_window ([g72p2, g72p5] : List (Rule (edge g72))).get 32 16 0 (by decide) (by decide)

theorem fixed1s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g10) 0 2 true) 32 :=
  SingleCatalog.placed _ g72 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr1s1) (by decide)

def cell1s0 : ShortWindow.Cell := ⟨1,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 8 false (edge ForkSavingsGroup0.g10) 0
    ForkSavingsGroup0.site001Labels ForkSavingsGroup0.site001Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed1s1)⟩

def g125 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g126 : Edges 14 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g127 : Edges 12 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g128 : Edges 8 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

def g129 : Edges 6 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

def g129p2 : Rule (edge g129) :=
  labelled_rule g129 g88 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg88) (by exact @boundg26) (by decide) (by decide)

def g130 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg130 : Universal (edge g130) 6 :=
  LeafCertificates.relabel g130 g107 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg107) (by decide)

def g129p0 : Rule (edge g129) :=
  labelled_rule g129 g4 g130 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg4) (by exact @boundg130) (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 8 :=
  by_window ([g129p2, g129p0] : List (Rule (edge g129))).get 8 0 3 (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 8 :=
  combine_pieces g128 g129 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg129) (by exact @boundg9) (by decide) (by decide)

def g127p6 : Rule (edge g127) :=
  labelled_rule g127 g7 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg7) (by exact @boundg128) (by decide) (by decide)

def g131 : Edges 9 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8)]

def g131p6 : Rule (edge g131) :=
  labelled_rule g131 g4 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg128) (by decide) (by decide)

def g131p0 : Rule (edge g131) :=
  labelled_rule g131 g12 g130 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg12) (by exact @boundg130) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 12 :=
  by_window ([g131p6, g131p0] : List (Rule (edge g131))).get 12 0 6 (by decide) (by decide)

def g127p9 : Rule (edge g127) :=
  labelled_rule g127 g9 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg131) (by decide) (by decide)

def g132 : Edges 11 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (10,9)]

def g132p6 : Rule (edge g132) :=
  labelled_rule g132 g13 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg13) (by exact @boundg128) (by decide) (by decide)

def g133 : Edges 5 := [(0,1), (0,2), (3,0), (4,3)]

theorem boundg133 : Universal (edge g133) 6 :=
  LeafCertificates.relabel g133 g69 ([2, 3, 4, 0, 1]).get true (by decide) (by decide) (by exact @boundg69) (by decide)

def g132p0 : Rule (edge g132) :=
  labelled_rule g132 g133 g130 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 6 (by exact @boundg133) (by exact @boundg130) (by decide) (by decide)

def g132p9 : Rule (edge g132) :=
  labelled_rule g132 g2 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0]).get
    1 12 (by exact @boundg2) (by exact @boundg131) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 14 :=
  by_window ([g132p6, g132p0, g132p9] : List (Rule (edge g132))).get 14 1 6 (by decide) (by decide)

def g127p10 : Rule (edge g127) :=
  labelled_rule g127 g4 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg132) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 16 :=
  by_window ([g127p6, g127p9, g127p10] : List (Rule (edge g127))).get 16 0 8 (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 16 :=
  combine_pieces g126 g127 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg127) (by exact @boundg9) (by decide) (by decide)

def g125p2 : Rule (edge g125) :=
  labelled_rule g125 g26 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 16 (by exact @boundg26) (by exact @boundg126) (by decide) (by decide)

def g134 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g135 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

theorem boundg135 : Universal (edge g135) 11 :=
  LeafCertificates.relabel g135 PendantCases.g671 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

theorem boundg134 : Universal (edge g134) 13 :=
  combine_pieces g134 g135 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg135) (by exact @boundg31) (by decide) (by decide)

def g125p0 : Rule (edge g125) :=
  labelled_rule g125 g45 g134 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg45) (by exact @boundg134) (by decide) (by decide)

theorem targetg125at32 : Universal (edge g125) 32 :=
  by_window ([g125p2, g125p0] : List (Rule (edge g125))).get 32 3 13 (by decide) (by decide)

theorem fixed2s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 2 false) 32 :=
  SingleCatalog.placed _ g125 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg125at32) (by decide)

def cell2s0 : ShortWindow.Cell := ⟨2,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 12 true (edge ForkSavingsGroup0.g28) 0
    ForkSavingsGroup0.site002Labels ForkSavingsGroup0.site002Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed2s0)⟩

def g136 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g137 : Edges 14 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g138 : Edges 12 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g138p6 : Rule (edge g138) :=
  labelled_rule g138 g12 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg12) (by exact @boundg128) (by decide) (by decide)

def g139 : Edges 11 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8)]

theorem boundg139 : Universal (edge g139) 12 :=
  combine_pieces g139 g131 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg131) (by exact @boundg9) (by decide) (by decide)

def g138p9 : Rule (edge g138) :=
  labelled_rule g138 g4 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg139) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 16 :=
  by_window ([g138p6, g138p9] : List (Rule (edge g138))).get 16 0 8 (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 16 :=
  combine_pieces g137 g138 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg138) (by exact @boundg9) (by decide) (by decide)

def g136p2 : Rule (edge g136) :=
  labelled_rule g136 g26 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 16 (by exact @boundg26) (by exact @boundg137) (by decide) (by decide)

def g136p0 : Rule (edge g136) :=
  labelled_rule g136 g81 g134 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg81) (by exact @boundg134) (by decide) (by decide)

theorem targetg136at32 : Universal (edge g136) 32 :=
  by_window ([g136p2, g136p0] : List (Rule (edge g136))).get 32 3 13 (by decide) (by decide)

theorem fixed2s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 2 true) 32 :=
  SingleCatalog.placed _ g136 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg136at32) (by decide)

def cell2s1 : ShortWindow.Cell := ⟨2,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 12 true (edge ForkSavingsGroup0.g28) 0
    ForkSavingsGroup0.site002Labels ForkSavingsGroup0.site002Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed2s1)⟩

def g140 : Edges 18 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g141 : Edges 13 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg141 : Universal (edge g141) 16 :=
  combine_pieces g141 g27 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @boundg27) (by exact @boundg2) (by decide) (by decide)

def g140p2 : Rule (edge g140) :=
  labelled_rule g140 g141 g23 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 4 (by exact @boundg141) (by exact @boundg23) (by decide) (by decide)

def g142 : Edges 17 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g142p2 : Rule (edge g142) :=
  labelled_rule g142 g141 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 3 (by exact @boundg141) (by exact @boundg26) (by decide) (by decide)

def g143 : Edges 16 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g144 : Edges 12 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg144 : Universal (edge g144) 14 :=
  combine_pieces g144 g58 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg58) (by exact @boundg2) (by decide) (by decide)

def g143p2 : Rule (edge g143) :=
  labelled_rule g143 g144 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 3 (by exact @boundg144) (by exact @boundg26) (by decide) (by decide)

def g145 : Edges 15 := [(0,6), (1,0), (1,2), (2,4), (2,5), (3,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (13,12), (14,12)]

def g145p2 : Rule (edge g145) :=
  labelled_rule g145 g144 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 2 (by exact @boundg144) (by exact @boundg9) (by decide) (by decide)

def g146 : Edges 10 := [(0,1), (1,3), (1,4), (2,1), (5,6), (7,5), (8,7), (9,7)]

def g147 : Edges 5 := [(0,1), (1,3), (1,4), (2,1)]

theorem boundg147 : Universal (edge g147) 7 :=
  LeafCertificates.relabel g147 g37 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg37) (by decide)

theorem boundg146 : Universal (edge g146) 11 :=
  combine_pieces g146 g147 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 6 (by exact @boundg147) (by exact @boundg69) (by decide) (by decide)

def g145p0 : Rule (edge g145) :=
  labelled_rule g145 g146 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg146) (by exact @boundg31) (by decide) (by decide)

def g148 : Edges 14 := [(0,5), (1,0), (1,2), (2,4), (3,2), (5,6), (5,7), (5,8), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g148p2 : Rule (edge g148) :=
  labelled_rule g148 g144 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg144) (by exact @boundg2) (by decide) (by decide)

def g149 : Edges 9 := [(0,1), (1,3), (2,1), (4,5), (6,4), (7,6), (8,6)]

def g150 : Edges 4 := [(0,1), (1,3), (2,1)]

theorem boundg150 : Universal (edge g150) 5 :=
  LeafCertificates.relabel g150 g42 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg42) (by decide)

theorem boundg149 : Universal (edge g149) 10 :=
  combine_pieces g149 g150 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    5 6 (by exact @boundg150) (by exact @boundg69) (by decide) (by decide)

def g148p0 : Rule (edge g148) :=
  labelled_rule g148 g149 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg149) (by exact @boundg31) (by decide) (by decide)

def g151 : Edges 13 := [(0,4), (1,0), (1,2), (3,2), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g151p2 : Rule (edge g151) :=
  labelled_rule g151 g144 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg144) (by exact @boundg4) (by decide) (by decide)

def g152 : Edges 8 := [(0,1), (2,1), (3,4), (5,3), (6,5), (7,5)]

def g153 : Edges 3 := [(0,1), (2,1)]

theorem boundg153 : Universal (edge g153) 4 :=
  LeafCertificates.relabel g153 g87 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg87) (by decide)

theorem boundg152 : Universal (edge g152) 9 :=
  combine_pieces g152 g153 g69 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg153) (by exact @boundg69) (by decide) (by decide)

def g151p0 : Rule (edge g151) :=
  labelled_rule g151 g152 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 6 (by exact @boundg152) (by exact @boundg31) (by decide) (by decide)

def g154 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g155 : Edges 8 := [(2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g156 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg156 : Universal (edge g156) 8 :=
  LeafCertificates.relabel g156 g45 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg45) (by decide)

theorem boundg155 : Universal (edge g155) 8 :=
  combine_pieces g155 g156 g13 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg156) (by exact @boundg13) (by decide) (by decide)

def g154p1 : Rule (edge g154) :=
  labelled_rule g154 g4 g155 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg155) (by decide) (by decide)

def g157 : Edges 5 := [(1,0), (1,2), (3,2)]

def g158 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg158 : Universal (edge g158) 4 :=
  LeafCertificates.relabel g158 g60 ([3, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg60) (by decide)

theorem boundg157 : Universal (edge g157) 5 :=
  combine_pieces g157 g158 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg158) (by exact @boundg2) (by decide) (by decide)

def g154p4 : Rule (edge g154) :=
  labelled_rule g154 g7 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg7) (by exact @boundg157) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 12 :=
  by_window ([g154p1, g154p4] : List (Rule (edge g154))).get 12 0 5 (by decide) (by decide)

def g151p4 : Rule (edge g151) :=
  labelled_rule g151 g154 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg154) (by exact @boundg26) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 18 :=
  by_window ([g151p2, g151p0, g151p4] : List (Rule (edge g151))).get 18 9 0 (by decide) (by decide)

def g148p4 : Rule (edge g148) :=
  labelled_rule g148 g151 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg151) (by exact @boundg4) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 20 :=
  by_window ([g148p2, g148p0, g148p4] : List (Rule (edge g148))).get 20 10 0 (by decide) (by decide)

def g145p4 : Rule (edge g145) :=
  labelled_rule g145 g148 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg148) (by exact @boundg4) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 22 :=
  by_window ([g145p2, g145p0, g145p4] : List (Rule (edge g145))).get 22 11 0 (by decide) (by decide)

def g143p4 : Rule (edge g143) :=
  labelled_rule g143 g145 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg145) (by exact @boundg4) (by decide) (by decide)

def g159 : Edges 11 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,7), (8,6), (9,8), (10,8)]

theorem boundg159 : Universal (edge g159) 12 :=
  LeafCertificates.relabel g159 PortBatch.g399 ([9, 6, 10, 5, 7, 8, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg399) (by decide)

def g143p0 : Rule (edge g143) :=
  labelled_rule g143 g159 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg159) (by exact @boundg31) (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 25 :=
  by_window ([g143p2, g143p4, g143p0] : List (Rule (edge g143))).get 25 12 0 (by decide) (by decide)

def g142p12 : Rule (edge g142) :=
  labelled_rule g142 g143 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg143) (by exact @boundg4) (by decide) (by decide)

def g160 : Edges 12 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg160 : Universal (edge g160) 14 :=
  LeafCertificates.relabel g160 g43 ([4, 1, 5, 0, 2, 3, 9, 10, 11, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg43) (by decide)

def g142p0 : Rule (edge g142) :=
  labelled_rule g142 g160 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 6 (by exact @boundg160) (by exact @boundg31) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 28 :=
  by_window ([g142p2, g142p12, g142p0] : List (Rule (edge g142))).get 28 14 0 (by decide) (by decide)

def g140p4 : Rule (edge g140) :=
  labelled_rule g140 g142 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    28 0 (by exact @boundg142) (by exact @boundg4) (by decide) (by decide)

theorem proofr3s0 : Universal (edge g140) 32 :=
  by_window ([g140p2, g140p4] : List (Rule (edge g140))).get 32 16 0 (by decide) (by decide)

theorem fixed3s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g45) 0 2 false) 32 :=
  SingleCatalog.placed _ g140 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr3s0) (by decide)

def cell3s1 : ShortWindow.Cell := ⟨3,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 8 false (edge ForkSavingsGroup0.g45) 0
    ForkSavingsGroup0.site003Labels ForkSavingsGroup0.site003Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed3s0)⟩

def g161 : Edges 18 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g162 : Edges 13 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg162 : Universal (edge g162) 16 :=
  combine_pieces g162 g74 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @boundg74) (by exact @boundg2) (by decide) (by decide)

def g161p2 : Rule (edge g161) :=
  labelled_rule g161 g162 g23 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 4 (by exact @boundg162) (by exact @boundg23) (by decide) (by decide)

def g163 : Edges 17 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g163p2 : Rule (edge g163) :=
  labelled_rule g163 g162 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 3 (by exact @boundg162) (by exact @boundg26) (by decide) (by decide)

def g164 : Edges 16 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (14,15)]

def g165 : Edges 11 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,7), (6,8), (9,6), (9,10)]

def g166 : Edges 6 := [(0,1), (1,3), (1,4), (1,5), (2,1)]

def g167 : Edges 5 := [(0,1), (0,2), (3,0), (3,4)]

theorem boundg166 : Universal (edge g166) 9 :=
  LeafCertificates.relabel g166 g44 ([4, 1, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg44) (by decide)

theorem boundg167 : Universal (edge g167) 5 :=
  LeafCertificates.relabel g167 PortBatch.g358 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg165 : Universal (edge g165) 11 :=
  combine_pieces g165 g166 g167 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 5 (by exact @boundg166) (by exact @boundg167) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g165 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 6 (by exact @boundg165) (by exact @boundg31) (by decide) (by decide)

def g168 : Edges 12 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (7,8), (7,9), (10,7), (10,11)]

def g169 : Edges 11 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (9,10)]

def g169p6 : Rule (edge g169) :=
  labelled_rule g169 g88 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg88) (by exact @boundg28) (by decide) (by decide)

def g170 : Edges 6 := [(1,2), (1,3), (4,1), (4,5)]

theorem boundg170 : Universal (edge g170) 6 :=
  LeafCertificates.relabel g170 PendantCorners61.g89 ([3, 0, 4, 5, 1, 2]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg89) (by decide)

def g169p0 : Rule (edge g169) :=
  labelled_rule g169 g170 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 6 (by exact @boundg170) (by exact @boundg31) (by decide) (by decide)

def g171 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8)]

theorem boundg171 : Universal (edge g171) 12 :=
  combine_pieces g171 g29 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g169p9 : Rule (edge g169) :=
  labelled_rule g169 g4 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg171) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 14 :=
  by_window ([g169p6, g169p0, g169p9] : List (Rule (edge g169))).get 14 0 6 (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 14 :=
  combine_pieces g168 g169 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg169) (by exact @boundg2) (by decide) (by decide)

def g164p2 : Rule (edge g164) :=
  labelled_rule g164 g168 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 3 (by exact @boundg168) (by exact @boundg26) (by decide) (by decide)

def g172 : Edges 15 := [(0,6), (1,0), (1,2), (2,4), (2,5), (3,2), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (13,14)]

def g173 : Edges 10 := [(0,1), (1,3), (1,4), (2,1), (5,6), (5,7), (8,5), (8,9)]

theorem boundg173 : Universal (edge g173) 10 :=
  LeafCertificates.relabel g173 PortBatch.g436 ([4, 3, 5, 6, 7, 0, 8, 9, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg436) (by decide)

def g172p0 : Rule (edge g172) :=
  labelled_rule g172 g173 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 6 (by exact @boundg173) (by exact @boundg31) (by decide) (by decide)

def g172p2 : Rule (edge g172) :=
  labelled_rule g172 g168 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 2 (by exact @boundg168) (by exact @boundg9) (by decide) (by decide)

def g174 : Edges 14 := [(0,5), (1,0), (1,2), (2,4), (3,2), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,9), (12,13)]

def g175 : Edges 11 := [(0,5), (1,0), (1,2), (2,4), (3,2), (5,6), (5,7), (5,8)]

def g176 : Edges 9 := [(0,5), (1,0), (1,2), (2,4), (3,2), (5,6), (5,7), (5,8)]

def g177 : Edges 5 := [(1,0), (1,2), (2,4), (3,2)]

theorem boundg177 : Universal (edge g177) 5 :=
  LeafCertificates.relabel g177 g63 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg63) (by decide)

def g176p5 : Rule (edge g176) :=
  labelled_rule g176 g177 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 3 (by exact @boundg177) (by exact @boundg26) (by decide) (by decide)

def g178 : Edges 7 := [(0,3), (1,0), (3,4), (3,5), (3,6)]

theorem boundg178 : Universal (edge g178) 8 :=
  LeafCertificates.relabel g178 g65 ([0, 1, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg65) (by decide)

def g176p2 : Rule (edge g176) :=
  labelled_rule g176 g178 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg178) (by exact @boundg2) (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 11 :=
  by_window ([g176p5, g176p2] : List (Rule (edge g176))).get 11 5 1 (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 11 :=
  combine_pieces g175 g176 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg176) (by exact @boundg9) (by decide) (by decide)

def g174p9 : Rule (edge g174) :=
  labelled_rule g174 g88 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 11 (by exact @boundg88) (by exact @boundg175) (by decide) (by decide)

def g179 : Edges 9 := [(0,1), (1,3), (2,1), (4,5), (4,6), (7,4), (7,8)]

theorem boundg179 : Universal (edge g179) 9 :=
  LeafCertificates.relabel g179 PortBatch.g440 ([4, 3, 5, 6, 0, 7, 8, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg440) (by decide)

def g174p0 : Rule (edge g174) :=
  labelled_rule g174 g179 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 6 (by exact @boundg179) (by exact @boundg31) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 20 :=
  by_window ([g174p9, g174p0] : List (Rule (edge g174))).get 20 2 6 (by decide) (by decide)

def g172p4 : Rule (edge g172) :=
  labelled_rule g172 g174 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg174) (by exact @boundg4) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 22 :=
  by_window ([g172p0, g172p2, g172p4] : List (Rule (edge g172))).get 22 10 0 (by decide) (by decide)

def g164p4 : Rule (edge g164) :=
  labelled_rule g164 g172 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg172) (by exact @boundg4) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 25 :=
  by_window ([g164p0, g164p2, g164p4] : List (Rule (edge g164))).get 25 11 0 (by decide) (by decide)

def g163p15 : Rule (edge g163) :=
  labelled_rule g163 g164 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr (.inr ()), .inl 15]).get
    25 0 (by exact @boundg164) (by exact @boundg4) (by decide) (by decide)

def g180 : Edges 12 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg180 : Universal (edge g180) 14 :=
  combine_pieces g180 g166 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 8 (by exact @boundg166) (by exact @boundg81) (by decide) (by decide)

def g163p0 : Rule (edge g163) :=
  labelled_rule g163 g180 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 6 (by exact @boundg180) (by exact @boundg31) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 28 :=
  by_window ([g163p2, g163p15, g163p0] : List (Rule (edge g163))).get 28 14 0 (by decide) (by decide)

def g161p4 : Rule (edge g161) :=
  labelled_rule g161 g163 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    28 0 (by exact @boundg163) (by exact @boundg4) (by decide) (by decide)

theorem proofr3s1 : Universal (edge g161) 32 :=
  by_window ([g161p2, g161p4] : List (Rule (edge g161))).get 32 16 0 (by decide) (by decide)

theorem fixed3s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g45) 0 2 true) 32 :=
  SingleCatalog.placed _ g161 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr3s1) (by decide)

def cell3s0 : ShortWindow.Cell := ⟨3,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 8 false (edge ForkSavingsGroup0.g45) 0
    ForkSavingsGroup0.site003Labels ForkSavingsGroup0.site003Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed3s1)⟩

def g181 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g182 : Edges 13 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg182 : Universal (edge g182) 16 :=
  combine_pieces g182 g127 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @boundg127) (by exact @boundg2) (by decide) (by decide)

def g181p2 : Rule (edge g181) :=
  labelled_rule g181 g23 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 16 (by exact @boundg23) (by exact @boundg182) (by decide) (by decide)

def g183 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g183p2 : Rule (edge g183) :=
  labelled_rule g183 g26 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @boundg26) (by exact @boundg182) (by decide) (by decide)

def g184 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,7), (6,8), (6,9)]

theorem boundg184 : Universal (edge g184) 12 :=
  LeafCertificates.relabel g184 g109 ([4, 1, 5, 0, 2, 3, 7, 6, 8, 9]).get false (by decide) (by decide) (by exact @boundg109) (by decide)

def g183p0 : Rule (edge g183) :=
  labelled_rule g183 g45 g184 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 12 (by exact @boundg45) (by exact @boundg184) (by decide) (by decide)

def g185 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g185p2 : Rule (edge g185) :=
  labelled_rule g185 g9 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 16 (by exact @boundg9) (by exact @boundg182) (by decide) (by decide)

def g186 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,6), (5,7), (5,8)]

def g187 : Edges 5 := [(1,0), (1,2), (3,1), (4,1)]

theorem boundg187 : Universal (edge g187) 7 :=
  LeafCertificates.relabel g187 g147 ([3, 1, 4, 0, 2]).get false (by decide) (by decide) (by exact @boundg147) (by decide)

theorem boundg186 : Universal (edge g186) 11 :=
  combine_pieces g186 g187 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 6 (by exact @boundg187) (by exact @boundg31) (by decide) (by decide)

def g185p0 : Rule (edge g185) :=
  labelled_rule g185 g45 g186 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg45) (by exact @boundg186) (by decide) (by decide)

def g188 : Edges 15 := [(0,1), (0,5), (2,1), (2,3), (4,2), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

def g189 : Edges 11 := [(0,1), (0,5), (2,1), (2,3), (4,2), (5,6), (5,7), (5,8)]

def g190 : Edges 9 := [(0,1), (0,5), (2,1), (2,3), (4,2), (5,6), (5,7), (5,8)]

def g191 : Edges 8 := [(0,4), (1,2), (3,1), (4,5), (4,6), (4,7)]

theorem boundg191 : Universal (edge g191) 8 :=
  LeafCertificates.relabel g191 PortPilot.g50 ([6, 0, 1, 7, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg50) (by decide)

def g190p1 : Rule (edge g190) :=
  labelled_rule g190 g191 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg191) (by exact @boundg4) (by decide) (by decide)

def g192 : Edges 5 := [(0,1), (2,1), (2,3), (4,2)]

theorem boundg192 : Universal (edge g192) 5 :=
  LeafCertificates.relabel g192 g177 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg177) (by decide)

def g190p5 : Rule (edge g190) :=
  labelled_rule g190 g192 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 3 (by exact @boundg192) (by exact @boundg26) (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 11 :=
  by_window ([g190p1, g190p5] : List (Rule (edge g190))).get 11 5 0 (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 11 :=
  combine_pieces g189 g190 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg190) (by exact @boundg9) (by decide) (by decide)

def g188p9 : Rule (edge g188) :=
  labelled_rule g188 g7 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg7) (by exact @boundg189) (by decide) (by decide)

def g188p2 : Rule (edge g188) :=
  labelled_rule g188 g2 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @boundg2) (by exact @boundg182) (by decide) (by decide)

def g193 : Edges 8 := [(1,0), (1,2), (3,1), (4,5), (4,6), (4,7)]

theorem boundg193 : Universal (edge g193) 9 :=
  LeafCertificates.relabel g193 PortBatch.g374 ([6, 0, 7, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

def g188p0 : Rule (edge g188) :=
  labelled_rule g188 g45 g193 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 9 (by exact @boundg45) (by exact @boundg193) (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 20 :=
  by_window ([g188p9, g188p2, g188p0] : List (Rule (edge g188))).get 20 1 9 (by decide) (by decide)

def g185p4 : Rule (edge g185) :=
  labelled_rule g185 g4 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg188) (by decide) (by decide)

def g194 : Edges 12 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (6,7), (6,8), (6,9)]

def g195 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (6,7), (6,8), (6,9)]

def g196 : Edges 9 := [(0,5), (1,2), (3,1), (4,1), (5,6), (5,7), (5,8)]

theorem boundg196 : Universal (edge g196) 10 :=
  LeafCertificates.relabel g196 PortBatch.g361 ([6, 0, 1, 7, 8, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

def g195p1 : Rule (edge g195) :=
  labelled_rule g195 g196 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg196) (by exact @boundg4) (by decide) (by decide)

def g197 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (5,2)]

theorem boundg197 : Universal (edge g197) 7 :=
  LeafCertificates.relabel g197 PortBatch.g352 ([2, 1, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg352) (by decide)

def g195p6 : Rule (edge g195) :=
  labelled_rule g195 g197 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    7 3 (by exact @boundg197) (by exact @boundg26) (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 14 :=
  by_window ([g195p1, g195p6] : List (Rule (edge g195))).get 14 7 0 (by decide) (by decide)

theorem boundg194 : Universal (edge g194) 14 :=
  combine_pieces g194 g195 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    14 2 (by exact @boundg195) (by exact @boundg9) (by decide) (by decide)

def g185p10 : Rule (edge g185) :=
  labelled_rule g185 g7 g194 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg7) (by exact @boundg194) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 22 :=
  by_window ([g185p2, g185p0, g185p4, g185p10] : List (Rule (edge g185))).get 22 0 11 (by decide) (by decide)

def g183p4 : Rule (edge g183) :=
  labelled_rule g183 g4 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg185) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 25 :=
  by_window ([g183p2, g183p0, g183p4] : List (Rule (edge g183))).get 25 0 12 (by decide) (by decide)

def g181p4 : Rule (edge g181) :=
  labelled_rule g181 g4 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 25 (by exact @boundg4) (by exact @boundg183) (by decide) (by decide)

theorem proofr4s0 : Universal (edge g181) 32 :=
  by_window ([g181p2, g181p4] : List (Rule (edge g181))).get 32 0 16 (by decide) (by decide)

theorem fixed4s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g54) 0 2 false) 32 :=
  SingleCatalog.placed _ g181 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr4s0) (by decide)

def cell4s0 : ShortWindow.Cell := ⟨4,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 12 true (edge ForkSavingsGroup0.g54) 0
    ForkSavingsGroup0.site004Labels ForkSavingsGroup0.site004Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed4s0)⟩

def g198 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g199 : Edges 13 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg199 : Universal (edge g199) 16 :=
  combine_pieces g199 g138 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @boundg138) (by exact @boundg2) (by decide) (by decide)

def g198p2 : Rule (edge g198) :=
  labelled_rule g198 g23 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 16 (by exact @boundg23) (by exact @boundg199) (by decide) (by decide)

def g200 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g200p2 : Rule (edge g200) :=
  labelled_rule g200 g26 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @boundg26) (by exact @boundg199) (by decide) (by decide)

def g200p0 : Rule (edge g200) :=
  labelled_rule g200 g81 g184 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 12 (by exact @boundg81) (by exact @boundg184) (by decide) (by decide)

def g201 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (13,14), (13,15)]

def g201p2 : Rule (edge g201) :=
  labelled_rule g201 g9 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 16 (by exact @boundg9) (by exact @boundg199) (by decide) (by decide)

def g201p0 : Rule (edge g201) :=
  labelled_rule g201 g81 g186 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg81) (by exact @boundg186) (by decide) (by decide)

def g202 : Edges 15 := [(0,1), (0,5), (2,1), (2,3), (4,2), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,9), (12,13), (12,14)]

def g202p9 : Rule (edge g202) :=
  labelled_rule g202 g12 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg12) (by exact @boundg189) (by decide) (by decide)

def g202p2 : Rule (edge g202) :=
  labelled_rule g202 g2 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @boundg2) (by exact @boundg199) (by decide) (by decide)

def g202p0 : Rule (edge g202) :=
  labelled_rule g202 g81 g193 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 9 (by exact @boundg81) (by exact @boundg193) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 20 :=
  by_window ([g202p9, g202p2, g202p0] : List (Rule (edge g202))).get 20 1 9 (by decide) (by decide)

def g201p4 : Rule (edge g201) :=
  labelled_rule g201 g4 g202 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg202) (by decide) (by decide)

def g201p10 : Rule (edge g201) :=
  labelled_rule g201 g12 g194 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg12) (by exact @boundg194) (by decide) (by decide)

theorem boundg201 : Universal (edge g201) 22 :=
  by_window ([g201p2, g201p0, g201p4, g201p10] : List (Rule (edge g201))).get 22 0 11 (by decide) (by decide)

def g200p4 : Rule (edge g200) :=
  labelled_rule g200 g4 g201 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg201) (by decide) (by decide)

theorem boundg200 : Universal (edge g200) 25 :=
  by_window ([g200p2, g200p0, g200p4] : List (Rule (edge g200))).get 25 0 12 (by decide) (by decide)

def g198p4 : Rule (edge g198) :=
  labelled_rule g198 g4 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 25 (by exact @boundg4) (by exact @boundg200) (by decide) (by decide)

theorem proofr4s1 : Universal (edge g198) 32 :=
  by_window ([g198p2, g198p4] : List (Rule (edge g198))).get 32 0 16 (by decide) (by decide)

theorem fixed4s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g54) 0 2 true) 32 :=
  SingleCatalog.placed _ g198 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr4s1) (by decide)

def cell4s1 : ShortWindow.Cell := ⟨4,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 12 true (edge ForkSavingsGroup0.g54) 0
    ForkSavingsGroup0.site004Labels ForkSavingsGroup0.site004Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed4s1)⟩

def g203 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g204 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

def g205 : Edges 7 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

def g206 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg205 : Universal (edge g205) 11 :=
  LeafCertificates.relabel g205 PendantCases.g660 ([5, 0, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg660) (by decide)

theorem boundg206 : Universal (edge g206) 6 :=
  LeafCertificates.relabel g206 g55 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg55) (by decide)

theorem boundg204 : Universal (edge g204) 13 :=
  combine_pieces g204 g205 g206 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg205) (by exact @boundg206) (by decide) (by decide)

def g203p0 : Rule (edge g203) :=
  labelled_rule g203 g45 g204 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg45) (by exact @boundg204) (by decide) (by decide)

def g207 : Edges 15 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14)]

def g208 : Edges 15 := [(0,12), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,0), (8,9), (8,10), (8,11), (13,12), (14,12)]

noncomputable def middle5grade : Fin 15 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g208) 24 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g208) middle5grade 24 11 15 {2}
    [(1,2,false,0), (4,2,true,0), (3,2,false,0), (0,1,true,0), (12,0,true,0), (8,0,false,0), (13,12,false,0), (14,12,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,true,0), (6,2,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g208) (edge g2) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g209 : Edges 14 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (11,0), (11,12), (11,13)]

def g210 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (8,10)]

def g211 : Edges 6 := [(0,1), (3,0), (3,4), (3,5)]

theorem boundg211 : Universal (edge g211) 7 :=
  LeafCertificates.relabel g211 g95 ([1, 2, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg95) (by decide)

def g210p2 : Rule (edge g210) :=
  labelled_rule g210 g23 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg23) (by exact @boundg211) (by decide) (by decide)

def g212 : Edges 10 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

theorem boundg212 : Universal (edge g212) 12 :=
  LeafCertificates.relabel g212 PendantCases.g777 ([9, 0, 1, 6, 2, 3, 4, 5, 7, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg777) (by decide)

def g210p8 : Rule (edge g210) :=
  labelled_rule g210 g4 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg212) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 16 :=
  by_window ([g210p2, g210p8] : List (Rule (edge g210))).get 16 0 7 (by decide) (by decide)

theorem boundg209 : Universal (edge g209) 16 :=
  combine_pieces g209 g210 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg210) (by exact @boundg26) (by decide) (by decide)

def g207p8 : Rule (edge g207) :=
  labelled_rule g207 g209 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg209) (by exact @boundg4) (by decide) (by decide)

def g207p0 : Rule (edge g207) :=
  labelled_rule g207 g12 g204 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg12) (by exact @boundg204) (by decide) (by decide)

def g213 : Edges 14 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8)]

def g214 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8)]

def g215 : Edges 12 := [(1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,0), (8,9), (8,10), (8,11)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g215) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g215) middle6grade 18 8 11 {2}
    [(1,2,false,0), (4,2,true,0), (3,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,true,0), (6,2,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g215) (edge g2) middle6grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g216 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

def g217 : Edges 8 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

theorem boundg217 : Universal (edge g217) 12 :=
  LeafCertificates.relabel g217 PendantCases.g778 ([7, 0, 1, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg778) (by decide)

theorem boundg216 : Universal (edge g216) 12 :=
  combine_pieces g216 g217 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @boundg217) (by exact @boundg26) (by decide) (by decide)

def g214p8 : Rule (edge g214) :=
  labelled_rule g214 g216 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg216) (by exact @boundg4) (by decide) (by decide)

def g214p0 : Rule (edge g214) :=
  labelled_rule g214 g4 g204 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg204) (by decide) (by decide)

def g218 : Edges 7 := [(0,1), (0,3), (4,3), (5,3), (6,3)]

def g219 : Edges 6 := [(0,1), (0,2), (3,2), (4,2), (5,2)]

theorem boundg219 : Universal (edge g219) 10 :=
  LeafCertificates.relabel g219 PortBatch.g546 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg218 : Universal (edge g218) 10 :=
  combine_pieces g218 g219 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 1 (by exact @boundg219) (by exact @boundg2) (by decide) (by decide)

def g214p2 : Rule (edge g214) :=
  labelled_rule g214 g23 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg23) (by exact @boundg218) (by decide) (by decide)

theorem boundg214 : Universal (edge g214) 18 :=
  ScoreSeed.by_scores ([g214p8, g214p0, g214p2] : List (Rule (edge g214))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge g214) (E:=edge g215) (by decide) middle6 (by decide))

theorem boundg213 : Universal (edge g213) 18 :=
  combine_pieces g213 g214 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @boundg214) (by exact @boundg9) (by decide) (by decide)

def g207p12 : Rule (edge g207) :=
  labelled_rule g207 g4 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg4) (by exact @boundg213) (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 24 :=
  ScoreSeed.by_scores ([g207p8, g207p0, g207p12] : List (Rule (edge g207))).get 24 8 12 (by decide) (PortOrder.turn_middle (D:=edge g207) (E:=edge g208) (by decide) middle5 (by decide))

def g203p15 : Rule (edge g203) :=
  labelled_rule g203 g9 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inl 0, .inl 1]).get
    2 24 (by exact @boundg9) (by exact @boundg207) (by decide) (by decide)

theorem proofr5s0 : Universal (edge g203) 32 :=
  by_window ([g203p0, g203p15] : List (Rule (edge g203))).get 32 2 13 (by decide) (by decide)

theorem fixed5s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g62) 0 2 false) 32 :=
  SingleCatalog.placed _ g203 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr5s0) (by decide)

def cell5s0 : ShortWindow.Cell := ⟨5,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g61) 12 true (edge ForkSavingsGroup0.g62) 0
    ForkSavingsGroup0.site005Labels ForkSavingsGroup0.site005Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed5s0)⟩

def g220 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g220p0 : Rule (edge g220) :=
  labelled_rule g220 g81 g204 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg81) (by exact @boundg204) (by decide) (by decide)

def g221 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14)]

theorem boundg221 : Universal (edge g221) 24 :=
  combine_pieces g221 g207 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr 0, .inr 1]).get
    24 2 (by exact @boundg207) (by exact @boundg9) (by decide) (by decide)

def g220p15 : Rule (edge g220) :=
  labelled_rule g220 g4 g221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg221) (by decide) (by decide)

theorem proofr5s1 : Universal (edge g220) 32 :=
  by_window ([g220p0, g220p15] : List (Rule (edge g220))).get 32 0 13 (by decide) (by decide)

theorem fixed5s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g62) 0 2 true) 32 :=
  SingleCatalog.placed _ g220 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr5s1) (by decide)

def cell5s1 : ShortWindow.Cell := ⟨5,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g61) 12 true (edge ForkSavingsGroup0.g62) 0
    ForkSavingsGroup0.site005Labels ForkSavingsGroup0.site005Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed5s1)⟩

def g222 : Edges 18 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g223 : Edges 5 := []

theorem boundg223 : Universal (edge g223) 5 :=
  LeafCertificates.relabel g223 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g222p2 : Rule (edge g222) :=
  labelled_rule g222 g27 g223 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 5 (by exact @boundg27) (by exact @boundg223) (by decide) (by decide)

def g224 : Edges 17 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g225 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (9,7), (10,9), (11,9)]

def g226 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6)]

theorem boundg226 : Universal (edge g226) 11 :=
  LeafCertificates.relabel g226 PendantCases.g669 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg669) (by decide)

theorem boundg225 : Universal (edge g225) 13 :=
  combine_pieces g225 g226 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 6 (by exact @boundg226) (by exact @boundg69) (by decide) (by decide)

def g224p0 : Rule (edge g224) :=
  labelled_rule g224 g225 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 6 (by exact @boundg225) (by exact @boundg31) (by decide) (by decide)

def g227 : Edges 13 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g227p0 : Rule (edge g227) :=
  labelled_rule g227 g225 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg225) (by exact @boundg4) (by decide) (by decide)

def g227p2 : Rule (edge g227) :=
  labelled_rule g227 g59 g223 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 5 (by exact @boundg59) (by exact @boundg223) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 18 :=
  by_window ([g227p0, g227p2] : List (Rule (edge g227))).get 18 8 0 (by decide) (by decide)

def g224p8 : Rule (edge g224) :=
  labelled_rule g224 g227 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 3 (by exact @boundg227) (by exact @boundg26) (by decide) (by decide)

def g228 : Edges 16 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g228p0 : Rule (edge g228) :=
  labelled_rule g228 g225 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 4 (by exact @boundg225) (by exact @boundg12) (by decide) (by decide)

def g228p8 : Rule (edge g228) :=
  labelled_rule g228 g227 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 2 (by exact @boundg227) (by exact @boundg9) (by decide) (by decide)

def g229 : Edges 15 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (10,0), (10,11), (12,10), (13,12), (14,12)]

def g229p0 : Rule (edge g229) :=
  labelled_rule g229 g225 g88 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 2 (by exact @boundg225) (by exact @boundg88) (by decide) (by decide)

def g230 : Edges 9 := [(0,2), (1,0), (2,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g230p0 : Rule (edge g230) :=
  labelled_rule g230 g64 g88 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 2 (by exact @boundg64) (by exact @boundg88) (by decide) (by decide)

def g231 : Edges 5 := [(0,2), (1,0), (2,3)]

theorem boundg231 : Universal (edge g231) 5 :=
  LeafCertificates.relabel g231 PortPilot.g32 ([0, 4, 1, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg32) (by decide)

def g230p4 : Rule (edge g230) :=
  labelled_rule g230 g7 g231 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg7) (by exact @boundg231) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 11 :=
  by_window ([g230p0, g230p4] : List (Rule (edge g230))).get 11 4 2 (by decide) (by decide)

def g229p2 : Rule (edge g229) :=
  labelled_rule g229 g230 g223 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 5 (by exact @boundg230) (by exact @boundg223) (by decide) (by decide)

def g232 : Edges 14 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g232p0 : Rule (edge g232) :=
  labelled_rule g232 g225 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg225) (by exact @boundg2) (by decide) (by decide)

def g233 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g234 : Edges 5 := [(0,2), (1,0), (3,0), (3,4)]

theorem boundg234 : Universal (edge g234) 5 :=
  LeafCertificates.relabel g234 g192 ([2, 3, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg192) (by decide)

def g233p5 : Rule (edge g233) :=
  labelled_rule g233 g9 g234 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg234) (by decide) (by decide)

def g235 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (5,4), (6,4)]

def g236 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg236 : Universal (edge g236) 4 :=
  LeafCertificates.relabel g236 g121 ([2, 3, 0, 1]).get true (by decide) (by decide) (by exact @boundg121) (by decide)

def g235p4 : Rule (edge g235) :=
  labelled_rule g235 g9 g236 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg236) (by decide) (by decide)

def g237 : Edges 6 := [(0,1), (2,0), (2,3), (4,2), (5,4)]

def g238 : Edges 3 := [(0,1)]

theorem boundg238 : Universal (edge g238) 3 :=
  LeafCertificates.relabel g238 g122 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg122) (by decide)

def g237p2 : Rule (edge g237) :=
  labelled_rule g237 g13 g238 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg13) (by exact @boundg238) (by decide) (by decide)

def g237p4 : Rule (edge g237) :=
  labelled_rule g237 g2 g236 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg236) (by decide) (by decide)

def g239 : Edges 5 := [(0,1), (2,0), (2,3), (4,2)]

theorem boundg239 : Universal (edge g239) 5 :=
  LeafCertificates.relabel g239 PortPilot.g20 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g237p5 : Rule (edge g237) :=
  labelled_rule g237 g4 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg239) (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 6 :=
  by_window ([g237p2, g237p4, g237p5] : List (Rule (edge g237))).get 6 0 3 (by decide) (by decide)

def g235p5 : Rule (edge g235) :=
  labelled_rule g235 g4 g237 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg237) (by decide) (by decide)

theorem boundg235 : Universal (edge g235) 8 :=
  by_window ([g235p4, g235p5] : List (Rule (edge g235))).get 8 0 4 (by decide) (by decide)

def g233p1 : Rule (edge g233) :=
  labelled_rule g233 g4 g235 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg235) (by decide) (by decide)

theorem boundg233 : Universal (edge g233) 10 :=
  by_window ([g233p5, g233p1] : List (Rule (edge g233))).get 10 0 5 (by decide) (by decide)

def g232p2 : Rule (edge g232) :=
  labelled_rule g232 g233 g223 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 5 (by exact @boundg233) (by exact @boundg223) (by decide) (by decide)

def g232p8 : Rule (edge g232) :=
  labelled_rule g232 g227 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg227) (by exact @boundg4) (by decide) (by decide)

theorem boundg232 : Universal (edge g232) 20 :=
  by_window ([g232p0, g232p2, g232p8] : List (Rule (edge g232))).get 20 10 0 (by decide) (by decide)

def g229p9 : Rule (edge g229) :=
  labelled_rule g229 g232 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg232) (by exact @boundg4) (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 22 :=
  by_window ([g229p0, g229p2, g229p9] : List (Rule (edge g229))).get 22 11 0 (by decide) (by decide)

def g228p9 : Rule (edge g228) :=
  labelled_rule g228 g229 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg229) (by exact @boundg4) (by decide) (by decide)

def g240 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g240p0 : Rule (edge g240) :=
  labelled_rule g240 g64 g12 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg64) (by exact @boundg12) (by decide) (by decide)

def g241 : Edges 6 := [(0,2), (1,0), (2,3), (2,4)]

theorem boundg241 : Universal (edge g241) 6 :=
  LeafCertificates.relabel g241 g64 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg64) (by decide)

def g240p5 : Rule (edge g240) :=
  labelled_rule g240 g7 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg241) (by decide) (by decide)

def g242 : Edges 7 := [(0,2), (1,0), (2,3), (2,4), (5,0), (5,6)]

theorem boundg242 : Universal (edge g242) 8 :=
  LeafCertificates.relabel g242 g59 ([2, 3, 4, 5, 6, 0, 1]).get true (by decide) (by decide) (by exact @boundg59) (by decide)

def g240p7 : Rule (edge g240) :=
  labelled_rule g240 g9 g242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg242) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 12 :=
  by_window ([g240p0, g240p5, g240p7] : List (Rule (edge g240))).get 12 2 4 (by decide) (by decide)

def g228p2 : Rule (edge g228) :=
  labelled_rule g228 g240 g223 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 5 (by exact @boundg240) (by exact @boundg223) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 24 :=
  by_window ([g228p0, g228p8, g228p9, g228p2] : List (Rule (edge g228))).get 24 12 0 (by decide) (by decide)

def g224p9 : Rule (edge g224) :=
  labelled_rule g224 g228 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg228) (by exact @boundg4) (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 27 :=
  by_window ([g224p0, g224p8, g224p9] : List (Rule (edge g224))).get 27 13 0 (by decide) (by decide)

def g222p13 : Rule (edge g222) :=
  labelled_rule g222 g224 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inr ()), .inl 13, .inl 14, .inl 15, .inl 16]).get
    27 0 (by exact @boundg224) (by exact @boundg4) (by decide) (by decide)

theorem proofr6s0 : Universal (edge g222) 32 :=
  by_window ([g222p2, g222p13] : List (Rule (edge g222))).get 32 16 0 (by decide) (by decide)

theorem fixed6s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g76) 0 2 false) 32 :=
  SingleCatalog.placed _ g222 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr6s0) (by decide)

def cell6s1 : ShortWindow.Cell := ⟨6,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 8 false (edge ForkSavingsGroup0.g76) 0
    ForkSavingsGroup0.site006Labels ForkSavingsGroup0.site006Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed6s0)⟩

def g243 : Edges 18 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g243p2 : Rule (edge g243) :=
  labelled_rule g243 g74 g223 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 5 (by exact @boundg74) (by exact @boundg223) (by decide) (by decide)

def g244 : Edges 17 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16)]

def g245 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (7,9), (10,7), (10,11)]

theorem boundg245 : Universal (edge g245) 12 :=
  combine_pieces g245 g226 g167 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 5 (by exact @boundg226) (by exact @boundg167) (by decide) (by decide)

def g244p0 : Rule (edge g244) :=
  labelled_rule g244 g245 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 6 (by exact @boundg245) (by exact @boundg31) (by decide) (by decide)

def g246 : Edges 13 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,0), (8,9), (8,10), (11,8), (11,12)]

def g246p0 : Rule (edge g246) :=
  labelled_rule g246 g245 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg245) (by exact @boundg4) (by decide) (by decide)

def g247 : Edges 7 := [(1,0), (2,0), (2,3), (2,4), (5,2), (5,6)]

def g247p2 : Rule (edge g247) :=
  labelled_rule g247 g88 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg88) (by exact @boundg16) (by decide) (by decide)

def g248 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (4,5)]

theorem boundg248 : Universal (edge g248) 8 :=
  LeafCertificates.relabel g248 g129 ([3, 2, 4, 5, 0, 1]).get false (by decide) (by decide) (by exact @boundg129) (by decide)

def g247p1 : Rule (edge g247) :=
  labelled_rule g247 g4 g248 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg4) (by exact @boundg248) (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 10 :=
  by_window ([g247p2, g247p1] : List (Rule (edge g247))).get 10 0 4 (by decide) (by decide)

def g246p2 : Rule (edge g246) :=
  labelled_rule g246 g247 g223 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 5 (by exact @boundg247) (by exact @boundg223) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 20 :=
  by_window ([g246p0, g246p2] : List (Rule (edge g246))).get 20 10 0 (by decide) (by decide)

def g244p8 : Rule (edge g244) :=
  labelled_rule g244 g246 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg246) (by exact @boundg26) (by decide) (by decide)

def g249 : Edges 16 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (11,0), (11,12), (11,13), (14,11), (14,15)]

def g249p0 : Rule (edge g249) :=
  labelled_rule g249 g245 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 4 (by exact @boundg245) (by exact @boundg12) (by decide) (by decide)

def g249p8 : Rule (edge g249) :=
  labelled_rule g249 g246 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @boundg246) (by exact @boundg9) (by decide) (by decide)

def g250 : Edges 15 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (11,0), (11,12), (13,11), (13,14)]

def g251 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (9,7), (9,10)]

theorem boundg251 : Universal (edge g251) 11 :=
  combine_pieces g251 g226 g236 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @boundg226) (by exact @boundg236) (by decide) (by decide)

def g250p0 : Rule (edge g250) :=
  labelled_rule g250 g251 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 4 (by exact @boundg251) (by exact @boundg12) (by decide) (by decide)

def g252 : Edges 14 := [(0,7), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,0), (10,11), (12,10), (12,13)]

def g253 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,7), (8,6), (8,9)]

def g254 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (1,5)]

theorem boundg254 : Universal (edge g254) 9 :=
  LeafCertificates.relabel g254 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg253 : Universal (edge g253) 10 :=
  combine_pieces g253 g254 g236 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg254) (by exact @boundg236) (by decide) (by decide)

def g252p0 : Rule (edge g252) :=
  labelled_rule g252 g253 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 4 (by exact @boundg253) (by exact @boundg12) (by decide) (by decide)

def g255 : Edges 13 := [(0,6), (1,0), (1,2), (2,3), (2,4), (2,5), (6,7), (6,8), (9,0), (9,10), (11,9), (11,12)]

def g256 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,6), (7,5), (7,8)]

theorem boundg256 : Universal (edge g256) 9 :=
  combine_pieces g256 g102 g236 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg102) (by exact @boundg236) (by decide) (by decide)

def g255p0 : Rule (edge g255) :=
  labelled_rule g255 g256 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg256) (by exact @boundg12) (by decide) (by decide)

def g257 : Edges 12 := [(0,5), (1,0), (1,2), (2,3), (2,4), (5,6), (5,7), (8,0), (8,9), (10,8), (10,11)]

def g258 : Edges 8 := [(0,1), (1,2), (1,3), (4,5), (6,4), (6,7)]

def g259 : Edges 4 := [(0,1), (1,2), (1,3)]

theorem boundg259 : Universal (edge g259) 5 :=
  LeafCertificates.relabel g259 g150 ([3, 1, 0, 2]).get true (by decide) (by decide) (by exact @boundg150) (by decide)

theorem boundg258 : Universal (edge g258) 8 :=
  combine_pieces g258 g259 g236 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg259) (by exact @boundg236) (by decide) (by decide)

def g257p0 : Rule (edge g257) :=
  labelled_rule g257 g258 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 4 (by exact @boundg258) (by exact @boundg12) (by decide) (by decide)

def g260 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (5,0), (5,6), (7,5), (7,8)]

def g260p5 : Rule (edge g260) :=
  labelled_rule g260 g88 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg88) (by exact @boundg241) (by decide) (by decide)

def g261 : Edges 5 := [(1,2), (3,1), (3,4)]

theorem boundg261 : Universal (edge g261) 5 :=
  LeafCertificates.relabel g261 PortBatch.g518 ([4, 0, 3, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g260p0 : Rule (edge g260) :=
  labelled_rule g260 g261 g12 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg261) (by exact @boundg12) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 11 :=
  by_window ([g260p5, g260p0] : List (Rule (edge g260))).get 11 2 4 (by decide) (by decide)

def g257p2 : Rule (edge g257) :=
  labelled_rule g257 g260 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 2 (by exact @boundg260) (by exact @boundg9) (by decide) (by decide)

def g262 : Edges 11 := [(0,4), (1,0), (1,2), (2,3), (4,5), (4,6), (7,0), (7,8), (9,7), (9,10)]

def g263 : Edges 7 := [(0,1), (1,2), (3,4), (5,3), (5,6)]

def g264 : Edges 3 := [(0,1), (1,2)]

theorem boundg264 : Universal (edge g264) 3 :=
  LeafCertificates.relabel g264 PortPilot.g22 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg263 : Universal (edge g263) 7 :=
  combine_pieces g263 g264 g236 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    3 4 (by exact @boundg264) (by exact @boundg236) (by decide) (by decide)

def g262p0 : Rule (edge g262) :=
  labelled_rule g262 g263 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @boundg263) (by exact @boundg12) (by decide) (by decide)

def g262p2 : Rule (edge g262) :=
  labelled_rule g262 g260 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @boundg260) (by exact @boundg2) (by decide) (by decide)

def g265 : Edges 10 := [(0,3), (1,0), (1,2), (3,4), (3,5), (6,0), (6,7), (8,6), (8,9)]

def g266 : Edges 6 := [(0,1), (2,3), (4,2), (4,5)]

theorem boundg266 : Universal (edge g266) 6 :=
  LeafCertificates.relabel g266 PortPilot.g82 ([4, 5, 0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g265p0 : Rule (edge g265) :=
  labelled_rule g265 g266 g12 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg266) (by exact @boundg12) (by decide) (by decide)

def g265p2 : Rule (edge g265) :=
  labelled_rule g265 g260 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg260) (by exact @boundg4) (by decide) (by decide)

def g267 : Edges 7 := [(1,0), (1,2), (3,0), (3,4), (5,3), (5,6)]

def g268 : Edges 6 := [(2,0), (2,3), (4,2), (4,5)]

theorem boundg268 : Universal (edge g268) 6 :=
  LeafCertificates.relabel g268 g170 ([2, 0, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg170) (by decide)

def g267p1 : Rule (edge g267) :=
  labelled_rule g267 g4 g268 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg268) (by decide) (by decide)

def g269 : Edges 4 := [(1,0), (1,2)]

theorem boundg269 : Universal (edge g269) 4 :=
  LeafCertificates.relabel g269 g113 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @boundg113) (by decide)

def g267p3 : Rule (edge g267) :=
  labelled_rule g267 g88 g269 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg88) (by exact @boundg269) (by decide) (by decide)

theorem boundg267 : Universal (edge g267) 8 :=
  by_window ([g267p1, g267p3] : List (Rule (edge g267))).get 8 0 4 (by decide) (by decide)

def g265p3 : Rule (edge g265) :=
  labelled_rule g265 g267 g9 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg267) (by exact @boundg9) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 13 :=
  by_window ([g265p0, g265p2, g265p3] : List (Rule (edge g265))).get 13 6 0 (by decide) (by decide)

def g262p3 : Rule (edge g262) :=
  labelled_rule g262 g265 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg265) (by exact @boundg4) (by decide) (by decide)

def g270 : Edges 8 := [(1,0), (1,2), (2,3), (4,0), (4,5), (6,4), (6,7)]

def g271 : Edges 7 := [(1,2), (3,0), (3,4), (5,3), (5,6)]

def g272 : Edges 5 := [(1,0), (1,2), (3,1), (3,4)]

theorem boundg272 : Universal (edge g272) 5 :=
  LeafCertificates.relabel g272 g167 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg167) (by decide)

theorem boundg271 : Universal (edge g271) 7 :=
  combine_pieces g271 g272 g88 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg272) (by exact @boundg88) (by decide) (by decide)

def g270p1 : Rule (edge g270) :=
  labelled_rule g270 g4 g271 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg271) (by decide) (by decide)

def g273 : Edges 5 := [(1,0), (1,2), (2,3)]

theorem boundg273 : Universal (edge g273) 5 :=
  LeafCertificates.relabel g273 g261 ([4, 3, 1, 2, 0]).get false (by decide) (by decide) (by exact @boundg261) (by decide)

def g270p4 : Rule (edge g270) :=
  labelled_rule g270 g88 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg88) (by exact @boundg273) (by decide) (by decide)

theorem boundg270 : Universal (edge g270) 10 :=
  by_window ([g270p1, g270p4] : List (Rule (edge g270))).get 10 0 5 (by decide) (by decide)

def g262p4 : Rule (edge g262) :=
  labelled_rule g262 g270 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg270) (by exact @boundg9) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 14 :=
  by_window ([g262p0, g262p2, g262p3, g262p4] : List (Rule (edge g262))).get 14 7 0 (by decide) (by decide)

def g257p3 : Rule (edge g257) :=
  labelled_rule g257 g262 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg262) (by exact @boundg4) (by decide) (by decide)

theorem boundg257 : Universal (edge g257) 16 :=
  by_window ([g257p0, g257p2, g257p3] : List (Rule (edge g257))).get 16 8 0 (by decide) (by decide)

def g255p3 : Rule (edge g255) :=
  labelled_rule g255 g257 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg257) (by exact @boundg4) (by decide) (by decide)

def g274 : Edges 10 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (8,9)]

def g274p0 : Rule (edge g274) :=
  labelled_rule g274 g256 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg256) (by exact @boundg4) (by decide) (by decide)

def g275 : Edges 6 := [(1,0), (2,0), (2,3), (4,2), (4,5)]

def g275p1 : Rule (edge g275) :=
  labelled_rule g275 g4 g272 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg272) (by decide) (by decide)

def g275p2 : Rule (edge g275) :=
  labelled_rule g275 g88 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg88) (by exact @boundg62) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 7 :=
  by_window ([g275p1, g275p2] : List (Rule (edge g275))).get 7 0 3 (by decide) (by decide)

def g274p2 : Rule (edge g274) :=
  labelled_rule g274 g275 g26 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg275) (by exact @boundg26) (by decide) (by decide)

theorem boundg274 : Universal (edge g274) 14 :=
  by_window ([g274p0, g274p2] : List (Rule (edge g274))).get 14 7 0 (by decide) (by decide)

def g255p6 : Rule (edge g255) :=
  labelled_rule g255 g274 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg274) (by exact @boundg9) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 18 :=
  by_window ([g255p0, g255p3, g255p6] : List (Rule (edge g255))).get 18 9 0 (by decide) (by decide)

def g252p3 : Rule (edge g252) :=
  labelled_rule g252 g255 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg255) (by exact @boundg4) (by decide) (by decide)

def g276 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,0), (7,8), (9,7), (9,10)]

def g276p0 : Rule (edge g276) :=
  labelled_rule g276 g253 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg253) (by exact @boundg4) (by decide) (by decide)

def g276p2 : Rule (edge g276) :=
  labelled_rule g276 g275 g23 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg275) (by exact @boundg23) (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 14 :=
  by_window ([g276p0, g276p2] : List (Rule (edge g276))).get 14 7 0 (by decide) (by decide)

def g252p7 : Rule (edge g252) :=
  labelled_rule g252 g276 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg276) (by exact @boundg9) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 20 :=
  by_window ([g252p0, g252p3, g252p7] : List (Rule (edge g252))).get 20 10 0 (by decide) (by decide)

def g250p3 : Rule (edge g250) :=
  labelled_rule g250 g252 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg252) (by exact @boundg4) (by decide) (by decide)

def g277 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,0), (8,9), (10,8), (10,11)]

def g277p0 : Rule (edge g277) :=
  labelled_rule g277 g251 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg251) (by exact @boundg4) (by decide) (by decide)

def g277p2 : Rule (edge g277) :=
  labelled_rule g277 g275 g223 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 5 (by exact @boundg275) (by exact @boundg223) (by decide) (by decide)

theorem boundg277 : Universal (edge g277) 16 :=
  by_window ([g277p0, g277p2] : List (Rule (edge g277))).get 16 7 0 (by decide) (by decide)

def g250p8 : Rule (edge g250) :=
  labelled_rule g250 g277 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg277) (by exact @boundg9) (by decide) (by decide)

theorem boundg250 : Universal (edge g250) 22 :=
  by_window ([g250p0, g250p3, g250p8] : List (Rule (edge g250))).get 22 11 0 (by decide) (by decide)

def g249p12 : Rule (edge g249) :=
  labelled_rule g249 g250 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg250) (by exact @boundg4) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 24 :=
  by_window ([g249p0, g249p8, g249p12] : List (Rule (edge g249))).get 24 12 0 (by decide) (by decide)

def g244p9 : Rule (edge g244) :=
  labelled_rule g244 g249 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg249) (by exact @boundg4) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 27 :=
  by_window ([g244p0, g244p8, g244p9] : List (Rule (edge g244))).get 27 12 0 (by decide) (by decide)

def g243p16 : Rule (edge g243) :=
  labelled_rule g243 g244 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inr (.inr ()), .inl 16]).get
    27 0 (by exact @boundg244) (by exact @boundg4) (by decide) (by decide)

theorem proofr6s1 : Universal (edge g243) 32 :=
  by_window ([g243p2, g243p16] : List (Rule (edge g243))).get 32 16 0 (by decide) (by decide)

theorem fixed6s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g76) 0 2 true) 32 :=
  SingleCatalog.placed _ g243 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr6s1) (by decide)

def cell6s0 : ShortWindow.Cell := ⟨6,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 8 false (edge ForkSavingsGroup0.g76) 0
    ForkSavingsGroup0.site006Labels ForkSavingsGroup0.site006Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed6s1)⟩

def g278 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g278p2 : Rule (edge g278) :=
  labelled_rule g278 g223 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 16 (by exact @boundg223) (by exact @boundg127) (by decide) (by decide)

def g279 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15)]

def g280 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g281 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg281 : Universal (edge g281) 11 :=
  LeafCertificates.relabel g281 g226 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg226) (by decide)

theorem boundg280 : Universal (edge g280) 13 :=
  combine_pieces g280 g281 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg281) (by exact @boundg31) (by decide) (by decide)

def g279p0 : Rule (edge g279) :=
  labelled_rule g279 g133 g280 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg133) (by exact @boundg280) (by decide) (by decide)

def g282 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g283 : Edges 12 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g283p0 : Rule (edge g283) :=
  labelled_rule g283 g4 g280 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg280) (by decide) (by decide)

def g283p2 : Rule (edge g283) :=
  labelled_rule g283 g223 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg223) (by exact @boundg129) (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 18 :=
  by_window ([g283p0, g283p2] : List (Rule (edge g283))).get 18 0 8 (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 18 :=
  combine_pieces g282 g283 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @boundg283) (by exact @boundg9) (by decide) (by decide)

def g279p12 : Rule (edge g279) :=
  labelled_rule g279 g13 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1]).get
    2 18 (by exact @boundg13) (by exact @boundg282) (by decide) (by decide)

def g284 : Edges 16 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (15,14)]

def g285 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (6,8), (6,9)]

def g286 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg286 : Universal (edge g286) 9 :=
  LeafCertificates.relabel g286 g254 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg254) (by decide)

theorem boundg285 : Universal (edge g285) 12 :=
  combine_pieces g285 g286 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg286) (by exact @boundg31) (by decide) (by decide)

def g284p0 : Rule (edge g284) :=
  labelled_rule g284 g133 g285 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 12 (by exact @boundg133) (by exact @boundg285) (by decide) (by decide)

def g287 : Edges 13 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g288 : Edges 11 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g288p0 : Rule (edge g288) :=
  labelled_rule g288 g4 g285 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg285) (by decide) (by decide)

def g288p2 : Rule (edge g288) :=
  labelled_rule g288 g23 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg23) (by exact @boundg129) (by decide) (by decide)

theorem boundg288 : Universal (edge g288) 16 :=
  by_window ([g288p0, g288p2] : List (Rule (edge g288))).get 16 0 8 (by decide) (by decide)

theorem boundg287 : Universal (edge g287) 16 :=
  combine_pieces g287 g288 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    16 2 (by exact @boundg288) (by exact @boundg9) (by decide) (by decide)

def g284p11 : Rule (edge g284) :=
  labelled_rule g284 g13 g287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 16 (by exact @boundg13) (by exact @boundg287) (by decide) (by decide)

def g289 : Edges 15 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (14,13)]

def g290 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8)]

theorem boundg290 : Universal (edge g290) 11 :=
  LeafCertificates.relabel g290 PendantCases.g403 ([8, 4, 5, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg403) (by decide)

def g289p0 : Rule (edge g289) :=
  labelled_rule g289 g133 g290 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 11 (by exact @boundg133) (by exact @boundg290) (by decide) (by decide)

def g291 : Edges 14 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,9), (13,12)]

def g292 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (5,7), (5,8)]

def g293 : Edges 9 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (5,7), (5,8)]

def g294 : Edges 5 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg294 : Universal (edge g294) 5 :=
  LeafCertificates.relabel g294 g272 ([4, 3, 1, 0, 2]).get true (by decide) (by decide) (by exact @boundg272) (by decide)

def g293p5 : Rule (edge g293) :=
  labelled_rule g293 g294 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 3 (by exact @boundg294) (by exact @boundg26) (by decide) (by decide)

def g295 : Edges 8 := [(0,4), (2,1), (3,1), (4,5), (4,6), (4,7)]

theorem boundg295 : Universal (edge g295) 9 :=
  LeafCertificates.relabel g295 g117 ([4, 6, 5, 7, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg117) (by decide)

def g293p1 : Rule (edge g293) :=
  labelled_rule g293 g295 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg295) (by exact @boundg4) (by decide) (by decide)

theorem boundg293 : Universal (edge g293) 12 :=
  by_window ([g293p5, g293p1] : List (Rule (edge g293))).get 12 5 0 (by decide) (by decide)

theorem boundg292 : Universal (edge g292) 12 :=
  combine_pieces g292 g293 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg293) (by exact @boundg9) (by decide) (by decide)

def g291p9 : Rule (edge g291) :=
  labelled_rule g291 g13 g292 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 12 (by exact @boundg13) (by exact @boundg292) (by decide) (by decide)

def g296 : Edges 8 := [(1,0), (2,1), (3,1), (4,5), (4,6), (4,7)]

theorem boundg296 : Universal (edge g296) 9 :=
  LeafCertificates.relabel g296 PendantCorners61.g45 ([5, 4, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PendantCorners61.boundg45) (by decide)

def g291p0 : Rule (edge g291) :=
  labelled_rule g291 g133 g296 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 9 (by exact @boundg133) (by exact @boundg296) (by decide) (by decide)

def g297 : Edges 13 := [(0,1), (0,4), (2,1), (3,2), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,8), (12,11)]

def g298 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (4,5), (4,6), (4,7)]

def g299 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (4,6), (4,7)]

def g300 : Edges 7 := [(0,3), (2,1), (3,4), (3,5), (3,6)]

theorem boundg300 : Universal (edge g300) 7 :=
  LeafCertificates.relabel g300 g123 ([4, 6, 5, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg123) (by decide)

def g299p1 : Rule (edge g299) :=
  labelled_rule g299 g300 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg300) (by exact @boundg4) (by decide) (by decide)

def g301 : Edges 4 := [(0,1), (2,1), (3,2)]

theorem boundg301 : Universal (edge g301) 4 :=
  LeafCertificates.relabel g301 g236 ([3, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg236) (by decide)

def g299p4 : Rule (edge g299) :=
  labelled_rule g299 g301 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @boundg301) (by exact @boundg26) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 10 :=
  by_window ([g299p1, g299p4] : List (Rule (edge g299))).get 10 4 0 (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 10 :=
  combine_pieces g298 g299 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg299) (by exact @boundg9) (by decide) (by decide)

def g297p8 : Rule (edge g297) :=
  labelled_rule g297 g13 g298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 10 (by exact @boundg13) (by exact @boundg298) (by decide) (by decide)

def g302 : Edges 7 := [(1,0), (2,1), (3,4), (3,5), (3,6)]

theorem boundg302 : Universal (edge g302) 7 :=
  LeafCertificates.relabel g302 PortPilot.g53 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg53) (by decide)

def g297p0 : Rule (edge g297) :=
  labelled_rule g297 g133 g302 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 7 (by exact @boundg133) (by exact @boundg302) (by decide) (by decide)

def g297p2 : Rule (edge g297) :=
  labelled_rule g297 g2 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 14 (by exact @boundg2) (by exact @boundg132) (by decide) (by decide)

theorem boundg297 : Universal (edge g297) 16 :=
  by_window ([g297p8, g297p0, g297p2] : List (Rule (edge g297))).get 16 1 7 (by decide) (by decide)

def g291p3 : Rule (edge g291) :=
  labelled_rule g291 g4 g297 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg297) (by decide) (by decide)

theorem boundg291 : Universal (edge g291) 18 :=
  by_window ([g291p9, g291p0, g291p3] : List (Rule (edge g291))).get 18 0 9 (by decide) (by decide)

def g289p3 : Rule (edge g289) :=
  labelled_rule g289 g4 g291 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg4) (by exact @boundg291) (by decide) (by decide)

def g289p2 : Rule (edge g289) :=
  labelled_rule g289 g26 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 14 (by exact @boundg26) (by exact @boundg132) (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 22 :=
  by_window ([g289p0, g289p3, g289p2] : List (Rule (edge g289))).get 22 0 11 (by decide) (by decide)

def g284p3 : Rule (edge g284) :=
  labelled_rule g284 g4 g289 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg4) (by exact @boundg289) (by decide) (by decide)

theorem boundg284 : Universal (edge g284) 24 :=
  by_window ([g284p0, g284p11, g284p3] : List (Rule (edge g284))).get 24 0 12 (by decide) (by decide)

def g279p3 : Rule (edge g279) :=
  labelled_rule g279 g4 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg284) (by decide) (by decide)

theorem boundg279 : Universal (edge g279) 26 :=
  by_window ([g279p0, g279p12, g279p3] : List (Rule (edge g279))).get 26 0 13 (by decide) (by decide)

def g278p16 : Rule (edge g278) :=
  labelled_rule g278 g4 g279 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inr ()), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg279) (by decide) (by decide)

theorem proofr7s0 : Universal (edge g278) 32 :=
  by_window ([g278p2, g278p16] : List (Rule (edge g278))).get 32 0 16 (by decide) (by decide)

theorem fixed7s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g84) 0 2 false) 32 :=
  SingleCatalog.placed _ g278 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr7s0) (by decide)

def cell7s0 : ShortWindow.Cell := ⟨7,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 12 true (edge ForkSavingsGroup0.g84) 0
    ForkSavingsGroup0.site007Labels ForkSavingsGroup0.site007Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed7s0)⟩

def g303 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g303p0 : Rule (edge g303) :=
  labelled_rule g303 g81 g280 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg81) (by exact @boundg280) (by decide) (by decide)

def g304 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14)]

def g305 : Edges 15 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14)]

def g305p0 : Rule (edge g305) :=
  labelled_rule g305 g12 g280 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg12) (by exact @boundg280) (by decide) (by decide)

def g305p12 : Rule (edge g305) :=
  labelled_rule g305 g4 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg4) (by exact @boundg282) (by decide) (by decide)

def g305p2 : Rule (edge g305) :=
  labelled_rule g305 g223 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 12 (by exact @boundg223) (by exact @boundg131) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 24 :=
  by_window ([g305p0, g305p12, g305p2] : List (Rule (edge g305))).get 24 0 12 (by decide) (by decide)

theorem boundg304 : Universal (edge g304) 24 :=
  combine_pieces g304 g305 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr 0, .inr 1]).get
    24 2 (by exact @boundg305) (by exact @boundg9) (by decide) (by decide)

def g303p15 : Rule (edge g303) :=
  labelled_rule g303 g4 g304 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg304) (by decide) (by decide)

theorem proofr7s1 : Universal (edge g303) 32 :=
  by_window ([g303p0, g303p15] : List (Rule (edge g303))).get 32 0 13 (by decide) (by decide)

theorem fixed7s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g84) 0 2 true) 32 :=
  SingleCatalog.placed _ g303 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr7s1) (by decide)

def cell7s1 : ShortWindow.Cell := ⟨7,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 12 true (edge ForkSavingsGroup0.g84) 0
    ForkSavingsGroup0.site007Labels ForkSavingsGroup0.site007Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed7s1)⟩

def g306 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g307 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

theorem boundg307 : Universal (edge g307) 13 :=
  combine_pieces g307 g281 g206 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg281) (by exact @boundg206) (by decide) (by decide)

def g306p0 : Rule (edge g306) :=
  labelled_rule g306 g45 g307 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg45) (by exact @boundg307) (by decide) (by decide)

def g308 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g309 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7)]

theorem boundg309 : Universal (edge g309) 11 :=
  combine_pieces g309 g281 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg281) (by exact @boundg7) (by decide) (by decide)

def g308p0 : Rule (edge g308) :=
  labelled_rule g308 g45 g309 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg45) (by exact @boundg309) (by decide) (by decide)

def g310 : Edges 13 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8)]

def g311 : Edges 11 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8)]

def g311p0 : Rule (edge g311) :=
  labelled_rule g311 g4 g309 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg309) (by decide) (by decide)

def g312 : Edges 5 := [(0,1), (0,2), (3,2), (4,2)]

theorem boundg312 : Universal (edge g312) 8 :=
  LeafCertificates.relabel g312 PortBatch.g33 ([2, 3, 1, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g311p2 : Rule (edge g311) :=
  labelled_rule g311 g223 g312 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 8 (by exact @boundg223) (by exact @boundg312) (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 16 :=
  by_window ([g311p0, g311p2] : List (Rule (edge g311))).get 16 0 8 (by decide) (by decide)

theorem boundg310 : Universal (edge g310) 16 :=
  combine_pieces g310 g311 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    16 2 (by exact @boundg311) (by exact @boundg9) (by decide) (by decide)

def g308p11 : Rule (edge g308) :=
  labelled_rule g308 g7 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg7) (by exact @boundg310) (by decide) (by decide)

def g313 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14)]

def g313p0 : Rule (edge g313) :=
  labelled_rule g313 g133 g309 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 11 (by exact @boundg133) (by exact @boundg309) (by decide) (by decide)

def g313p11 : Rule (edge g313) :=
  labelled_rule g313 g13 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 16 (by exact @boundg13) (by exact @boundg310) (by decide) (by decide)

def g314 : Edges 15 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,0), (10,11), (10,12), (13,10), (14,13)]

def g315 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,1), (7,6), (8,6)]

theorem boundg315 : Universal (edge g315) 10 :=
  combine_pieces g315 g286 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @boundg286) (by exact @boundg7) (by decide) (by decide)

def g314p0 : Rule (edge g314) :=
  labelled_rule g314 g133 g315 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 10 (by exact @boundg133) (by exact @boundg315) (by decide) (by decide)

def g316 : Edges 10 := [(0,1), (0,2), (3,2), (4,2), (5,0), (5,6), (5,7), (8,5), (9,8)]

def g317 : Edges 9 := [(0,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g318 : Edges 7 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5)]

theorem boundg318 : Universal (edge g318) 9 :=
  LeafCertificates.relabel g318 g15 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg15) (by decide)

theorem boundg317 : Universal (edge g317) 9 :=
  combine_pieces g317 g318 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg318) (by exact @boundg9) (by decide) (by decide)

def g316p2 : Rule (edge g316) :=
  labelled_rule g316 g317 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg317) (by exact @boundg4) (by decide) (by decide)

def g319 : Edges 4 := [(2,1), (3,1)]

theorem boundg319 : Universal (edge g319) 4 :=
  LeafCertificates.relabel g319 g269 ([3, 1, 0, 2]).get true (by decide) (by decide) (by exact @boundg269) (by decide)

def g316p0 : Rule (edge g316) :=
  labelled_rule g316 g133 g319 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg133) (by exact @boundg319) (by decide) (by decide)

theorem boundg316 : Universal (edge g316) 13 :=
  by_window ([g316p2, g316p0] : List (Rule (edge g316))).get 13 6 0 (by decide) (by decide)

def g314p2 : Rule (edge g314) :=
  labelled_rule g314 g23 g316 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 13 (by exact @boundg23) (by exact @boundg316) (by decide) (by decide)

def g320 : Edges 14 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,0), (9,10), (9,11), (12,9), (13,12)]

def g321 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (7,6)]

theorem boundg321 : Universal (edge g321) 9 :=
  combine_pieces g321 g286 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg286) (by exact @boundg13) (by decide) (by decide)

def g320p0 : Rule (edge g320) :=
  labelled_rule g320 g133 g321 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 9 (by exact @boundg133) (by exact @boundg321) (by decide) (by decide)

def g322 : Edges 11 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7)]

def g323 : Edges 9 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7)]

def g324 : Edges 4 := [(0,1), (0,2), (3,2)]

theorem boundg324 : Universal (edge g324) 4 :=
  LeafCertificates.relabel g324 g158 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg158) (by decide)

def g323p2 : Rule (edge g323) :=
  labelled_rule g323 g23 g324 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg23) (by exact @boundg324) (by decide) (by decide)

def g323p0 : Rule (edge g323) :=
  labelled_rule g323 g4 g321 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg4) (by exact @boundg321) (by decide) (by decide)

theorem boundg323 : Universal (edge g323) 13 :=
  by_window ([g323p2, g323p0] : List (Rule (edge g323))).get 13 0 4 (by decide) (by decide)

theorem boundg322 : Universal (edge g322) 13 :=
  combine_pieces g322 g323 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    13 2 (by exact @boundg323) (by exact @boundg9) (by decide) (by decide)

def g320p9 : Rule (edge g320) :=
  labelled_rule g320 g13 g322 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg13) (by exact @boundg322) (by decide) (by decide)

def g325 : Edges 13 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,0), (8,9), (8,10), (11,8), (12,11)]

def g326 : Edges 10 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6)]

def g327 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6)]

def g328 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (6,5)]

theorem boundg328 : Universal (edge g328) 7 :=
  LeafCertificates.relabel g328 g300 ([0, 3, 4, 5, 6, 2, 1]).get true (by decide) (by decide) (by exact @boundg300) (by decide)

def g327p0 : Rule (edge g327) :=
  labelled_rule g327 g4 g328 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg328) (by decide) (by decide)

def g327p2 : Rule (edge g327) :=
  labelled_rule g327 g26 g324 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg26) (by exact @boundg324) (by decide) (by decide)

theorem boundg327 : Universal (edge g327) 10 :=
  by_window ([g327p0, g327p2] : List (Rule (edge g327))).get 10 0 4 (by decide) (by decide)

theorem boundg326 : Universal (edge g326) 10 :=
  combine_pieces g326 g327 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg327) (by exact @boundg9) (by decide) (by decide)

def g325p8 : Rule (edge g325) :=
  labelled_rule g325 g13 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 10 (by exact @boundg13) (by exact @boundg326) (by decide) (by decide)

def g325p0 : Rule (edge g325) :=
  labelled_rule g325 g133 g328 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 7 (by exact @boundg133) (by exact @boundg328) (by decide) (by decide)

def g329 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,0), (8,9), (8,10)]

def g329p8 : Rule (edge g329) :=
  labelled_rule g329 g4 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg4) (by exact @boundg326) (by decide) (by decide)

def g329p0 : Rule (edge g329) :=
  labelled_rule g329 g12 g328 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg12) (by exact @boundg328) (by decide) (by decide)

theorem boundg329 : Universal (edge g329) 14 :=
  by_window ([g329p8, g329p0] : List (Rule (edge g329))).get 14 0 7 (by decide) (by decide)

def g325p11 : Rule (edge g325) :=
  labelled_rule g325 g2 g329 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0]).get
    1 14 (by exact @boundg2) (by exact @boundg329) (by decide) (by decide)

theorem boundg325 : Universal (edge g325) 16 :=
  by_window ([g325p8, g325p0, g325p11] : List (Rule (edge g325))).get 16 1 7 (by decide) (by decide)

def g320p3 : Rule (edge g320) :=
  labelled_rule g320 g4 g325 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg325) (by decide) (by decide)

def g330 : Edges 9 := [(0,1), (0,2), (3,2), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g331 : Edges 6 := [(0,1), (0,2), (3,2)]

theorem boundg331 : Universal (edge g331) 6 :=
  LeafCertificates.relabel g331 PortBatch.g15 ([0, 1, 2, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g330p4 : Rule (edge g330) :=
  labelled_rule g330 g13 g331 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg13) (by exact @boundg331) (by decide) (by decide)

def g332 : Edges 8 := [(0,1), (0,2), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g333 : Edges 5 := [(0,1), (0,2)]

theorem boundg333 : Universal (edge g333) 5 :=
  LeafCertificates.relabel g333 g8 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg8) (by decide)

def g332p3 : Rule (edge g332) :=
  labelled_rule g332 g13 g333 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg333) (by decide) (by decide)

def g332p6 : Rule (edge g332) :=
  labelled_rule g332 g2 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg81) (by decide) (by decide)

def g334 : Edges 7 := [(0,1), (0,2), (3,0), (3,4), (3,5), (6,3)]

theorem boundg334 : Universal (edge g334) 9 :=
  LeafCertificates.relabel g334 PendantCorners59.g37 ([0, 5, 6, 1, 3, 4, 2]).get true (by decide) (by decide) (by exact @PendantCorners59.boundg37) (by decide)

def g332p7 : Rule (edge g332) :=
  labelled_rule g332 g4 g334 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg4) (by exact @boundg334) (by decide) (by decide)

theorem boundg332 : Universal (edge g332) 10 :=
  by_window ([g332p3, g332p6, g332p7] : List (Rule (edge g332))).get 10 0 5 (by decide) (by decide)

def g330p3 : Rule (edge g330) :=
  labelled_rule g330 g4 g332 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg332) (by decide) (by decide)

theorem boundg330 : Universal (edge g330) 12 :=
  by_window ([g330p4, g330p3] : List (Rule (edge g330))).get 12 0 6 (by decide) (by decide)

def g320p2 : Rule (edge g320) :=
  labelled_rule g320 g23 g330 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg23) (by exact @boundg330) (by decide) (by decide)

theorem boundg320 : Universal (edge g320) 18 :=
  by_window ([g320p0, g320p9, g320p3, g320p2] : List (Rule (edge g320))).get 18 0 9 (by decide) (by decide)

def g314p8 : Rule (edge g314) :=
  labelled_rule g314 g4 g320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg4) (by exact @boundg320) (by decide) (by decide)

def g335 : Edges 12 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7)]

def g336 : Edges 10 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7)]

def g336p0 : Rule (edge g336) :=
  labelled_rule g336 g4 g315 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg315) (by decide) (by decide)

def g336p2 : Rule (edge g336) :=
  labelled_rule g336 g23 g312 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 8 (by exact @boundg23) (by exact @boundg312) (by decide) (by decide)

theorem boundg336 : Universal (edge g336) 16 :=
  by_window ([g336p0, g336p2] : List (Rule (edge g336))).get 16 0 8 (by decide) (by decide)

theorem boundg335 : Universal (edge g335) 16 :=
  combine_pieces g335 g336 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    16 2 (by exact @boundg336) (by exact @boundg9) (by decide) (by decide)

def g314p10 : Rule (edge g314) :=
  labelled_rule g314 g13 g335 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1]).get
    2 16 (by exact @boundg13) (by exact @boundg335) (by decide) (by decide)

theorem boundg314 : Universal (edge g314) 20 :=
  by_window ([g314p0, g314p2, g314p8, g314p10] : List (Rule (edge g314))).get 20 0 10 (by decide) (by decide)

def g313p3 : Rule (edge g313) :=
  labelled_rule g313 g4 g314 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg314) (by decide) (by decide)

theorem boundg313 : Universal (edge g313) 22 :=
  by_window ([g313p0, g313p11, g313p3] : List (Rule (edge g313))).get 22 0 11 (by decide) (by decide)

def g308p15 : Rule (edge g308) :=
  labelled_rule g308 g4 g313 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg313) (by decide) (by decide)

theorem boundg308 : Universal (edge g308) 26 :=
  by_window ([g308p0, g308p11, g308p15] : List (Rule (edge g308))).get 26 0 11 (by decide) (by decide)

def g306p9 : Rule (edge g306) :=
  labelled_rule g306 g4 g308 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg308) (by decide) (by decide)

def g337 : Edges 12 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g338 : Edges 11 := [(0,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g339 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg339 : Universal (edge g339) 11 :=
  LeafCertificates.relabel g339 g20 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg338 : Universal (edge g338) 11 :=
  combine_pieces g338 g339 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg339) (by exact @boundg26) (by decide) (by decide)

def g337p2 : Rule (edge g337) :=
  labelled_rule g337 g338 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg338) (by exact @boundg4) (by decide) (by decide)

def g340 : Edges 5 := [(2,1), (3,1), (4,1)]

theorem boundg340 : Universal (edge g340) 6 :=
  LeafCertificates.relabel g340 g130 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg130) (by decide)

def g337p0 : Rule (edge g337) :=
  labelled_rule g337 g45 g340 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg45) (by exact @boundg340) (by decide) (by decide)

theorem boundg337 : Universal (edge g337) 17 :=
  by_window ([g337p2, g337p0] : List (Rule (edge g337))).get 17 8 0 (by decide) (by decide)

def g306p2 : Rule (edge g306) :=
  labelled_rule g306 g223 g337 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 17 (by exact @boundg223) (by exact @boundg337) (by decide) (by decide)

theorem proofr8s0 : Universal (edge g306) 32 :=
  by_window ([g306p0, g306p9, g306p2] : List (Rule (edge g306))).get 32 0 13 (by decide) (by decide)

theorem fixed8s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g91) 0 2 false) 32 :=
  SingleCatalog.placed _ g306 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr8s0) (by decide)

def cell8s0 : ShortWindow.Cell := ⟨8,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g90) 12 true (edge ForkSavingsGroup0.g91) 0
    ForkSavingsGroup0.site008Labels ForkSavingsGroup0.site008Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed8s0)⟩

def g341 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g341p0 : Rule (edge g341) :=
  labelled_rule g341 g81 g307 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg81) (by exact @boundg307) (by decide) (by decide)

def g342 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g342p0 : Rule (edge g342) :=
  labelled_rule g342 g81 g309 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg81) (by exact @boundg309) (by decide) (by decide)

def g342p11 : Rule (edge g342) :=
  labelled_rule g342 g12 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg12) (by exact @boundg310) (by decide) (by decide)

def g343 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0), (11,12), (11,13)]

def g344 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0), (11,12), (11,13)]

def g344p0 : Rule (edge g344) :=
  labelled_rule g344 g12 g309 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg12) (by exact @boundg309) (by decide) (by decide)

def g344p11 : Rule (edge g344) :=
  labelled_rule g344 g4 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg310) (by decide) (by decide)

theorem boundg344 : Universal (edge g344) 22 :=
  by_window ([g344p0, g344p11] : List (Rule (edge g344))).get 22 0 11 (by decide) (by decide)

theorem boundg343 : Universal (edge g343) 22 :=
  combine_pieces g343 g344 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    22 2 (by exact @boundg344) (by exact @boundg9) (by decide) (by decide)

def g342p14 : Rule (edge g342) :=
  labelled_rule g342 g4 g343 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg343) (by decide) (by decide)

theorem boundg342 : Universal (edge g342) 26 :=
  by_window ([g342p0, g342p11, g342p14] : List (Rule (edge g342))).get 26 0 11 (by decide) (by decide)

def g341p9 : Rule (edge g341) :=
  labelled_rule g341 g4 g342 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg342) (by decide) (by decide)

def g345 : Edges 12 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g346 : Edges 11 := [(0,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g347 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g348 : Edges 7 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg348 : Universal (edge g348) 7 :=
  LeafCertificates.relabel g348 PortBatch.g502 ([1, 2, 0, 3, 6, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

def g347p5 : Rule (edge g347) :=
  labelled_rule g347 g4 g348 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg348) (by decide) (by decide)

def g349 : Edges 4 := [(0,1)]

theorem boundg349 : Universal (edge g349) 4 :=
  LeafCertificates.relabel g349 g16 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg16) (by decide)

def g347p2 : Rule (edge g347) :=
  labelled_rule g347 g12 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg12) (by exact @boundg349) (by decide) (by decide)

theorem boundg347 : Universal (edge g347) 11 :=
  by_window ([g347p5, g347p2] : List (Rule (edge g347))).get 11 0 4 (by decide) (by decide)

theorem boundg346 : Universal (edge g346) 11 :=
  combine_pieces g346 g347 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg347) (by exact @boundg26) (by decide) (by decide)

def g345p2 : Rule (edge g345) :=
  labelled_rule g345 g346 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg346) (by exact @boundg4) (by decide) (by decide)

def g345p0 : Rule (edge g345) :=
  labelled_rule g345 g81 g340 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg81) (by exact @boundg340) (by decide) (by decide)

theorem boundg345 : Universal (edge g345) 17 :=
  by_window ([g345p2, g345p0] : List (Rule (edge g345))).get 17 8 0 (by decide) (by decide)

def g341p2 : Rule (edge g341) :=
  labelled_rule g341 g223 g345 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 17 (by exact @boundg223) (by exact @boundg345) (by decide) (by decide)

theorem proofr8s1 : Universal (edge g341) 32 :=
  by_window ([g341p0, g341p9, g341p2] : List (Rule (edge g341))).get 32 0 13 (by decide) (by decide)

theorem fixed8s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g91) 0 2 true) 32 :=
  SingleCatalog.placed _ g341 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr8s1) (by decide)

def cell8s1 : ShortWindow.Cell := ⟨8,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g90) 12 true (edge ForkSavingsGroup0.g91) 0
    ForkSavingsGroup0.site008Labels ForkSavingsGroup0.site008Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed8s1)⟩

def g350 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g351 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (10,0), (10,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle7grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g351) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g351) middle7grade 32 10 17 {15}
    [(12,15,false,0), (1,12,false,0), (13,12,false,0), (0,1,true,0), (2,1,true,0), (6,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (11,10,true,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g351) (edge g2) middle7grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g352 : Edges 17 := [(0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g353 : Edges 13 := [(0,5), (1,2), (1,3), (1,4), (6,5), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g354 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg354 : Universal (edge g354) 10 :=
  combine_pieces g354 g45 g153 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg45) (by exact @boundg153) (by decide) (by decide)

theorem boundg353 : Universal (edge g353) 14 :=
  combine_pieces g353 g31 g354 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg31) (by exact @boundg354) (by decide) (by decide)

theorem boundg352 : Universal (edge g352) 18 :=
  combine_pieces g352 g31 g353 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg31) (by exact @boundg353) (by decide) (by decide)

def g350p1 : Rule (edge g350) :=
  labelled_rule g350 g352 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg352) (by exact @boundg4) (by decide) (by decide)

def g355 : Edges 17 := [(0,1), (0,9), (5,1), (5,6), (5,7), (5,8), (10,9), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g356 : Edges 14 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle8grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g356) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g356) middle8grade 24 10 13 {8}
    [(1,8,true,0), (11,8,false,0), (0,1,false,0), (2,1,false,0), (12,11,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,false,0), (13,11,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g356) (edge g2) middle8grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g356p1 : Rule (edge g356) :=
  labelled_rule g356 g353 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg353) (by exact @boundg4) (by decide) (by decide)

def g357 : Edges 13 := [(0,1), (0,5), (6,5), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g358 : Edges 10 := [(0,1), (0,2), (3,2), (4,1), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g359 : Edges 9 := [(2,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g360 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg360 : Universal (edge g360) 10 :=
  LeafCertificates.relabel g360 g106 ([3, 2, 4, 5, 0, 1, 6]).get false (by decide) (by decide) (by exact @boundg106) (by decide)

theorem boundg359 : Universal (edge g359) 10 :=
  combine_pieces g359 g360 g13 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg360) (by exact @boundg13) (by decide) (by decide)

def g358p0 : Rule (edge g358) :=
  labelled_rule g358 g4 g359 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg359) (by decide) (by decide)

def g358p4 : Rule (edge g358) :=
  labelled_rule g358 g7 g331 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg331) (by decide) (by decide)

theorem boundg358 : Universal (edge g358) 14 :=
  by_window ([g358p0, g358p4] : List (Rule (edge g358))).get 14 0 6 (by decide) (by decide)

theorem boundg357 : Universal (edge g357) 14 :=
  combine_pieces g357 g358 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg358) (by exact @boundg26) (by decide) (by decide)

def g356p2 : Rule (edge g356) :=
  labelled_rule g356 g4 g357 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg357) (by decide) (by decide)

theorem boundg356 : Universal (edge g356) 24 :=
  ScoreSeed.by_scores ([g356p1, g356p2] : List (Rule (edge g356))).get 24 10 13 (by decide) middle8

theorem boundg355 : Universal (edge g355) 24 :=
  combine_pieces g355 g356 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @boundg356) (by exact @boundg26) (by decide) (by decide)

def g350p2 : Rule (edge g350) :=
  labelled_rule g350 g4 g355 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg355) (by decide) (by decide)

def g361 : Edges 14 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10)]

def g362 : Edges 12 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10)]

def g363 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7)]

theorem boundg363 : Universal (edge g363) 10 :=
  LeafCertificates.relabel g363 PortBatch.g541 ([1, 0, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g362) :=
  PortOrder.labelled g362 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g4 g13 g363 g4) (PortOrder.four_bounds g4 g13 g363 g4 (by exact @boundg4) (by exact @boundg13) (by exact @boundg363) (by exact @boundg4))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g362.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g13 g363 g4) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg362 : Universal (edge g362) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g362))).get ([a0] : List (PortOrder.Rule (edge g362))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg361 : Universal (edge g361) 22 :=
  combine_pieces g361 g362 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg362) (by exact @boundg9) (by decide) (by decide)

def g350p12 : Rule (edge g350) :=
  labelled_rule g350 g7 g361 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg7) (by exact @boundg361) (by decide) (by decide)

theorem proofr9s0 : Universal (edge g350) 32 :=
  ScoreSeed.by_scores ([g350p1, g350p2, g350p12] : List (Rule (edge g350))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g350) (E:=edge g351) (by decide) middle7 (by decide))

theorem fixed9s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g96) 1 2 false) 32 :=
  SingleCatalog.placed _ g350 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr9s0) (by decide)

def cell9s0 : ShortWindow.Cell := ⟨9,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g95) 10 true (edge ForkSavingsGroup0.g96) 1
    ForkSavingsGroup0.site009Labels ForkSavingsGroup0.site009Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed9s0)⟩

def g364 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g365 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg364at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg364at32mid : PortOrder.Middle (edge g365) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g365) targetg364at32grade 32 12 17 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (15,12,true,0), (11,10,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g365) (edge g2) targetg364at32grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g366 : Edges 17 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g367 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg367 : Universal (edge g367) 14 :=
  combine_pieces g367 g206 g354 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg206) (by exact @boundg354) (by decide) (by decide)

theorem boundg366 : Universal (edge g366) 18 :=
  combine_pieces g366 g31 g367 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg31) (by exact @boundg367) (by decide) (by decide)

def g364p1 : Rule (edge g364) :=
  labelled_rule g364 g366 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg366) (by exact @boundg4) (by decide) (by decide)

def g368 : Edges 17 := [(0,1), (0,9), (5,1), (6,5), (7,5), (8,5), (10,9), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g369 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g369p8 : Rule (edge g369) :=
  labelled_rule g369 g7 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg7) (by exact @boundg326) (by decide) (by decide)

def g370 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g371 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g372 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg372 : Universal (edge g372) 7 :=
  LeafCertificates.relabel g372 g38 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

def g371p5 : Rule (edge g371) :=
  labelled_rule g371 g7 g372 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg372) (by decide) (by decide)

def g373 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g374 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg374 : Universal (edge g374) 6 :=
  LeafCertificates.relabel g374 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g373p4 : Rule (edge g373) :=
  labelled_rule g373 g7 g374 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg374) (by decide) (by decide)

def g373p1 : Rule (edge g373) :=
  labelled_rule g373 g9 g360 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg9) (by exact @boundg360) (by decide) (by decide)

def g375 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g375p4 : Rule (edge g375) :=
  labelled_rule g375 g13 g374 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg13) (by exact @boundg374) (by decide) (by decide)

def g376 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g377 : Edges 5 := [(1,0), (2,1)]

theorem boundg377 : Universal (edge g377) 5 :=
  LeafCertificates.relabel g377 PortBatch.g393 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g376p3 : Rule (edge g376) :=
  labelled_rule g376 g13 g377 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg377) (by decide) (by decide)

def g378 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg378 : Universal (edge g378) 8 :=
  LeafCertificates.relabel g378 g108 ([3, 2, 4, 5, 0, 1]).get false (by decide) (by decide) (by exact @boundg108) (by decide)

def g376p1 : Rule (edge g376) :=
  labelled_rule g376 g2 g378 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg2) (by exact @boundg378) (by decide) (by decide)

def g379 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg379 : Universal (edge g379) 9 :=
  LeafCertificates.relabel g379 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g376p7 : Rule (edge g376) :=
  labelled_rule g376 g4 g379 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg4) (by exact @boundg379) (by decide) (by decide)

theorem boundg376 : Universal (edge g376) 10 :=
  by_window ([g376p3, g376p1, g376p7] : List (Rule (edge g376))).get 10 0 5 (by decide) (by decide)

def g375p2 : Rule (edge g375) :=
  labelled_rule g375 g4 g376 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg376) (by decide) (by decide)

theorem boundg375 : Universal (edge g375) 12 :=
  by_window ([g375p4, g375p2] : List (Rule (edge g375))).get 12 0 6 (by decide) (by decide)

def g373p8 : Rule (edge g373) :=
  labelled_rule g373 g4 g375 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg375) (by decide) (by decide)

theorem boundg373 : Universal (edge g373) 14 :=
  by_window ([g373p4, g373p1, g373p8] : List (Rule (edge g373))).get 14 0 6 (by decide) (by decide)

def g371p2 : Rule (edge g371) :=
  labelled_rule g371 g4 g373 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg373) (by decide) (by decide)

def g380 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g380p5 : Rule (edge g380) :=
  labelled_rule g380 g4 g372 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg372) (by decide) (by decide)

def g380p1 : Rule (edge g380) :=
  labelled_rule g380 g26 g22 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg26) (by exact @boundg22) (by decide) (by decide)

theorem boundg380 : Universal (edge g380) 12 :=
  by_window ([g380p5, g380p1] : List (Rule (edge g380))).get 12 0 6 (by decide) (by decide)

def g371p8 : Rule (edge g371) :=
  labelled_rule g371 g9 g380 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg380) (by decide) (by decide)

theorem boundg371 : Universal (edge g371) 16 :=
  by_window ([g371p5, g371p2, g371p8] : List (Rule (edge g371))).get 16 0 7 (by decide) (by decide)

theorem boundg370 : Universal (edge g370) 16 :=
  combine_pieces g370 g371 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg371) (by exact @boundg13) (by decide) (by decide)

def g369p0 : Rule (edge g369) :=
  labelled_rule g369 g4 g370 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg370) (by decide) (by decide)

theorem boundg369 : Universal (edge g369) 20 :=
  by_window ([g369p8, g369p0] : List (Rule (edge g369))).get 20 0 10 (by decide) (by decide)

theorem boundg368 : Universal (edge g368) 20 :=
  combine_pieces g368 g369 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @boundg369) (by exact @boundg26) (by decide) (by decide)

def g364p2 : Rule (edge g364) :=
  labelled_rule g364 g4 g368 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg368) (by decide) (by decide)

theorem targetg364at32 : Universal (edge g364) 32 :=
  ScoreSeed.by_scores ([g364p1, g364p2] : List (Rule (edge g364))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g364) (E:=edge g365) (by decide) targetg364at32mid (by decide))

theorem fixed10s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 2 false) 32 :=
  SingleCatalog.placed _ g364 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg364at32) (by decide)

def cell10s0 : ShortWindow.Cell := ⟨10,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 6 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site010Labels ForkSavingsGroup0.site010Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed10s0)⟩

theorem fixed11s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 2 false) 32 :=
  SingleCatalog.placed _ g364 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg364at32) (by decide)

def cell11s0 : ShortWindow.Cell := ⟨11,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 10 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site011Labels ForkSavingsGroup0.site011Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed11s0)⟩

def g381 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g382 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg381at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg381at32mid : PortOrder.Middle (edge g382) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g382) targetg381at32grade 32 12 17 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (15,12,true,0), (13,12,false,0), (11,10,true,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g382) (edge g2) targetg381at32grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g383 : Edges 17 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g384 : Edges 13 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g385 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg385 : Universal (edge g385) 10 :=
  combine_pieces g385 g81 g153 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg81) (by exact @boundg153) (by decide) (by decide)

theorem boundg384 : Universal (edge g384) 14 :=
  combine_pieces g384 g206 g385 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg206) (by exact @boundg385) (by decide) (by decide)

theorem boundg383 : Universal (edge g383) 18 :=
  combine_pieces g383 g31 g384 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg31) (by exact @boundg384) (by decide) (by decide)

def g381p1 : Rule (edge g381) :=
  labelled_rule g381 g383 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg383) (by exact @boundg4) (by decide) (by decide)

def g386 : Edges 17 := [(0,1), (0,9), (5,1), (6,5), (7,5), (8,5), (10,9), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g387 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,1), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g387p8 : Rule (edge g387) :=
  labelled_rule g387 g12 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg12) (by exact @boundg326) (by decide) (by decide)

def g388 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g389 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g389p5 : Rule (edge g389) :=
  labelled_rule g389 g12 g372 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg12) (by exact @boundg372) (by decide) (by decide)

def g390 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg390 : Universal (edge g390) 12 :=
  combine_pieces g390 g380 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg380) (by exact @boundg9) (by decide) (by decide)

def g389p8 : Rule (edge g389) :=
  labelled_rule g389 g4 g390 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg390) (by decide) (by decide)

def g391 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg391 : Universal (edge g391) 10 :=
  LeafCertificates.relabel g391 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

def g389p1 : Rule (edge g389) :=
  labelled_rule g389 g26 g391 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg26) (by exact @boundg391) (by decide) (by decide)

theorem boundg389 : Universal (edge g389) 15 :=
  by_window ([g389p5, g389p8, g389p1] : List (Rule (edge g389))).get 15 0 7 (by decide) (by decide)

theorem boundg388 : Universal (edge g388) 15 :=
  combine_pieces g388 g389 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg389) (by exact @boundg13) (by decide) (by decide)

def g387p0 : Rule (edge g387) :=
  labelled_rule g387 g4 g388 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg4) (by exact @boundg388) (by decide) (by decide)

theorem boundg387 : Universal (edge g387) 20 :=
  by_window ([g387p8, g387p0] : List (Rule (edge g387))).get 20 0 10 (by decide) (by decide)

theorem boundg386 : Universal (edge g386) 20 :=
  combine_pieces g386 g387 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @boundg387) (by exact @boundg26) (by decide) (by decide)

def g381p2 : Rule (edge g381) :=
  labelled_rule g381 g4 g386 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg386) (by decide) (by decide)

theorem targetg381at32 : Universal (edge g381) 32 :=
  ScoreSeed.by_scores ([g381p1, g381p2] : List (Rule (edge g381))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g381) (E:=edge g382) (by decide) targetg381at32mid (by decide))

theorem fixed10s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 2 true) 32 :=
  SingleCatalog.placed _ g381 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg381at32) (by decide)

def cell10s1 : ShortWindow.Cell := ⟨10,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 6 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site010Labels ForkSavingsGroup0.site010Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed10s1)⟩

theorem fixed11s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 2 true) 32 :=
  SingleCatalog.placed _ g381 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg381at32) (by decide)

def cell11s1 : ShortWindow.Cell := ⟨11,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 10 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site011Labels ForkSavingsGroup0.site011Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed11s1)⟩

def g392 : Edges 18 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g393 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,0), (10,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle9grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g393) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g393) middle9grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (15,12,true,0), (11,10,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g393) (edge g2) middle9grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g394 : Edges 17 := [(0,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg394 : Universal (edge g394) 18 :=
  combine_pieces g394 g206 g367 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg206) (by exact @boundg367) (by decide) (by decide)

def g392p1 : Rule (edge g392) :=
  labelled_rule g392 g394 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg394) (by exact @boundg4) (by decide) (by decide)

def g392p2 : Rule (edge g392) :=
  labelled_rule g392 g26 g369 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @boundg26) (by exact @boundg369) (by decide) (by decide)

def g395 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (10,9), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g396 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

noncomputable def middle10grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g396) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g396) middle10grade 26 10 13 {9}
    [(0,9,true,0), (10,9,true,0), (12,9,false,0), (1,0,false,0), (5,0,false,0), (13,12,false,0), (14,12,false,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g396) (edge g2) middle10grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g397 : Edges 14 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g398 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg398 : Universal (edge g398) 12 :=
  combine_pieces g398 g206 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg206) (by exact @boundg45) (by decide) (by decide)

theorem boundg397 : Universal (edge g397) 16 :=
  combine_pieces g397 g206 g398 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg206) (by exact @boundg398) (by decide) (by decide)

def g396p0 : Rule (edge g396) :=
  labelled_rule g396 g397 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg397) (by exact @boundg4) (by decide) (by decide)

def g399 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg399 : Universal (edge g399) 14 :=
  LeafCertificates.relabel g399 PendantCorners08.g52 ([0, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg52) (by decide)

def g396p9 : Rule (edge g396) :=
  labelled_rule g396 g7 g399 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg7) (by exact @boundg399) (by decide) (by decide)

def g400 : Edges 14 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g401 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4)]

theorem boundg401 : Universal (edge g401) 11 :=
  LeafCertificates.relabel g401 PendantCorners08.g56 ([0, 3, 4, 5, 6, 7, 8, 9, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg56) (by decide)

def g400p8 : Rule (edge g400) :=
  labelled_rule g400 g7 g401 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg7) (by exact @boundg401) (by decide) (by decide)

def g402 : Edges 13 := [(1,0), (2,1), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g403 : Edges 9 := [(1,0), (2,1), (3,0), (4,3), (5,3), (6,3)]

def g404 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,3), (6,3)]

theorem boundg404 : Universal (edge g404) 9 :=
  LeafCertificates.relabel g404 PortBatch.g287 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg403 : Universal (edge g403) 9 :=
  combine_pieces g403 g404 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg404) (by exact @boundg9) (by decide) (by decide)

def g402p7 : Rule (edge g402) :=
  labelled_rule g402 g7 g403 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg7) (by exact @boundg403) (by decide) (by decide)

def g402p1 : Rule (edge g402) :=
  labelled_rule g402 g2 g371 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 16 (by exact @boundg2) (by exact @boundg371) (by decide) (by decide)

def g405 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g405p3 : Rule (edge g405) :=
  labelled_rule g405 g7 g377 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg7) (by exact @boundg377) (by decide) (by decide)

def g406 : Edges 6 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

noncomputable def middle11grade : Fin 6 → ℕ := ([0, 0, 0, 4, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g406) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g406) middle11grade 9 4 4 {3}
    [(0,3,true,0), (4,3,true,0), (5,3,true,0), (1,0,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g406) (edge g2) middle11grade {3} ([0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g407 : Edges 5 := [(1,0), (2,3), (2,4)]

theorem boundg407 : Universal (edge g407) 5 :=
  LeafCertificates.relabel g407 PortPilot.g35 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g406p0 : Rule (edge g406) :=
  labelled_rule g406 g407 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg407) (by exact @boundg4) (by decide) (by decide)

def g406p3 : Rule (edge g406) :=
  labelled_rule g406 g4 g377 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg377) (by decide) (by decide)

theorem boundg406 : Universal (edge g406) 9 :=
  ScoreSeed.by_scores ([g406p0, g406p3] : List (Rule (edge g406))).get 9 4 4 (by decide) middle11

def g405p6 : Rule (edge g405) :=
  labelled_rule g405 g9 g406 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg406) (by decide) (by decide)

theorem boundg405 : Universal (edge g405) 13 :=
  by_window ([g405p3, g405p6] : List (Rule (edge g405))).get 13 2 5 (by decide) (by decide)

def g402p3 : Rule (edge g402) :=
  labelled_rule g402 g26 g405 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 13 (by exact @boundg26) (by exact @boundg405) (by decide) (by decide)

theorem boundg402 : Universal (edge g402) 19 :=
  by_window ([g402p7, g402p1, g402p3] : List (Rule (edge g402))).get 19 1 9 (by decide) (by decide)

def g400p2 : Rule (edge g400) :=
  labelled_rule g400 g4 g402 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg4) (by exact @boundg402) (by decide) (by decide)

def g400p1 : Rule (edge g400) :=
  labelled_rule g400 g9 g371 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @boundg9) (by exact @boundg371) (by decide) (by decide)

theorem boundg400 : Universal (edge g400) 22 :=
  by_window ([g400p8, g400p2, g400p1] : List (Rule (edge g400))).get 22 0 11 (by decide) (by decide)

def g396p2 : Rule (edge g396) :=
  labelled_rule g396 g4 g400 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg4) (by exact @boundg400) (by decide) (by decide)

theorem boundg396 : Universal (edge g396) 26 :=
  ScoreSeed.by_scores ([g396p0, g396p9, g396p2] : List (Rule (edge g396))).get 26 10 13 (by decide) middle10

theorem boundg395 : Universal (edge g395) 26 :=
  combine_pieces g395 g396 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg396) (by exact @boundg13) (by decide) (by decide)

def g392p0 : Rule (edge g392) :=
  labelled_rule g392 g4 g395 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg395) (by decide) (by decide)

theorem proofr12s0 : Universal (edge g392) 32 :=
  ScoreSeed.by_scores ([g392p1, g392p2, g392p0] : List (Rule (edge g392))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g392) (E:=edge g393) (by decide) middle9 (by decide))

theorem fixed12s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 2 false) 32 :=
  SingleCatalog.placed _ g392 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr12s0) (by decide)

def cell12s0 : ShortWindow.Cell := ⟨12,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 2 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site012Labels ForkSavingsGroup0.site012Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed12s0)⟩

theorem fixed13s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 2 false) 32 :=
  SingleCatalog.placed _ g392 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr12s0) (by decide)

def cell13s0 : ShortWindow.Cell := ⟨13,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 6 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site013Labels ForkSavingsGroup0.site013Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed13s0)⟩

theorem fixed14s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 2 false) 32 :=
  SingleCatalog.placed _ g392 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr12s0) (by decide)

def cell14s0 : ShortWindow.Cell := ⟨14,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 10 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site014Labels ForkSavingsGroup0.site014Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed14s0)⟩

def g408 : Edges 18 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g409 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,0), (10,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle12grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g409) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g409) middle12grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (15,12,true,0), (13,12,false,0), (11,10,true,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g409) (edge g2) middle12grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g410 : Edges 17 := [(0,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg410 : Universal (edge g410) 18 :=
  combine_pieces g410 g206 g384 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg206) (by exact @boundg384) (by decide) (by decide)

def g408p1 : Rule (edge g408) :=
  labelled_rule g408 g410 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg410) (by exact @boundg4) (by decide) (by decide)

def g408p2 : Rule (edge g408) :=
  labelled_rule g408 g26 g387 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @boundg26) (by exact @boundg387) (by decide) (by decide)

def g411 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (10,9), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g412 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,9), (12,13), (12,14)]

noncomputable def middle13grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g412) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g412) middle13grade 26 10 13 {9}
    [(0,9,true,0), (10,9,true,0), (12,9,false,0), (1,0,false,0), (5,0,false,0), (13,12,true,0), (14,12,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g412) (edge g2) middle13grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g413 : Edges 14 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g414 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg414 : Universal (edge g414) 12 :=
  combine_pieces g414 g206 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg206) (by exact @boundg81) (by decide) (by decide)

theorem boundg413 : Universal (edge g413) 16 :=
  combine_pieces g413 g206 g414 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg206) (by exact @boundg414) (by decide) (by decide)

def g412p0 : Rule (edge g412) :=
  labelled_rule g412 g413 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg413) (by exact @boundg4) (by decide) (by decide)

def g412p1 : Rule (edge g412) :=
  labelled_rule g412 g26 g389 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 15 (by exact @boundg26) (by exact @boundg389) (by decide) (by decide)

def g415 : Edges 14 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g415p8 : Rule (edge g415) :=
  labelled_rule g415 g12 g401 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg12) (by exact @boundg401) (by decide) (by decide)

def g416 : Edges 13 := [(1,0), (2,1), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g416p7 : Rule (edge g416) :=
  labelled_rule g416 g12 g403 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg12) (by exact @boundg403) (by decide) (by decide)

def g416p1 : Rule (edge g416) :=
  labelled_rule g416 g2 g389 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 15 (by exact @boundg2) (by exact @boundg389) (by decide) (by decide)

def g417 : Edges 12 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g418 : Edges 8 := [(1,0), (2,0), (3,2), (4,2), (5,2)]

theorem boundg418 : Universal (edge g418) 8 :=
  LeafCertificates.relabel g418 g128 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg128) (by decide)

def g417p6 : Rule (edge g417) :=
  labelled_rule g417 g12 g418 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg12) (by exact @boundg418) (by decide) (by decide)

def g419 : Edges 11 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8)]

def g420 : Edges 9 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8)]

def g421 : Edges 9 := [(0,1), (0,2), (0,6), (2,3), (2,4), (2,5), (7,6), (8,6)]

noncomputable def middle14grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g421) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g421) middle14grade 14 6 7 {2}
    [(0,2,false,0), (3,2,true,0), (1,0,true,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g421) (edge g2) middle14grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g422 : Edges 8 := [(2,1), (3,1), (4,1), (5,6), (5,7)]

theorem boundg422 : Universal (edge g422) 8 :=
  combine_pieces g422 g206 g30 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg206) (by exact @boundg30) (by decide) (by decide)

def g420p0 : Rule (edge g420) :=
  labelled_rule g420 g422 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg422) (by exact @boundg4) (by decide) (by decide)

def g420p6 : Rule (edge g420) :=
  labelled_rule g420 g4 g418 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg418) (by decide) (by decide)

theorem boundg420 : Universal (edge g420) 14 :=
  ScoreSeed.by_scores ([g420p0, g420p6] : List (Rule (edge g420))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g420) (E:=edge g421) (by decide) middle14 (by decide))

theorem boundg419 : Universal (edge g419) 14 :=
  combine_pieces g419 g420 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg420) (by exact @boundg9) (by decide) (by decide)

def g417p9 : Rule (edge g417) :=
  labelled_rule g417 g4 g419 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg419) (by decide) (by decide)

def g423 : Edges 8 := [(1,0), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g423p2 : Rule (edge g423) :=
  labelled_rule g423 g12 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg12) (by exact @boundg16) (by decide) (by decide)

def g424 : Edges 7 := [(1,0), (2,0), (2,3), (2,4)]

theorem boundg424 : Universal (edge g424) 8 :=
  LeafCertificates.relabel g424 PendantCases.g889 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g423p5 : Rule (edge g423) :=
  labelled_rule g423 g4 g424 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg424) (by decide) (by decide)

theorem boundg423 : Universal (edge g423) 12 :=
  by_window ([g423p2, g423p5] : List (Rule (edge g423))).get 12 0 4 (by decide) (by decide)

def g417p2 : Rule (edge g417) :=
  labelled_rule g417 g26 g423 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg26) (by exact @boundg423) (by decide) (by decide)

theorem boundg417 : Universal (edge g417) 17 :=
  by_window ([g417p6, g417p9, g417p2] : List (Rule (edge g417))).get 17 0 8 (by decide) (by decide)

def g416p2 : Rule (edge g416) :=
  labelled_rule g416 g4 g417 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg4) (by exact @boundg417) (by decide) (by decide)

def g425 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g425p3 : Rule (edge g425) :=
  labelled_rule g425 g12 g377 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg12) (by exact @boundg377) (by decide) (by decide)

def g426 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

theorem boundg426 : Universal (edge g426) 9 :=
  combine_pieces g426 g406 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg406) (by exact @boundg9) (by decide) (by decide)

def g425p6 : Rule (edge g425) :=
  labelled_rule g425 g4 g426 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg4) (by exact @boundg426) (by decide) (by decide)

theorem boundg425 : Universal (edge g425) 13 :=
  by_window ([g425p3, g425p6] : List (Rule (edge g425))).get 13 0 5 (by decide) (by decide)

def g416p3 : Rule (edge g416) :=
  labelled_rule g416 g26 g425 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 13 (by exact @boundg26) (by exact @boundg425) (by decide) (by decide)

theorem boundg416 : Universal (edge g416) 18 :=
  by_window ([g416p7, g416p1, g416p2, g416p3] : List (Rule (edge g416))).get 18 0 9 (by decide) (by decide)

def g415p2 : Rule (edge g415) :=
  labelled_rule g415 g4 g416 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg416) (by decide) (by decide)

theorem boundg415 : Universal (edge g415) 22 :=
  by_window ([g415p8, g415p2] : List (Rule (edge g415))).get 22 0 11 (by decide) (by decide)

def g412p2 : Rule (edge g412) :=
  labelled_rule g412 g4 g415 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg4) (by exact @boundg415) (by decide) (by decide)

def g412p9 : Rule (edge g412) :=
  labelled_rule g412 g12 g399 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg12) (by exact @boundg399) (by decide) (by decide)

theorem boundg412 : Universal (edge g412) 26 :=
  ScoreSeed.by_scores ([g412p0, g412p1, g412p2, g412p9] : List (Rule (edge g412))).get 26 10 13 (by decide) middle13

theorem boundg411 : Universal (edge g411) 26 :=
  combine_pieces g411 g412 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg412) (by exact @boundg13) (by decide) (by decide)

def g408p0 : Rule (edge g408) :=
  labelled_rule g408 g4 g411 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg411) (by decide) (by decide)

theorem proofr12s1 : Universal (edge g408) 32 :=
  ScoreSeed.by_scores ([g408p1, g408p2, g408p0] : List (Rule (edge g408))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g408) (E:=edge g409) (by decide) middle12 (by decide))

theorem fixed12s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 2 true) 32 :=
  SingleCatalog.placed _ g408 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr12s1) (by decide)

def cell12s1 : ShortWindow.Cell := ⟨12,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 2 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site012Labels ForkSavingsGroup0.site012Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed12s1)⟩

theorem fixed13s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 2 true) 32 :=
  SingleCatalog.placed _ g408 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr12s1) (by decide)

def cell13s1 : ShortWindow.Cell := ⟨13,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 6 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site013Labels ForkSavingsGroup0.site013Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed13s1)⟩

theorem fixed14s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 2 true) 32 :=
  SingleCatalog.placed _ g408 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr12s1) (by decide)

def cell14s1 : ShortWindow.Cell := ⟨14,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 10 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site014Labels ForkSavingsGroup0.site014Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed14s1)⟩

def g427 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,0), (10,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g428 : Edges 18 := [(0,10), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle15grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g428) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g428) middle15grade 32 10 17 {15}
    [(12,15,false,0), (1,12,false,0), (13,12,false,0), (0,1,true,0), (2,1,true,0), (6,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g428) (edge g2) middle15grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g429 : Edges 17 := [(1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (9,0), (9,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg429 : Universal (edge g429) 18 :=
  LeafCertificates.relabel g429 g394 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg394) (by decide)

def g427p1 : Rule (edge g427) :=
  labelled_rule g427 g429 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg429) (by exact @boundg4) (by decide) (by decide)

def g430 : Edges 17 := [(0,1), (5,1), (5,6), (5,7), (5,8), (9,0), (9,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g431 : Edges 14 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (6,7), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle16grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g431) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g431) middle16grade 24 10 13 {8}
    [(1,8,true,0), (11,8,false,0), (0,1,false,0), (2,1,false,0), (12,11,false,0), (6,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (13,11,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g431) (edge g2) middle16grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g432 : Edges 13 := [(1,2), (1,3), (1,4), (5,0), (5,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg432 : Universal (edge g432) 14 :=
  LeafCertificates.relabel g432 g367 ([0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg367) (by decide)

def g431p1 : Rule (edge g431) :=
  labelled_rule g431 g432 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg432) (by exact @boundg4) (by decide) (by decide)

def g433 : Edges 13 := [(0,1), (5,0), (5,6), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g434 : Edges 10 := [(0,1), (2,0), (2,3), (4,1), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g435 : Edges 6 := [(0,1), (2,0), (2,3)]

theorem boundg435 : Universal (edge g435) 6 :=
  LeafCertificates.relabel g435 PortBatch.g111 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g434p4 : Rule (edge g434) :=
  labelled_rule g434 g7 g435 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg435) (by decide) (by decide)

def g434p0 : Rule (edge g434) :=
  labelled_rule g434 g88 g360 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg88) (by exact @boundg360) (by decide) (by decide)

def g436 : Edges 9 := [(0,1), (3,1), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g437 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g437p2 : Rule (edge g437) :=
  labelled_rule g437 g7 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg7) (by exact @boundg349) (by decide) (by decide)

def g438 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg438 : Universal (edge g438) 8 :=
  LeafCertificates.relabel g438 g312 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg312) (by decide)

def g437p5 : Rule (edge g437) :=
  labelled_rule g437 g9 g438 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg438) (by decide) (by decide)

theorem boundg437 : Universal (edge g437) 12 :=
  by_window ([g437p2, g437p5] : List (Rule (edge g437))).get 12 2 4 (by decide) (by decide)

theorem boundg436 : Universal (edge g436) 12 :=
  combine_pieces g436 g437 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg437) (by exact @boundg2) (by decide) (by decide)

def g434p2 : Rule (edge g434) :=
  labelled_rule g434 g4 g436 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg436) (by decide) (by decide)

theorem boundg434 : Universal (edge g434) 14 :=
  by_window ([g434p4, g434p0, g434p2] : List (Rule (edge g434))).get 14 0 6 (by decide) (by decide)

theorem boundg433 : Universal (edge g433) 14 :=
  combine_pieces g433 g434 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg434) (by exact @boundg26) (by decide) (by decide)

def g431p2 : Rule (edge g431) :=
  labelled_rule g431 g4 g433 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg433) (by decide) (by decide)

theorem boundg431 : Universal (edge g431) 24 :=
  ScoreSeed.by_scores ([g431p1, g431p2] : List (Rule (edge g431))).get 24 10 13 (by decide) middle16

theorem boundg430 : Universal (edge g430) 24 :=
  combine_pieces g430 g431 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @boundg431) (by exact @boundg26) (by decide) (by decide)

def g427p2 : Rule (edge g427) :=
  labelled_rule g427 g4 g430 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg430) (by decide) (by decide)

def g439 : Edges 14 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,0), (10,11)]

def g440 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,0), (10,11)]

def g441 : Edges 7 := [(1,2), (1,3), (1,4), (5,0), (5,6)]

theorem boundg441 : Universal (edge g441) 8 :=
  LeafCertificates.relabel g441 PortBatch.g655 ([5, 0, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

noncomputable def a1roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g440) :=
  PortOrder.labelled g440 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g4 g26 g441 g4) (PortOrder.four_bounds g4 g26 g441 g4 (by exact @boundg4) (by exact @boundg26) (by exact @boundg441) (by exact @boundg4))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g440.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g26 g441 g4) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg440 : Universal (edge g440) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g440))).get ([a1] : List (PortOrder.Rule (edge g440))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg439 : Universal (edge g439) 22 :=
  combine_pieces g439 g440 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg440) (by exact @boundg9) (by decide) (by decide)

def g427p12 : Rule (edge g427) :=
  labelled_rule g427 g7 g439 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg7) (by exact @boundg439) (by decide) (by decide)

theorem proofr15s0 : Universal (edge g427) 32 :=
  ScoreSeed.by_scores ([g427p1, g427p2, g427p12] : List (Rule (edge g427))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g427) (E:=edge g428) (by decide) middle15 (by decide))

theorem fixed15s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g116) 1 2 false) 32 :=
  SingleCatalog.placed _ g427 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr15s0) (by decide)

def cell15s0 : ShortWindow.Cell := ⟨15,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g115) 10 true (edge ForkSavingsGroup0.g116) 1
    ForkSavingsGroup0.site015Labels ForkSavingsGroup0.site015Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed15s0)⟩

def g442 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g443 : Edges 18 := [(0,10), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,10), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg442at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg442at32mid : PortOrder.Middle (edge g443) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g443) targetg442at32grade 32 12 17 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (15,12,true,0), (13,12,false,0), (16,15,true,0), (17,15,true,0), (11,10,false,0), (14,12,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g443) (edge g2) targetg442at32grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g444 : Edges 17 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg444 : Universal (edge g444) 18 :=
  LeafCertificates.relabel g444 g366 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg366) (by decide)

def g442p1 : Rule (edge g442) :=
  labelled_rule g442 g444 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg444) (by exact @boundg4) (by decide) (by decide)

def g445 : Edges 17 := [(0,1), (5,1), (6,5), (7,5), (8,5), (9,0), (9,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g446 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g447 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g448 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g448p2 : Rule (edge g448) :=
  labelled_rule g448 g26 g236 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg26) (by exact @boundg236) (by decide) (by decide)

def g449 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6)]

def g449p2 : Rule (edge g449) :=
  labelled_rule g449 g9 g236 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg9) (by exact @boundg236) (by decide) (by decide)

def g450 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (4,5)]

def g451 : Edges 3 := [(1,0), (2,1)]

theorem boundg451 : Universal (edge g451) 3 :=
  LeafCertificates.relabel g451 g264 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg264) (by decide)

def g450p0 : Rule (edge g450) :=
  labelled_rule g450 g88 g451 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg88) (by exact @boundg451) (by decide) (by decide)

def g450p2 : Rule (edge g450) :=
  labelled_rule g450 g2 g236 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg236) (by decide) (by decide)

def g452 : Edges 5 := [(0,1), (2,1), (3,0), (3,4)]

theorem boundg452 : Universal (edge g452) 5 :=
  LeafCertificates.relabel g452 g11 ([2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg11) (by decide)

def g450p3 : Rule (edge g450) :=
  labelled_rule g450 g4 g452 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg452) (by decide) (by decide)

theorem boundg450 : Universal (edge g450) 6 :=
  by_window ([g450p0, g450p2, g450p3] : List (Rule (edge g450))).get 6 0 3 (by decide) (by decide)

def g449p3 : Rule (edge g449) :=
  labelled_rule g449 g4 g450 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg450) (by decide) (by decide)

theorem boundg449 : Universal (edge g449) 8 :=
  by_window ([g449p2, g449p3] : List (Rule (edge g449))).get 8 0 4 (by decide) (by decide)

def g448p3 : Rule (edge g448) :=
  labelled_rule g448 g4 g449 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg449) (by decide) (by decide)

def g453 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg453 : Universal (edge g453) 7 :=
  LeafCertificates.relabel g453 g102 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg102) (by decide)

def g448p0 : Rule (edge g448) :=
  labelled_rule g448 g88 g453 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 7 (by exact @boundg88) (by exact @boundg453) (by decide) (by decide)

theorem boundg448 : Universal (edge g448) 10 :=
  by_window ([g448p2, g448p3, g448p0] : List (Rule (edge g448))).get 10 0 4 (by decide) (by decide)

theorem boundg447 : Universal (edge g447) 10 :=
  combine_pieces g447 g448 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg448) (by exact @boundg9) (by decide) (by decide)

def g446p8 : Rule (edge g446) :=
  labelled_rule g446 g7 g447 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg7) (by exact @boundg447) (by decide) (by decide)

def g446p0 : Rule (edge g446) :=
  labelled_rule g446 g88 g371 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @boundg88) (by exact @boundg371) (by decide) (by decide)

def g454 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g455 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6)]

theorem boundg455 : Universal (edge g455) 9 :=
  combine_pieces g455 g449 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @boundg449) (by exact @boundg9) (by decide) (by decide)

def g454p7 : Rule (edge g454) :=
  labelled_rule g454 g7 g455 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg7) (by exact @boundg455) (by decide) (by decide)

def g454p0 : Rule (edge g454) :=
  labelled_rule g454 g88 g373 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 14 (by exact @boundg88) (by exact @boundg373) (by decide) (by decide)

def g456 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g457 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g458 : Edges 7 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg458 : Universal (edge g458) 7 :=
  combine_pieces g458 g294 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg294) (by exact @boundg9) (by decide) (by decide)

def g457p5 : Rule (edge g457) :=
  labelled_rule g457 g7 g458 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg7) (by exact @boundg458) (by decide) (by decide)

def g457p0 : Rule (edge g457) :=
  labelled_rule g457 g4 g373 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg373) (by decide) (by decide)

def g457p2 : Rule (edge g457) :=
  labelled_rule g457 g9 g437 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 12 (by exact @boundg9) (by exact @boundg437) (by decide) (by decide)

theorem boundg457 : Universal (edge g457) 16 :=
  by_window ([g457p5, g457p0, g457p2] : List (Rule (edge g457))).get 16 0 7 (by decide) (by decide)

theorem boundg456 : Universal (edge g456) 16 :=
  combine_pieces g456 g457 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg457) (by exact @boundg2) (by decide) (by decide)

def g454p5 : Rule (edge g454) :=
  labelled_rule g454 g4 g456 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg456) (by decide) (by decide)

theorem boundg454 : Universal (edge g454) 18 :=
  by_window ([g454p7, g454p0, g454p5] : List (Rule (edge g454))).get 18 0 9 (by decide) (by decide)

def g446p3 : Rule (edge g446) :=
  labelled_rule g446 g4 g454 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg454) (by decide) (by decide)

theorem boundg446 : Universal (edge g446) 20 :=
  by_window ([g446p8, g446p0, g446p3] : List (Rule (edge g446))).get 20 0 10 (by decide) (by decide)

theorem boundg445 : Universal (edge g445) 20 :=
  combine_pieces g445 g446 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @boundg446) (by exact @boundg26) (by decide) (by decide)

def g442p2 : Rule (edge g442) :=
  labelled_rule g442 g4 g445 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg445) (by decide) (by decide)

theorem targetg442at32 : Universal (edge g442) 32 :=
  ScoreSeed.by_scores ([g442p1, g442p2] : List (Rule (edge g442))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g442) (E:=edge g443) (by decide) targetg442at32mid (by decide))

theorem fixed16s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 2 false) 32 :=
  SingleCatalog.placed _ g442 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg442at32) (by decide)

def cell16s0 : ShortWindow.Cell := ⟨16,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 6 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site016Labels ForkSavingsGroup0.site016Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed16s0)⟩

theorem fixed17s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 2 false) 32 :=
  SingleCatalog.placed _ g442 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg442at32) (by decide)

def cell17s0 : ShortWindow.Cell := ⟨17,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 10 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site017Labels ForkSavingsGroup0.site017Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed17s0)⟩

def g459 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g460 : Edges 18 := [(0,10), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,10), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg459at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg459at32mid : PortOrder.Middle (edge g460) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g460) targetg459at32grade 32 12 17 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (15,12,true,0), (13,12,false,0), (11,10,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g460) (edge g2) targetg459at32grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g461 : Edges 17 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g462 : Edges 13 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g463 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg463 : Universal (edge g463) 10 :=
  combine_pieces g463 g81 g87 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg81) (by exact @boundg87) (by decide) (by decide)

theorem boundg462 : Universal (edge g462) 14 :=
  combine_pieces g462 g206 g463 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg206) (by exact @boundg463) (by decide) (by decide)

theorem boundg461 : Universal (edge g461) 18 :=
  combine_pieces g461 g31 g462 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg31) (by exact @boundg462) (by decide) (by decide)

def g459p1 : Rule (edge g459) :=
  labelled_rule g459 g461 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg461) (by exact @boundg4) (by decide) (by decide)

def g464 : Edges 17 := [(0,1), (5,1), (6,5), (7,5), (8,5), (9,0), (9,10), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g465 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,1), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g465p8 : Rule (edge g465) :=
  labelled_rule g465 g12 g447 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg12) (by exact @boundg447) (by decide) (by decide)

def g466 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g467 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg467 : Universal (edge g467) 17 :=
  LeafCertificates.relabel g467 g417 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg417) (by decide)

theorem boundg466 : Universal (edge g466) 17 :=
  combine_pieces g466 g467 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg467) (by exact @boundg2) (by decide) (by decide)

def g465p6 : Rule (edge g465) :=
  labelled_rule g465 g4 g466 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg4) (by exact @boundg466) (by decide) (by decide)

def g465p0 : Rule (edge g465) :=
  labelled_rule g465 g88 g389 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 15 (by exact @boundg88) (by exact @boundg389) (by decide) (by decide)

theorem boundg465 : Universal (edge g465) 20 :=
  by_window ([g465p8, g465p6, g465p0] : List (Rule (edge g465))).get 20 0 10 (by decide) (by decide)

theorem boundg464 : Universal (edge g464) 20 :=
  combine_pieces g464 g465 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @boundg465) (by exact @boundg26) (by decide) (by decide)

def g459p2 : Rule (edge g459) :=
  labelled_rule g459 g4 g464 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg464) (by decide) (by decide)

theorem targetg459at32 : Universal (edge g459) 32 :=
  ScoreSeed.by_scores ([g459p1, g459p2] : List (Rule (edge g459))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g459) (E:=edge g460) (by decide) targetg459at32mid (by decide))

theorem fixed16s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 2 true) 32 :=
  SingleCatalog.placed _ g459 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg459at32) (by decide)

def cell16s1 : ShortWindow.Cell := ⟨16,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 6 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site016Labels ForkSavingsGroup0.site016Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed16s1)⟩

theorem fixed17s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 2 true) 32 :=
  SingleCatalog.placed _ g459 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg459at32) (by decide)

def cell17s1 : ShortWindow.Cell := ⟨17,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 10 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site017Labels ForkSavingsGroup0.site017Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed17s1)⟩

def g468 : Edges 18 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g469 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (9,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle17grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g469) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g469) middle17grade 32 10 17 {15}
    [(12,15,false,0), (1,12,false,0), (13,12,false,0), (0,1,true,0), (2,1,true,0), (6,1,true,0), (9,0,false,0), (3,2,false,0), (10,9,true,0), (11,9,true,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g469) (edge g2) middle17grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g470 : Edges 17 := [(0,8), (1,2), (1,3), (1,4), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg470 : Universal (edge g470) 18 :=
  LeafCertificates.relabel g470 g444 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @boundg444) (by decide)

def g468p1 : Rule (edge g468) :=
  labelled_rule g468 g470 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg470) (by exact @boundg4) (by decide) (by decide)

def g471 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g472 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle18grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g472) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g472) middle18grade 24 10 13 {8}
    [(0,8,true,0), (11,8,false,0), (1,0,false,0), (5,0,false,0), (12,11,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,true,0), (7,5,true,0), (13,11,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g472) (edge g2) middle18grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g473 : Edges 13 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg473 : Universal (edge g473) 14 :=
  LeafCertificates.relabel g473 g432 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg432) (by decide)

def g472p0 : Rule (edge g472) :=
  labelled_rule g472 g473 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg473) (by exact @boundg4) (by decide) (by decide)

def g474 : Edges 13 := [(4,0), (4,5), (4,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g475 : Edges 10 := [(1,0), (1,2), (1,3), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g476 : Edges 9 := [(3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg476 : Universal (edge g476) 10 :=
  LeafCertificates.relabel g476 g105 ([3, 7, 8, 2, 4, 5, 0, 1, 6]).get false (by decide) (by decide) (by exact @boundg105) (by decide)

def g475p1 : Rule (edge g475) :=
  labelled_rule g475 g4 g476 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg476) (by decide) (by decide)

def g477 : Edges 6 := [(1,0), (1,2), (1,3)]

theorem boundg477 : Universal (edge g477) 6 :=
  LeafCertificates.relabel g477 PendantCases.g171 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg171) (by decide)

def g475p4 : Rule (edge g475) :=
  labelled_rule g475 g7 g477 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg7) (by exact @boundg477) (by decide) (by decide)

theorem boundg475 : Universal (edge g475) 14 :=
  by_window ([g475p1, g475p4] : List (Rule (edge g475))).get 14 0 6 (by decide) (by decide)

theorem boundg474 : Universal (edge g474) 14 :=
  combine_pieces g474 g475 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg475) (by exact @boundg26) (by decide) (by decide)

def g472p1 : Rule (edge g472) :=
  labelled_rule g472 g4 g474 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg474) (by decide) (by decide)

theorem boundg472 : Universal (edge g472) 24 :=
  ScoreSeed.by_scores ([g472p0, g472p1] : List (Rule (edge g472))).get 24 10 13 (by decide) middle18

theorem boundg471 : Universal (edge g471) 24 :=
  combine_pieces g471 g472 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg472) (by exact @boundg7) (by decide) (by decide)

def g468p0 : Rule (edge g468) :=
  labelled_rule g468 g4 g471 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg471) (by decide) (by decide)

def g478 : Edges 14 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9)]

def g479 : Edges 12 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9)]

def g480 : Edges 7 := [(0,4), (1,2), (1,3), (5,4), (6,4)]

theorem boundg480 : Universal (edge g480) 8 :=
  LeafCertificates.relabel g480 PortBatch.g652 ([0, 4, 5, 6, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g479) :=
  PortOrder.labelled g479 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g4 g26 g480 g4) (PortOrder.four_bounds g4 g26 g480 g4 (by exact @boundg4) (by exact @boundg26) (by exact @boundg480) (by exact @boundg4))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g479.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g26 g480 g4) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg479 : Universal (edge g479) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g479))).get ([a2] : List (PortOrder.Rule (edge g479))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg478 : Universal (edge g478) 22 :=
  combine_pieces g478 g479 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg479) (by exact @boundg9) (by decide) (by decide)

def g468p12 : Rule (edge g468) :=
  labelled_rule g468 g7 g478 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg7) (by exact @boundg478) (by decide) (by decide)

theorem proofr18s0 : Universal (edge g468) 32 :=
  ScoreSeed.by_scores ([g468p1, g468p0, g468p12] : List (Rule (edge g468))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g468) (E:=edge g469) (by decide) middle17 (by decide))

theorem fixed18s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g1) 1 2 false) 32 :=
  SingleCatalog.placed _ g468 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr18s0) (by decide)

def cell18s0 : ShortWindow.Cell := ⟨18,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g0) 6 true (edge ForkSavingsGroup1.g1) 1
    ForkSavingsGroup1.site018Labels ForkSavingsGroup1.site018Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed18s0)⟩

def g481 : Edges 18 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g482 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (9,0), (9,10), (9,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle19grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g482) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g482) middle19grade 32 11 17 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (9,0,false,0), (3,2,false,0), (4,2,false,0), (15,12,true,0), (10,9,true,0), (11,9,true,0), (16,15,true,0), (17,15,true,0), (5,2,false,0), (13,12,false,0), (14,12,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g482) (edge g2) middle19grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g483 : Edges 17 := [(0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg483 : Universal (edge g483) 18 :=
  LeafCertificates.relabel g483 g470 ([2, 8, 0, 9, 10, 5, 6, 7, 1, 3, 4, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg470) (by decide)

def g481p1 : Rule (edge g481) :=
  labelled_rule g481 g483 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg483) (by exact @boundg4) (by decide) (by decide)

def g484 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g485 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle20grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g485) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g485) middle20grade 24 10 12 {8}
    [(0,8,true,0), (9,8,true,0), (11,8,false,0), (1,0,false,0), (5,0,false,0), (12,11,false,0), (13,11,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g485) (edge g2) middle20grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g486 : Edges 13 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg486 : Universal (edge g486) 14 :=
  LeafCertificates.relabel g486 g353 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg353) (by decide)

def g485p0 : Rule (edge g485) :=
  labelled_rule g485 g486 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg486) (by exact @boundg4) (by decide) (by decide)

def g487 : Edges 13 := [(4,0), (5,4), (6,4), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg487 : Universal (edge g487) 14 :=
  combine_pieces g487 g373 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg373) (by exact @boundg26) (by decide) (by decide)

def g485p1 : Rule (edge g485) :=
  labelled_rule g485 g4 g487 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg487) (by decide) (by decide)

def g488 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5)]

def g489 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5)]

noncomputable def middle21grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g489) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g489) middle21grade 13 5 6 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g489) (edge g2) middle21grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g490 : Edges 7 := [(4,0), (5,4), (6,4)]

theorem boundg490 : Universal (edge g490) 7 :=
  LeafCertificates.relabel g490 PortBatch.g319 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg319) (by decide)

def g489p1 : Rule (edge g489) :=
  labelled_rule g489 g4 g490 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg490) (by decide) (by decide)

def g491 : Edges 7 := [(0,1), (0,2), (0,3), (5,4), (6,4)]

theorem boundg491 : Universal (edge g491) 8 :=
  LeafCertificates.relabel g491 g480 ([4, 0, 5, 6, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg480) (by decide)

def g489p0 : Rule (edge g489) :=
  labelled_rule g489 g491 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg491) (by exact @boundg4) (by decide) (by decide)

theorem boundg489 : Universal (edge g489) 13 :=
  ScoreSeed.by_scores ([g489p1, g489p0] : List (Rule (edge g489))).get 13 5 6 (by decide) middle21

theorem boundg488 : Universal (edge g488) 13 :=
  combine_pieces g488 g489 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg489) (by exact @boundg9) (by decide) (by decide)

def g485p8 : Rule (edge g485) :=
  labelled_rule g485 g7 g488 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg7) (by exact @boundg488) (by decide) (by decide)

theorem boundg485 : Universal (edge g485) 24 :=
  ScoreSeed.by_scores ([g485p0, g485p1, g485p8] : List (Rule (edge g485))).get 24 10 12 (by decide) middle20

theorem boundg484 : Universal (edge g484) 24 :=
  combine_pieces g484 g485 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg485) (by exact @boundg7) (by decide) (by decide)

def g481p0 : Rule (edge g481) :=
  labelled_rule g481 g4 g484 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg484) (by decide) (by decide)

def g492 : Edges 14 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g493 : Edges 12 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g494 : Edges 12 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (6,7), (6,8), (9,0), (9,10), (9,11)]

noncomputable def middle22grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g494) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g494) middle22grade 21 8 11 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (9,0,false,0), (3,2,false,0), (4,2,false,0), (10,9,true,0), (11,9,true,0), (5,2,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g494) (edge g2) middle22grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g495 : Edges 11 := [(0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (9,8), (10,8)]

theorem boundg495 : Universal (edge g495) 12 :=
  combine_pieces g495 g55 g491 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg55) (by exact @boundg491) (by decide) (by decide)

def g493p1 : Rule (edge g493) :=
  labelled_rule g493 g495 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg495) (by exact @boundg4) (by decide) (by decide)

def g496 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (9,8), (10,8)]

theorem boundg496 : Universal (edge g496) 13 :=
  combine_pieces g496 g489 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 4 (by exact @boundg489) (by exact @boundg7) (by decide) (by decide)

def g493p0 : Rule (edge g493) :=
  labelled_rule g493 g4 g496 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg496) (by decide) (by decide)

theorem boundg493 : Universal (edge g493) 21 :=
  ScoreSeed.by_scores ([g493p1, g493p0] : List (Rule (edge g493))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge g493) (E:=edge g494) (by decide) middle22 (by decide))

theorem boundg492 : Universal (edge g492) 21 :=
  combine_pieces g492 g493 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    21 2 (by exact @boundg493) (by exact @boundg9) (by decide) (by decide)

def g481p12 : Rule (edge g481) :=
  labelled_rule g481 g7 g492 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg7) (by exact @boundg492) (by decide) (by decide)

theorem proofr19s0 : Universal (edge g481) 32 :=
  ScoreSeed.by_scores ([g481p1, g481p0, g481p12] : List (Rule (edge g481))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g481) (E:=edge g482) (by decide) middle19 (by decide))

theorem fixed19s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g7) 1 2 false) 32 :=
  SingleCatalog.placed _ g481 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr19s0) (by decide)

def cell19s0 : ShortWindow.Cell := ⟨19,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g6) 6 true (edge ForkSavingsGroup1.g7) 1
    ForkSavingsGroup1.site019Labels ForkSavingsGroup1.site019Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed19s0)⟩

def g497 : Edges 18 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g498 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (9,0), (9,10), (9,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle23grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g498) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g498) middle23grade 32 11 17 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (9,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (15,12,true,0), (10,9,true,0), (11,9,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g498) (edge g2) middle23grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g499 : Edges 17 := [(0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg499 : Universal (edge g499) 18 :=
  LeafCertificates.relabel g499 g383 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @boundg383) (by decide)

def g497p1 : Rule (edge g497) :=
  labelled_rule g497 g499 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg499) (by exact @boundg4) (by decide) (by decide)

def g500 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g501 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

noncomputable def middle24grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g501) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g501) middle24grade 24 10 12 {8}
    [(0,8,true,0), (9,8,true,0), (11,8,false,0), (1,0,false,0), (5,0,false,0), (12,11,true,0), (13,11,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g501) (edge g2) middle24grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g502 : Edges 13 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g503 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg503 : Universal (edge g503) 10 :=
  LeafCertificates.relabel g503 g385 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg385) (by decide)

theorem boundg502 : Universal (edge g502) 14 :=
  combine_pieces g502 g31 g503 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg31) (by exact @boundg503) (by decide) (by decide)

def g501p0 : Rule (edge g501) :=
  labelled_rule g501 g502 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg502) (by exact @boundg4) (by decide) (by decide)

def g504 : Edges 13 := [(4,0), (5,4), (6,4), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g505 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g505p4 : Rule (edge g505) :=
  labelled_rule g505 g12 g374 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg12) (by exact @boundg374) (by decide) (by decide)

def g506 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g507 : Edges 7 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g507p4 : Rule (edge g507) :=
  labelled_rule g507 g4 g374 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg374) (by decide) (by decide)

noncomputable def a3roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 3 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g507) :=
  PortOrder.labelled g507 (PortOrder.four 2 0 3 0) (PortOrder.four 2 0 4 0) (PortOrder.four 5 0 4 0)
    (PortOrder.forests g9 g4 g12 g4) (PortOrder.four_bounds g9 g4 g12 g4 (by exact @boundg9) (by exact @boundg4) (by exact @boundg12) (by exact @boundg4))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g507.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g4 g12 g4) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg507 : Universal (edge g507) 11 :=
  PortOrder.by_crossing ([g507p4] : List (Rule (edge g507))).get ([a3] : List (PortOrder.Rule (edge g507))).get 11 5 (by decide) (by decide) (by decide)

theorem boundg506 : Universal (edge g506) 11 :=
  combine_pieces g506 g507 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg507) (by exact @boundg9) (by decide) (by decide)

def g505p7 : Rule (edge g505) :=
  labelled_rule g505 g4 g506 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg506) (by decide) (by decide)

def g505p1 : Rule (edge g505) :=
  labelled_rule g505 g9 g391 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg9) (by exact @boundg391) (by decide) (by decide)

theorem boundg505 : Universal (edge g505) 14 :=
  by_window ([g505p4, g505p7, g505p1] : List (Rule (edge g505))).get 14 0 6 (by decide) (by decide)

theorem boundg504 : Universal (edge g504) 14 :=
  combine_pieces g504 g505 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg505) (by exact @boundg26) (by decide) (by decide)

def g501p1 : Rule (edge g501) :=
  labelled_rule g501 g4 g504 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg504) (by decide) (by decide)

def g501p8 : Rule (edge g501) :=
  labelled_rule g501 g12 g488 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg12) (by exact @boundg488) (by decide) (by decide)

theorem boundg501 : Universal (edge g501) 24 :=
  ScoreSeed.by_scores ([g501p0, g501p1, g501p8] : List (Rule (edge g501))).get 24 10 12 (by decide) middle24

theorem boundg500 : Universal (edge g500) 24 :=
  combine_pieces g500 g501 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg501) (by exact @boundg7) (by decide) (by decide)

def g497p0 : Rule (edge g497) :=
  labelled_rule g497 g4 g500 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg500) (by decide) (by decide)

def g497p12 : Rule (edge g497) :=
  labelled_rule g497 g12 g492 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg12) (by exact @boundg492) (by decide) (by decide)

theorem proofr19s1 : Universal (edge g497) 32 :=
  ScoreSeed.by_scores ([g497p1, g497p0, g497p12] : List (Rule (edge g497))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g497) (E:=edge g498) (by decide) middle23 (by decide))

theorem fixed19s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g7) 1 2 true) 32 :=
  SingleCatalog.placed _ g497 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr19s1) (by decide)

def cell19s1 : ShortWindow.Cell := ⟨19,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g6) 6 true (edge ForkSavingsGroup1.g7) 1
    ForkSavingsGroup1.site019Labels ForkSavingsGroup1.site019Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed19s1)⟩

def cells : List ShortWindow.Cell := [cell0s0, cell1s1, cell1s0, cell2s0, cell2s1, cell3s1, cell3s0, cell4s0, cell4s1, cell5s0, cell5s1, cell6s1, cell6s0, cell7s0, cell7s1, cell8s0, cell8s1, cell9s0, cell10s0, cell11s0, cell10s1, cell11s1, cell12s0, cell13s0, cell14s0, cell12s1, cell13s1, cell14s1, cell15s0, cell16s0, cell17s0, cell16s1, cell17s1, cell18s0, cell19s0, cell19s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group0
