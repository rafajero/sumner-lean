import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group0
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g1 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,12), (12,14), (13,12), (14,15), (14,16)]

def targetg0at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg0at30mid : PortOrder.Middle (edge g1) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) targetg0at30grade 30 13 16 {14}
    [(12,14,false,0), (11,12,false,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (8,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (9,8,false,0), (10,8,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) targetg0at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 0 := []

def g4 : Edges 16 := [(2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (7,9), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g5 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (6,8)]

def g6 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g7 : Edges 8 := [(5,0), (5,6), (5,7)]

def g8 : Edges 4 := [(1,0), (1,2), (1,3)]

def g9 : Edges 4 := []

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g5p1 : Rule (edge g5) :=
  labelled_rule g5 g3 g7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg7) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 16 :=
  by_window ([g5p1] : List (Rule (edge g5))).get 16 0 8 (by decide) (by decide)

def g10 : Edges 2 := []

def g11 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg10 : Universal (edge g10) 2 :=
  LeafCertificates.relabel g10 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg11 : Universal (edge g11) 4 :=
  LeafCertificates.relabel g11 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g6p4 : Rule (edge g6) :=
  labelled_rule g6 g10 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g12 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

def g13 : Edges 2 := [(1,0)]

def g14 : Edges 3 := [(1,0)]

theorem boundg13 : Universal (edge g13) 2 :=
  LeafCertificates.relabel g13 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg14 : Universal (edge g14) 3 :=
  LeafCertificates.relabel g14 PortBatch.g117 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g13 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g12p4 : Rule (edge g12) :=
  labelled_rule g12 g2 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg11) (by decide) (by decide)

def g15 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg15 : Universal (edge g15) 5 :=
  LeafCertificates.relabel g15 PortPilot.g20 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g3 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg3) (by exact @boundg15) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 6 :=
  by_window ([g12p2, g12p4, g12p5] : List (Rule (edge g12))).get 6 0 3 (by decide) (by decide)

def g6p5 : Rule (edge g6) :=
  labelled_rule g6 g3 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg12) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 8 :=
  by_window ([g6p4, g6p5] : List (Rule (edge g6))).get 8 0 4 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 17 :=
  combine_pieces g4 g5 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 8 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g16 : Edges 16 := [(1,0), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g17 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g18 : Edges 11 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g19 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g20 : Edges 3 := [(0,1), (0,2)]

def g21 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg21 : Universal (edge g21) 5 :=
  PortSmall.certified g21 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g19p5 : Rule (edge g19) :=
  labelled_rule g19 g10 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg10) (by exact @boundg21) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g3 g6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg6) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 10 :=
  by_window ([g19p5, g19p1] : List (Rule (edge g19))).get 10 0 5 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 4 :=
  LeafCertificates.relabel g20 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg18 : Universal (edge g18) 12 :=
  combine_pieces g18 g19 g20 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg19) (by exact @boundg20) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 17 :=
  combine_pieces g16 g17 g18 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g16 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg16) (by exact @boundg3) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  ScoreSeed.by_scores ([g0p1, g0p2] : List (Rule (edge g0))).get 30 13 16 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) targetg0at30mid (by decide))

theorem fixed0s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g1) 11 1 false) 30 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def cell0s0 : ShortWindow.Cell := ⟨0,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g0) 12 true (edge ForkSavingsGroup0.g1) 11
    ForkSavingsGroup0.site000Labels ForkSavingsGroup0.site000Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed0s0)⟩

def g22 : Edges 17 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g23 : Edges 13 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g24 : Edges 3 := []

def g25 : Edges 11 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g26 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

def g27 : Edges 4 := [(1,0), (2,0), (2,3)]

theorem boundg27 : Universal (edge g27) 4 :=
  LeafCertificates.relabel g27 PortBatch.g8 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g26p4 : Rule (edge g26) :=
  labelled_rule g26 g10 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg10) (by exact @boundg27) (by decide) (by decide)

def g28 : Edges 6 := [(1,0), (2,0), (2,3), (4,2), (5,4)]

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g13 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g28p4 : Rule (edge g28) :=
  labelled_rule g28 g2 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg27) (by decide) (by decide)

def g29 : Edges 5 := [(1,0), (2,0), (2,3), (4,2)]

theorem boundg29 : Universal (edge g29) 5 :=
  LeafCertificates.relabel g29 PortBatch.g314 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g28p5 : Rule (edge g28) :=
  labelled_rule g28 g3 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg3) (by exact @boundg29) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 6 :=
  by_window ([g28p2, g28p4, g28p5] : List (Rule (edge g28))).get 6 0 3 (by decide) (by decide)

def g26p5 : Rule (edge g26) :=
  labelled_rule g26 g3 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg28) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 8 :=
  by_window ([g26p4, g26p5] : List (Rule (edge g26))).get 8 0 4 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 3 :=
  LeafCertificates.relabel g24 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g26 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg26) (by exact @boundg24) (by decide) (by decide)

def g30 : Edges 6 := [(1,2), (3,1), (4,3), (5,3)]

def g31 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg30 : Universal (edge g30) 6 :=
  LeafCertificates.relabel g30 PortBatch.g306 ([5, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

theorem boundg31 : Universal (edge g31) 6 :=
  LeafCertificates.relabel g31 g8 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g30 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 6 (by exact @boundg30) (by exact @boundg31) (by decide) (by decide)

def g32 : Edges 3 := [(1,0), (2,0)]

def g33 : Edges 7 := [(0,2), (1,0), (2,3), (2,4), (2,5)]

theorem boundg32 : Universal (edge g32) 4 :=
  LeafCertificates.relabel g32 g20 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 PortBatch.g304 ([0, 5, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g25p6 : Rule (edge g25) :=
  labelled_rule g25 g32 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg32) (by exact @boundg33) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 14 :=
  by_window ([g25p2, g25p0, g25p6] : List (Rule (edge g25))).get 14 4 3 (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 14 :=
  combine_pieces g23 g25 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg25) (by exact @boundg10) (by decide) (by decide)

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g23 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 3 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

def g34 : Edges 16 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g23 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 2 (by exact @boundg23) (by exact @boundg10) (by decide) (by decide)

def g35 : Edges 11 := [(0,1), (1,4), (1,5), (2,1), (3,1), (6,7), (8,6), (9,8), (10,8)]

theorem boundg35 : Universal (edge g35) 12 :=
  LeafCertificates.relabel g35 PortBatch.g461 ([8, 6, 9, 10, 5, 7, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg461) (by decide)

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g35 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg35) (by exact @boundg31) (by decide) (by decide)

def g36 : Edges 15 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (13,12), (14,12)]

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g23 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

def g37 : Edges 10 := [(0,1), (1,4), (2,1), (3,1), (5,6), (7,5), (8,7), (9,7)]

def g38 : Edges 5 := [(0,1), (1,4), (2,1), (3,1)]

def g39 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg38 : Universal (edge g38) 7 :=
  LeafCertificates.relabel g38 PortPilot.g3 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg39 : Universal (edge g39) 6 :=
  LeafCertificates.relabel g39 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg37 : Universal (edge g37) 11 :=
  combine_pieces g37 g38 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 6 (by exact @boundg38) (by exact @boundg39) (by decide) (by decide)

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g37 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg37) (by exact @boundg31) (by decide) (by decide)

def g40 : Edges 14 := [(0,5), (1,0), (1,2), (3,2), (4,2), (5,6), (5,7), (5,8), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g40p2 : Rule (edge g40) :=
  labelled_rule g40 g23 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg23) (by exact @boundg3) (by decide) (by decide)

def g41 : Edges 9 := [(0,1), (2,1), (3,1), (4,5), (6,4), (7,6), (8,6)]

def g42 : Edges 4 := [(0,1), (2,1), (3,1)]

theorem boundg42 : Universal (edge g42) 6 :=
  LeafCertificates.relabel g42 g31 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

theorem boundg41 : Universal (edge g41) 10 :=
  combine_pieces g41 g42 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg42) (by exact @boundg39) (by decide) (by decide)

def g40p0 : Rule (edge g40) :=
  labelled_rule g40 g41 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg41) (by exact @boundg31) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 20 :=
  by_window ([g40p2, g40p0] : List (Rule (edge g40))).get 20 10 0 (by decide) (by decide)

def g36p5 : Rule (edge g36) :=
  labelled_rule g36 g40 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg40) (by exact @boundg3) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 22 :=
  by_window ([g36p2, g36p0, g36p5] : List (Rule (edge g36))).get 22 11 0 (by decide) (by decide)

def g34p5 : Rule (edge g34) :=
  labelled_rule g34 g36 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg36) (by exact @boundg3) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 24 :=
  by_window ([g34p2, g34p0, g34p5] : List (Rule (edge g34))).get 24 12 0 (by decide) (by decide)

def g22p5 : Rule (edge g22) :=
  labelled_rule g22 g34 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg34) (by exact @boundg3) (by decide) (by decide)

theorem proofr1s0 : Universal (edge g22) 30 :=
  by_window ([g22p2, g22p5] : List (Rule (edge g22))).get 30 14 0 (by decide) (by decide)

theorem fixed1s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g10) 0 1 false) 30 :=
  SingleCatalog.placed _ g22 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr1s0) (by decide)

def cell1s1 : ShortWindow.Cell := ⟨1,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 8 false (edge ForkSavingsGroup0.g10) 0
    ForkSavingsGroup0.site001Labels ForkSavingsGroup0.site001Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed1s0)⟩

def g43 : Edges 17 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g44 : Edges 13 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g45 : Edges 11 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g46 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7)]

def g47 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7)]

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g27 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg27) (by exact @boundg24) (by decide) (by decide)

def g48 : Edges 3 := [(1,2)]

theorem boundg48 : Universal (edge g48) 3 :=
  LeafCertificates.relabel g48 g14 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g48 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 6 (by exact @boundg48) (by exact @boundg31) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 11 :=
  by_window ([g47p2, g47p0] : List (Rule (edge g47))).get 11 3 3 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 11 :=
  combine_pieces g46 g47 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg47) (by exact @boundg10) (by decide) (by decide)

def g45p8 : Rule (edge g45) :=
  labelled_rule g45 g3 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

def g45p6 : Rule (edge g45) :=
  labelled_rule g45 g20 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg20) (by exact @boundg33) (by decide) (by decide)

def g49 : Edges 6 := [(1,2), (3,1), (3,4), (3,5)]

theorem boundg49 : Universal (edge g49) 7 :=
  LeafCertificates.relabel g49 PendantCases.g656 ([3, 1, 2, 0, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg656) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g49 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 6 (by exact @boundg49) (by exact @boundg31) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 15 :=
  by_window ([g45p8, g45p6, g45p0] : List (Rule (edge g45))).get 15 0 6 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 15 :=
  combine_pieces g44 g45 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg45) (by exact @boundg10) (by decide) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g44 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 3 (by exact @boundg44) (by exact @boundg24) (by decide) (by decide)

def g50 : Edges 16 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (13,14), (13,15)]

noncomputable def middle0grade : Fin 16 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g50) 25 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g50) middle0grade 25 12 15 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,11,false,0), (14,13,true,0), (15,13,true,0), (12,11,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g50) (edge g2) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g51 : Edges 15 := [(0,6), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (12,13), (12,14)]

def g52 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g53 : Edges 5 := [(0,3), (0,4), (1,0), (2,0)]

def g54 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6)]

def g55 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6)]

def g56 : Edges 3 := [(1,0), (1,2)]

theorem boundg56 : Universal (edge g56) 4 :=
  LeafCertificates.relabel g56 g32 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg32) (by decide)

def g55p1 : Rule (edge g55) :=
  labelled_rule g55 g56 g24 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    4 3 (by exact @boundg56) (by exact @boundg24) (by decide) (by decide)

def g57 : Edges 2 := [(0,1)]

theorem boundg57 : Universal (edge g57) 2 :=
  LeafCertificates.relabel g57 g13 ([1, 0]).get false (by decide) (by decide) (by exact @boundg13) (by decide)

def g55p0 : Rule (edge g55) :=
  labelled_rule g55 g57 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 6 (by exact @boundg57) (by exact @boundg31) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 10 :=
  by_window ([g55p1, g55p0] : List (Rule (edge g55))).get 10 2 3 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  combine_pieces g54 g55 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg55) (by exact @boundg10) (by decide) (by decide)

def g52p7 : Rule (edge g52) :=
  labelled_rule g52 g3 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg54) (by decide) (by decide)

def g58 : Edges 6 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg58 : Universal (edge g58) 7 :=
  LeafCertificates.relabel g58 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g52p5 : Rule (edge g52) :=
  labelled_rule g52 g20 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg20) (by exact @boundg58) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 14 :=
  by_window ([g52p7, g52p5] : List (Rule (edge g52))).get 14 0 7 (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 7 :=
  LeafCertificates.relabel g53 PortBatch.g90 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg51 : Universal (edge g51) 17 :=
  combine_pieces g51 g52 g53 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 7 (by exact @boundg52) (by exact @boundg53) (by decide) (by decide)

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g3 g51 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg3) (by exact @boundg51) (by decide) (by decide)

def g50p2 : Rule (edge g50) :=
  labelled_rule g50 g44 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 2 (by exact @boundg44) (by exact @boundg10) (by decide) (by decide)

def g59 : Edges 11 := [(0,1), (1,4), (1,5), (2,1), (3,1), (6,7), (8,6), (8,9), (8,10)]

def g60 : Edges 6 := [(0,1), (1,4), (1,5), (2,1), (3,1)]

def g61 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg60 : Universal (edge g60) 9 :=
  LeafCertificates.relabel g60 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg61 : Universal (edge g61) 7 :=
  LeafCertificates.relabel g61 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg59 : Universal (edge g59) 13 :=
  combine_pieces g59 g60 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg60) (by exact @boundg61) (by decide) (by decide)

def g50p0 : Rule (edge g50) :=
  labelled_rule g50 g59 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 6 (by exact @boundg59) (by exact @boundg31) (by decide) (by decide)

def g62 : Edges 15 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14)]

noncomputable def middle1grade : Fin 15 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g62) 23 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g62) middle1grade 23 11 15 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (12,11,false,0), (9,7,true,0), (13,12,true,0), (14,12,true,0), (10,7,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g62) (edge g2) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g63 : Edges 14 := [(0,6), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12), (11,13)]

def g64 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5), (6,7), (6,8)]

def g65 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg65 : Universal (edge g65) 8 :=
  LeafCertificates.relabel g65 PendantCorners06.g118 ([1, 0, 5, 6, 7, 4, 2, 3]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg118) (by decide)

def g64p6 : Rule (edge g64) :=
  labelled_rule g64 g3 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg65) (by decide) (by decide)

def g64p0 : Rule (edge g64) :=
  labelled_rule g64 g8 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg8) (by exact @boundg31) (by decide) (by decide)

def g66 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg66 : Universal (edge g66) 7 :=
  LeafCertificates.relabel g66 g38 ([4, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

def g64p5 : Rule (edge g64) :=
  labelled_rule g64 g20 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg20) (by exact @boundg66) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 13 :=
  by_window ([g64p6, g64p0, g64p5] : List (Rule (edge g64))).get 13 0 6 (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 16 :=
  combine_pieces g63 g64 g53 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 7 (by exact @boundg64) (by exact @boundg53) (by decide) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g3 g63 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg63) (by decide) (by decide)

def g67 : Edges 12 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8), (9,10), (9,11)]

def g68 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9)]

def g69 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

def g70 : Edges 7 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

theorem boundg70 : Universal (edge g70) 10 :=
  LeafCertificates.relabel g70 PortBatch.g843 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg69 : Universal (edge g69) 10 :=
  combine_pieces g69 g70 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg70) (by exact @boundg10) (by decide) (by decide)

def g68p7 : Rule (edge g68) :=
  labelled_rule g68 g3 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg69) (by decide) (by decide)

def g71 : Edges 5 := [(2,1), (2,3), (2,4)]

theorem boundg71 : Universal (edge g71) 6 :=
  LeafCertificates.relabel g71 PortBatch.g446 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g68p0 : Rule (edge g68) :=
  labelled_rule g68 g71 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 6 (by exact @boundg71) (by exact @boundg31) (by decide) (by decide)

def g72 : Edges 6 := [(0,2), (1,0), (2,3), (2,4), (2,5)]

theorem boundg72 : Universal (edge g72) 8 :=
  LeafCertificates.relabel g72 PortBatch.g119 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g68p6 : Rule (edge g68) :=
  labelled_rule g68 g20 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg20) (by exact @boundg72) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 14 :=
  by_window ([g68p7, g68p0, g68p6] : List (Rule (edge g68))).get 14 0 6 (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 14 :=
  combine_pieces g67 g68 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg68) (by exact @boundg10) (by decide) (by decide)

def g62p2 : Rule (edge g62) :=
  labelled_rule g62 g67 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 2 (by exact @boundg67) (by exact @boundg10) (by decide) (by decide)

def g73 : Edges 10 := [(0,1), (1,4), (1,5), (2,1), (3,1), (7,6), (7,8), (7,9)]

theorem boundg73 : Universal (edge g73) 12 :=
  combine_pieces g73 g60 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg60) (by exact @boundg8) (by decide) (by decide)

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g73 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 6 (by exact @boundg73) (by exact @boundg31) (by decide) (by decide)

def g74 : Edges 14 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13)]

def g75 : Edges 11 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8), (9,10)]

def g76 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8)]

def g77 : Edges 4 := [(2,1), (2,3)]

theorem boundg77 : Universal (edge g77) 4 :=
  LeafCertificates.relabel g77 PortBatch.g550 ([0, 2, 1, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g76p0 : Rule (edge g76) :=
  labelled_rule g76 g77 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg77) (by exact @boundg31) (by decide) (by decide)

def g76p6 : Rule (edge g76) :=
  labelled_rule g76 g57 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg57) (by exact @boundg72) (by decide) (by decide)

def g78 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

theorem boundg78 : Universal (edge g78) 10 :=
  combine_pieces g78 g70 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

def g76p7 : Rule (edge g76) :=
  labelled_rule g76 g3 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg78) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 12 :=
  by_window ([g76p0, g76p6, g76p7] : List (Rule (edge g76))).get 12 0 6 (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 12 :=
  combine_pieces g75 g76 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg76) (by exact @boundg10) (by decide) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g75 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 2 (by exact @boundg75) (by exact @boundg10) (by decide) (by decide)

def g79 : Edges 9 := [(0,1), (1,4), (1,5), (2,1), (3,1), (7,6), (7,8)]

theorem boundg79 : Universal (edge g79) 10 :=
  combine_pieces g79 g60 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @boundg60) (by exact @boundg56) (by decide) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g79 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg79) (by exact @boundg31) (by decide) (by decide)

def g80 : Edges 13 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12)]

def g80p2 : Rule (edge g80) :=
  labelled_rule g80 g75 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg75) (by exact @boundg2) (by decide) (by decide)

def g81 : Edges 8 := [(0,1), (1,4), (2,1), (3,1), (6,5), (6,7)]

theorem boundg81 : Universal (edge g81) 9 :=
  LeafCertificates.relabel g81 PortBatch.g320 ([2, 1, 3, 4, 5, 6, 0, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg320) (by decide)

def g80p0 : Rule (edge g80) :=
  labelled_rule g80 g81 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7]).get
    9 6 (by exact @boundg81) (by exact @boundg31) (by decide) (by decide)

def g82 : Edges 12 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (11,10)]

def g83 : Edges 10 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8)]

def g84 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6)]

def g85 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg85 : Universal (edge g85) 4 :=
  LeafCertificates.relabel g85 g11 ([2, 3, 1, 0]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g85 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg85) (by exact @boundg24) (by decide) (by decide)

def g86 : Edges 3 := [(2,1)]

theorem boundg86 : Universal (edge g86) 3 :=
  LeafCertificates.relabel g86 g48 ([0, 2, 1]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g86 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 6 (by exact @boundg86) (by exact @boundg31) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 11 :=
  by_window ([g84p2, g84p0] : List (Rule (edge g84))).get 11 3 3 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 11 :=
  combine_pieces g83 g84 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg84) (by exact @boundg10) (by decide) (by decide)

def g82p2 : Rule (edge g82) :=
  labelled_rule g82 g83 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg83) (by exact @boundg2) (by decide) (by decide)

def g87 : Edges 7 := [(0,1), (1,4), (2,1), (3,1), (6,5)]

theorem boundg87 : Universal (edge g87) 7 :=
  LeafCertificates.relabel g87 PortPilot.g9 ([2, 1, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g87 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6]).get
    7 6 (by exact @boundg87) (by exact @boundg31) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 17 :=
  by_window ([g82p2, g82p0] : List (Rule (edge g82))).get 17 7 1 (by decide) (by decide)

def g80p12 : Rule (edge g80) :=
  labelled_rule g80 g82 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ())]).get
    17 0 (by exact @boundg82) (by exact @boundg3) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 18 :=
  by_window ([g80p2, g80p0, g80p12] : List (Rule (edge g80))).get 18 9 0 (by decide) (by decide)

def g74p5 : Rule (edge g74) :=
  labelled_rule g74 g80 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg80) (by exact @boundg3) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 20 :=
  by_window ([g74p2, g74p0, g74p5] : List (Rule (edge g74))).get 20 10 0 (by decide) (by decide)

def g62p13 : Rule (edge g62) :=
  labelled_rule g62 g74 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inr ()), .inl 13]).get
    20 0 (by exact @boundg74) (by exact @boundg3) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 23 :=
  ScoreSeed.by_scores ([g62p1, g62p2, g62p0, g62p13] : List (Rule (edge g62))).get 23 11 15 (by decide) middle1

def g50p12 : Rule (edge g50) :=
  labelled_rule g50 g62 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg62) (by exact @boundg3) (by decide) (by decide)

def g88 : Edges 12 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10)]

def g89 : Edges 11 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10)]

def g90 : Edges 8 := [(0,4), (1,0), (4,5), (4,6), (4,7)]

theorem boundg90 : Universal (edge g90) 8 :=
  LeafCertificates.relabel g90 g65 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg65) (by decide)

def g89p2 : Rule (edge g89) :=
  labelled_rule g89 g90 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @boundg90) (by exact @boundg10) (by decide) (by decide)

def g91 : Edges 10 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9)]

def g91p2 : Rule (edge g91) :=
  labelled_rule g91 g90 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg90) (by exact @boundg2) (by decide) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g38 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @boundg38) (by exact @boundg31) (by decide) (by decide)

def g92 : Edges 9 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8)]

noncomputable def middle2grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g92) 13 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g92) middle2grade 13 6 8 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (6,0,true,0), (7,6,true,0), (8,6,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g92) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93 : Edges 7 := [(0,4), (1,0), (4,5), (4,6)]

theorem boundg93 : Universal (edge g93) 7 :=
  LeafCertificates.relabel g93 PendantCorners06.g63 ([1, 4, 2, 3, 0, 5, 6]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg63) (by decide)

def g92p2 : Rule (edge g92) :=
  labelled_rule g92 g93 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg93) (by exact @boundg2) (by decide) (by decide)

def g94 : Edges 8 := [(0,5), (1,4), (2,1), (3,1), (5,6), (5,7)]

theorem boundg94 : Universal (edge g94) 9 :=
  LeafCertificates.relabel g94 PortBatch.g443 ([5, 0, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg443) (by decide)

def g92p1 : Rule (edge g92) :=
  labelled_rule g92 g3 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg3) (by exact @boundg94) (by decide) (by decide)

def g95 : Edges 8 := [(0,5), (1,0), (1,2), (3,2), (4,2), (5,6), (5,7)]

def g95p2 : Rule (edge g95) :=
  labelled_rule g95 g93 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg93) (by exact @boundg3) (by decide) (by decide)

def g95p0 : Rule (edge g95) :=
  labelled_rule g95 g42 g20 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    6 4 (by exact @boundg42) (by exact @boundg20) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 12 :=
  by_window ([g95p2, g95p0] : List (Rule (edge g95))).get 12 6 0 (by decide) (by decide)

def g92p5 : Rule (edge g92) :=
  labelled_rule g92 g95 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg95) (by exact @boundg3) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 13 :=
  ScoreSeed.by_scores ([g92p2, g92p1, g92p5] : List (Rule (edge g92))).get 13 6 8 (by decide) middle2

def g91p7 : Rule (edge g91) :=
  labelled_rule g91 g92 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8]).get
    13 0 (by exact @boundg92) (by exact @boundg3) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 14 :=
  by_window ([g91p2, g91p0, g91p7] : List (Rule (edge g91))).get 14 7 0 (by decide) (by decide)

def g89p5 : Rule (edge g89) :=
  labelled_rule g89 g91 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg91) (by exact @boundg3) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 16 :=
  by_window ([g89p2, g89p5] : List (Rule (edge g89))).get 16 8 0 (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 16 :=
  combine_pieces g88 g89 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    16 1 (by exact @boundg89) (by exact @boundg2) (by decide) (by decide)

def g50p11 : Rule (edge g50) :=
  labelled_rule g50 g20 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 16 (by exact @boundg20) (by exact @boundg88) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 25 :=
  ScoreSeed.by_scores ([g50p1, g50p2, g50p0, g50p12, g50p11] : List (Rule (edge g50))).get 25 12 15 (by decide) middle0

def g43p5 : Rule (edge g43) :=
  labelled_rule g43 g50 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg50) (by exact @boundg3) (by decide) (by decide)

theorem proofr1s1 : Universal (edge g43) 30 :=
  by_window ([g43p2, g43p5] : List (Rule (edge g43))).get 30 15 0 (by decide) (by decide)

theorem fixed1s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g10) 0 1 true) 30 :=
  SingleCatalog.placed _ g43 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr1s1) (by decide)

def cell1s0 : ShortWindow.Cell := ⟨1,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 8 false (edge ForkSavingsGroup0.g10) 0
    ForkSavingsGroup0.site001Labels ForkSavingsGroup0.site001Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed1s1)⟩

def g96 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g97 : Edges 13 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g98 : Edges 11 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g99 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg99 : Universal (edge g99) 8 :=
  LeafCertificates.relabel g99 g6 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg6) (by decide)

def g98p2 : Rule (edge g98) :=
  labelled_rule g98 g99 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg99) (by exact @boundg24) (by decide) (by decide)

def g100 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg100 : Universal (edge g100) 6 :=
  LeafCertificates.relabel g100 g71 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg71) (by decide)

def g98p0 : Rule (edge g98) :=
  labelled_rule g98 g39 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 6 (by exact @boundg39) (by exact @boundg100) (by decide) (by decide)

def g101 : Edges 7 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

def g102 : Edges 6 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

def g102p2 : Rule (edge g102) :=
  labelled_rule g102 g57 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg57) (by exact @boundg24) (by decide) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g3 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg3) (by exact @boundg100) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 8 :=
  by_window ([g102p2, g102p0] : List (Rule (edge g102))).get 8 0 3 (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 8 :=
  combine_pieces g101 g102 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @boundg102) (by exact @boundg2) (by decide) (by decide)

def g98p6 : Rule (edge g98) :=
  labelled_rule g98 g32 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg32) (by exact @boundg101) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 14 :=
  by_window ([g98p2, g98p0, g98p6] : List (Rule (edge g98))).get 14 4 3 (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 14 :=
  combine_pieces g97 g98 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg98) (by exact @boundg10) (by decide) (by decide)

def g96p2 : Rule (edge g96) :=
  labelled_rule g96 g24 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 14 (by exact @boundg24) (by exact @boundg97) (by decide) (by decide)

def g103 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g104 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

theorem boundg104 : Universal (edge g104) 11 :=
  LeafCertificates.relabel g104 PendantCases.g671 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

theorem boundg103 : Universal (edge g103) 13 :=
  combine_pieces g103 g104 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg104) (by exact @boundg31) (by decide) (by decide)

def g96p0 : Rule (edge g96) :=
  labelled_rule g96 g39 g103 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg39) (by exact @boundg103) (by decide) (by decide)

def g105 : Edges 14 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13)]

def g106 : Edges 10 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (8,9)]

def g107 : Edges 8 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7)]

def g108 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg108 : Universal (edge g108) 4 :=
  LeafCertificates.relabel g108 g85 ([2, 3, 0, 1]).get true (by decide) (by decide) (by exact @boundg85) (by decide)

def g107p2 : Rule (edge g107) :=
  labelled_rule g107 g108 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg108) (by exact @boundg24) (by decide) (by decide)

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g57 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg57) (by exact @boundg100) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 10 :=
  by_window ([g107p2, g107p0] : List (Rule (edge g107))).get 10 2 3 (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 10 :=
  combine_pieces g106 g107 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg107) (by exact @boundg10) (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g24 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @boundg24) (by exact @boundg106) (by decide) (by decide)

def g109 : Edges 13 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g110 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g111 : Edges 8 := [(0,1), (0,4), (4,5), (4,6), (4,7)]

theorem boundg111 : Universal (edge g111) 8 :=
  combine_pieces g111 g102 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg102) (by exact @boundg10) (by decide) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g24 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg24) (by exact @boundg111) (by decide) (by decide)

def g110p0 : Rule (edge g110) :=
  labelled_rule g110 g3 g103 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg103) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 16 :=
  by_window ([g110p2, g110p0] : List (Rule (edge g110))).get 16 0 8 (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 16 :=
  combine_pieces g109 g110 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    16 1 (by exact @boundg110) (by exact @boundg2) (by decide) (by decide)

def g105p12 : Rule (edge g105) :=
  labelled_rule g105 g3 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 16 (by exact @boundg3) (by exact @boundg109) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 20 :=
  by_window ([g105p2, g105p12] : List (Rule (edge g105))).get 20 0 10 (by decide) (by decide)

def g96p14 : Rule (edge g96) :=
  labelled_rule g96 g10 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg10) (by exact @boundg105) (by decide) (by decide)

theorem targetg96at30 : Universal (edge g96) 30 :=
  by_window ([g96p2, g96p0, g96p14] : List (Rule (edge g96))).get 30 2 13 (by decide) (by decide)

theorem fixed2s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 1 false) 30 :=
  SingleCatalog.placed _ g96 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg96at30) (by decide)

def cell2s0 : ShortWindow.Cell := ⟨2,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 12 true (edge ForkSavingsGroup0.g28) 0
    ForkSavingsGroup0.site002Labels ForkSavingsGroup0.site002Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed2s0)⟩

def g112 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g113 : Edges 13 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g114 : Edges 11 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g115 : Edges 10 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7)]

theorem boundg115 : Universal (edge g115) 10 :=
  LeafCertificates.relabel g115 g106 ([0, 1, 4, 5, 6, 7, 8, 9, 2, 3]).get false (by decide) (by decide) (by exact @boundg106) (by decide)

def g114p8 : Rule (edge g114) :=
  labelled_rule g114 g3 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg115) (by decide) (by decide)

def g114p0 : Rule (edge g114) :=
  labelled_rule g114 g61 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg61) (by exact @boundg100) (by decide) (by decide)

def g114p6 : Rule (edge g114) :=
  labelled_rule g114 g20 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg20) (by exact @boundg101) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 15 :=
  by_window ([g114p8, g114p0, g114p6] : List (Rule (edge g114))).get 15 0 6 (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 15 :=
  combine_pieces g113 g114 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg114) (by exact @boundg10) (by decide) (by decide)

def g112p2 : Rule (edge g112) :=
  labelled_rule g112 g24 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 15 (by exact @boundg24) (by exact @boundg113) (by decide) (by decide)

def g116 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13)]

theorem boundg116 : Universal (edge g116) 20 :=
  combine_pieces g116 g105 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg105) (by exact @boundg10) (by decide) (by decide)

def g112p14 : Rule (edge g112) :=
  labelled_rule g112 g3 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg116) (by decide) (by decide)

theorem targetg112at30 : Universal (edge g112) 30 :=
  by_window ([g112p2, g112p14] : List (Rule (edge g112))).get 30 0 15 (by decide) (by decide)

theorem fixed2s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 1 true) 30 :=
  SingleCatalog.placed _ g112 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg112at30) (by decide)

def cell2s1 : ShortWindow.Cell := ⟨2,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 12 true (edge ForkSavingsGroup0.g28) 0
    ForkSavingsGroup0.site002Labels ForkSavingsGroup0.site002Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed2s1)⟩

def g117 : Edges 17 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g118 : Edges 12 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg118 : Universal (edge g118) 14 :=
  combine_pieces g118 g25 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg25) (by exact @boundg2) (by decide) (by decide)

def g117p2 : Rule (edge g117) :=
  labelled_rule g117 g118 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 4 (by exact @boundg118) (by exact @boundg9) (by decide) (by decide)

def g119 : Edges 16 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g119p2 : Rule (edge g119) :=
  labelled_rule g119 g118 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 3 (by exact @boundg118) (by exact @boundg24) (by decide) (by decide)

def g120 : Edges 15 := [(0,6), (1,0), (1,2), (2,4), (2,5), (3,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (13,12), (14,12)]

def g120p2 : Rule (edge g120) :=
  labelled_rule g120 g118 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 2 (by exact @boundg118) (by exact @boundg10) (by decide) (by decide)

def g121 : Edges 10 := [(0,1), (1,3), (1,4), (2,1), (5,6), (7,5), (8,7), (9,7)]

def g122 : Edges 5 := [(0,1), (1,3), (1,4), (2,1)]

theorem boundg122 : Universal (edge g122) 7 :=
  LeafCertificates.relabel g122 g53 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg53) (by decide)

theorem boundg121 : Universal (edge g121) 11 :=
  combine_pieces g121 g122 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 6 (by exact @boundg122) (by exact @boundg39) (by decide) (by decide)

def g120p0 : Rule (edge g120) :=
  labelled_rule g120 g121 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg121) (by exact @boundg31) (by decide) (by decide)

def g123 : Edges 14 := [(0,5), (1,0), (1,2), (2,4), (3,2), (5,6), (5,7), (5,8), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g123p2 : Rule (edge g123) :=
  labelled_rule g123 g118 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg118) (by exact @boundg2) (by decide) (by decide)

def g124 : Edges 9 := [(0,1), (1,3), (2,1), (4,5), (6,4), (7,6), (8,6)]

def g125 : Edges 4 := [(0,1), (1,3), (2,1)]

theorem boundg125 : Universal (edge g125) 5 :=
  LeafCertificates.relabel g125 PortPilot.g16 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg124 : Universal (edge g124) 10 :=
  combine_pieces g124 g125 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    5 6 (by exact @boundg125) (by exact @boundg39) (by decide) (by decide)

def g123p0 : Rule (edge g123) :=
  labelled_rule g123 g124 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg124) (by exact @boundg31) (by decide) (by decide)

def g126 : Edges 13 := [(0,4), (1,0), (1,2), (3,2), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g126p2 : Rule (edge g126) :=
  labelled_rule g126 g118 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg118) (by exact @boundg3) (by decide) (by decide)

def g127 : Edges 8 := [(0,1), (2,1), (3,4), (5,3), (6,5), (7,5)]

def g128 : Edges 3 := [(0,1), (2,1)]

theorem boundg128 : Universal (edge g128) 4 :=
  LeafCertificates.relabel g128 g56 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg56) (by decide)

theorem boundg127 : Universal (edge g127) 9 :=
  combine_pieces g127 g128 g39 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg128) (by exact @boundg39) (by decide) (by decide)

def g126p0 : Rule (edge g126) :=
  labelled_rule g126 g127 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 6 (by exact @boundg127) (by exact @boundg31) (by decide) (by decide)

def g129 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g130 : Edges 8 := [(2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g131 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg131 : Universal (edge g131) 8 :=
  LeafCertificates.relabel g131 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg130 : Universal (edge g130) 8 :=
  combine_pieces g130 g131 g13 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg131) (by exact @boundg13) (by decide) (by decide)

def g129p1 : Rule (edge g129) :=
  labelled_rule g129 g3 g130 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg130) (by decide) (by decide)

def g132 : Edges 5 := [(1,0), (1,2), (3,2)]

def g133 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg133 : Universal (edge g133) 4 :=
  LeafCertificates.relabel g133 g27 ([3, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg132 : Universal (edge g132) 5 :=
  combine_pieces g132 g133 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg133) (by exact @boundg2) (by decide) (by decide)

def g129p4 : Rule (edge g129) :=
  labelled_rule g129 g32 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg132) (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 12 :=
  by_window ([g129p1, g129p4] : List (Rule (edge g129))).get 12 0 5 (by decide) (by decide)

def g126p4 : Rule (edge g126) :=
  labelled_rule g126 g129 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg129) (by exact @boundg24) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 18 :=
  by_window ([g126p2, g126p0, g126p4] : List (Rule (edge g126))).get 18 9 0 (by decide) (by decide)

def g123p4 : Rule (edge g123) :=
  labelled_rule g123 g126 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg126) (by exact @boundg3) (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 20 :=
  by_window ([g123p2, g123p0, g123p4] : List (Rule (edge g123))).get 20 10 0 (by decide) (by decide)

def g120p4 : Rule (edge g120) :=
  labelled_rule g120 g123 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg123) (by exact @boundg3) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 22 :=
  by_window ([g120p2, g120p0, g120p4] : List (Rule (edge g120))).get 22 11 0 (by decide) (by decide)

def g119p4 : Rule (edge g119) :=
  labelled_rule g119 g120 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg120) (by exact @boundg3) (by decide) (by decide)

def g134 : Edges 11 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,7), (8,6), (9,8), (10,8)]

theorem boundg134 : Universal (edge g134) 12 :=
  LeafCertificates.relabel g134 PortBatch.g399 ([9, 6, 10, 5, 7, 8, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg399) (by decide)

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g134 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg134) (by exact @boundg31) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 25 :=
  by_window ([g119p2, g119p4, g119p0] : List (Rule (edge g119))).get 25 12 0 (by decide) (by decide)

def g117p4 : Rule (edge g117) :=
  labelled_rule g117 g119 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg119) (by exact @boundg3) (by decide) (by decide)

theorem proofr3s0 : Universal (edge g117) 30 :=
  by_window ([g117p2, g117p4] : List (Rule (edge g117))).get 30 14 0 (by decide) (by decide)

theorem fixed3s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g45) 0 1 false) 30 :=
  SingleCatalog.placed _ g117 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr3s0) (by decide)

def cell3s1 : ShortWindow.Cell := ⟨3,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 8 false (edge ForkSavingsGroup0.g45) 0
    ForkSavingsGroup0.site003Labels ForkSavingsGroup0.site003Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed3s0)⟩

def g135 : Edges 17 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g136 : Edges 12 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (7,8), (9,7), (9,10), (9,11)]

theorem boundg136 : Universal (edge g136) 15 :=
  combine_pieces g136 g45 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g135p2 : Rule (edge g135) :=
  labelled_rule g135 g136 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 4 (by exact @boundg136) (by exact @boundg9) (by decide) (by decide)

def g137 : Edges 16 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g137p2 : Rule (edge g137) :=
  labelled_rule g137 g136 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 3 (by exact @boundg136) (by exact @boundg24) (by decide) (by decide)

def g138 : Edges 15 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (13,14)]

def g139 : Edges 10 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,7), (8,6), (8,9)]

def g140 : Edges 6 := [(0,1), (1,3), (1,4), (1,5), (2,1)]

theorem boundg140 : Universal (edge g140) 9 :=
  LeafCertificates.relabel g140 g60 ([4, 1, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg60) (by decide)

theorem boundg139 : Universal (edge g139) 10 :=
  combine_pieces g139 g140 g108 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg140) (by exact @boundg108) (by decide) (by decide)

def g138p0 : Rule (edge g138) :=
  labelled_rule g138 g139 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 6 (by exact @boundg139) (by exact @boundg31) (by decide) (by decide)

def g141 : Edges 11 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (7,8), (9,7), (9,10)]

def g142 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (8,9)]

def g142p6 : Rule (edge g142) :=
  labelled_rule g142 g57 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg57) (by exact @boundg33) (by decide) (by decide)

def g143 : Edges 5 := [(1,2), (3,1), (3,4)]

theorem boundg143 : Universal (edge g143) 5 :=
  LeafCertificates.relabel g143 PortBatch.g518 ([4, 0, 3, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g142p0 : Rule (edge g142) :=
  labelled_rule g142 g143 g31 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 6 (by exact @boundg143) (by exact @boundg31) (by decide) (by decide)

def g144 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (7,8)]

def g145 : Edges 5 := [(1,0), (1,2), (3,1), (3,4)]

theorem boundg145 : Universal (edge g145) 5 :=
  LeafCertificates.relabel g145 PortBatch.g358 ([3, 0, 4, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g144p1 : Rule (edge g144) :=
  labelled_rule g144 g145 g24 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg145) (by exact @boundg24) (by decide) (by decide)

def g144p5 : Rule (edge g144) :=
  labelled_rule g144 g57 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 7 (by exact @boundg57) (by exact @boundg58) (by decide) (by decide)

def g144p0 : Rule (edge g144) :=
  labelled_rule g144 g108 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg108) (by exact @boundg31) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 11 :=
  by_window ([g144p1, g144p5, g144p0] : List (Rule (edge g144))).get 11 2 3 (by decide) (by decide)

def g142p1 : Rule (edge g142) :=
  labelled_rule g142 g3 g144 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg3) (by exact @boundg144) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 13 :=
  by_window ([g142p6, g142p0, g142p1] : List (Rule (edge g142))).get 13 0 6 (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 13 :=
  combine_pieces g141 g142 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg142) (by exact @boundg2) (by decide) (by decide)

def g138p2 : Rule (edge g138) :=
  labelled_rule g138 g141 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 3 (by exact @boundg141) (by exact @boundg24) (by decide) (by decide)

def g146 : Edges 14 := [(0,6), (1,0), (1,2), (2,4), (2,5), (3,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (12,13)]

def g147 : Edges 9 := [(0,1), (1,3), (1,4), (2,1), (5,6), (7,5), (7,8)]

theorem boundg147 : Universal (edge g147) 9 :=
  LeafCertificates.relabel g147 PortBatch.g185 ([4, 3, 5, 6, 7, 0, 8, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg185) (by decide)

def g146p0 : Rule (edge g146) :=
  labelled_rule g146 g147 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 6 (by exact @boundg147) (by exact @boundg31) (by decide) (by decide)

def g146p2 : Rule (edge g146) :=
  labelled_rule g146 g141 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 2 (by exact @boundg141) (by exact @boundg10) (by decide) (by decide)

def g148 : Edges 13 := [(0,5), (1,0), (1,2), (2,4), (3,2), (5,6), (5,7), (5,8), (9,0), (9,10), (11,9), (11,12)]

def g149 : Edges 8 := [(0,1), (1,3), (2,1), (4,5), (6,4), (6,7)]

theorem boundg149 : Universal (edge g149) 8 :=
  combine_pieces g149 g125 g108 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg125) (by exact @boundg108) (by decide) (by decide)

def g148p0 : Rule (edge g148) :=
  labelled_rule g148 g149 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 6 (by exact @boundg149) (by exact @boundg31) (by decide) (by decide)

def g148p2 : Rule (edge g148) :=
  labelled_rule g148 g141 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 1 (by exact @boundg141) (by exact @boundg2) (by decide) (by decide)

def g150 : Edges 9 := [(1,0), (1,2), (2,4), (3,2), (5,0), (5,6), (7,5), (7,8)]

def g151 : Edges 8 := [(1,3), (2,1), (4,0), (4,5), (6,4), (6,7)]

def g152 : Edges 3 := [(0,2), (1,0)]

theorem boundg152 : Universal (edge g152) 3 :=
  LeafCertificates.relabel g152 PortPilot.g22 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg151 : Universal (edge g151) 8 :=
  combine_pieces g151 g145 g152 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg145) (by exact @boundg152) (by decide) (by decide)

def g150p1 : Rule (edge g150) :=
  labelled_rule g150 g3 g151 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg151) (by decide) (by decide)

def g153 : Edges 6 := [(1,0), (1,2), (2,4), (3,2)]

theorem boundg153 : Universal (edge g153) 6 :=
  LeafCertificates.relabel g153 PortBatch.g482 ([2, 1, 0, 3, 5, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg482) (by decide)

def g150p5 : Rule (edge g150) :=
  labelled_rule g150 g57 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg57) (by exact @boundg153) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 12 :=
  by_window ([g150p1, g150p5] : List (Rule (edge g150))).get 12 0 6 (by decide) (by decide)

def g148p5 : Rule (edge g148) :=
  labelled_rule g148 g150 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg150) (by exact @boundg24) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 18 :=
  by_window ([g148p0, g148p2, g148p5] : List (Rule (edge g148))).get 18 8 1 (by decide) (by decide)

def g146p4 : Rule (edge g146) :=
  labelled_rule g146 g148 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg148) (by exact @boundg3) (by decide) (by decide)

theorem boundg146 : Universal (edge g146) 20 :=
  by_window ([g146p0, g146p2, g146p4] : List (Rule (edge g146))).get 20 9 0 (by decide) (by decide)

def g138p4 : Rule (edge g138) :=
  labelled_rule g138 g146 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg146) (by exact @boundg3) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 23 :=
  by_window ([g138p0, g138p2, g138p4] : List (Rule (edge g138))).get 23 10 0 (by decide) (by decide)

def g137p14 : Rule (edge g137) :=
  labelled_rule g137 g138 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inr ()), .inl 14]).get
    23 0 (by exact @boundg138) (by exact @boundg3) (by decide) (by decide)

def g154 : Edges 11 := [(0,1), (1,3), (1,4), (1,5), (2,1), (6,7), (8,6), (8,9), (8,10)]

theorem boundg154 : Universal (edge g154) 13 :=
  combine_pieces g154 g140 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg140) (by exact @boundg61) (by decide) (by decide)

def g137p0 : Rule (edge g137) :=
  labelled_rule g137 g154 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 6 (by exact @boundg154) (by exact @boundg31) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 26 :=
  by_window ([g137p2, g137p14, g137p0] : List (Rule (edge g137))).get 26 13 0 (by decide) (by decide)

def g135p4 : Rule (edge g135) :=
  labelled_rule g135 g137 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg137) (by exact @boundg3) (by decide) (by decide)

theorem proofr3s1 : Universal (edge g135) 30 :=
  by_window ([g135p2, g135p4] : List (Rule (edge g135))).get 30 15 0 (by decide) (by decide)

theorem fixed3s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g45) 0 1 true) 30 :=
  SingleCatalog.placed _ g135 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr3s1) (by decide)

def cell3s0 : ShortWindow.Cell := ⟨3,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 8 false (edge ForkSavingsGroup0.g45) 0
    ForkSavingsGroup0.site003Labels ForkSavingsGroup0.site003Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed3s1)⟩

def g155 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g156 : Edges 12 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg156 : Universal (edge g156) 14 :=
  combine_pieces g156 g98 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg98) (by exact @boundg2) (by decide) (by decide)

def g155p2 : Rule (edge g155) :=
  labelled_rule g155 g9 g156 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 14 (by exact @boundg9) (by exact @boundg156) (by decide) (by decide)

def g157 : Edges 14 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13)]

def g158 : Edges 9 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0), (7,8)]

theorem boundg158 : Universal (edge g158) 10 :=
  combine_pieces g158 g107 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg107) (by exact @boundg2) (by decide) (by decide)

def g157p2 : Rule (edge g157) :=
  labelled_rule g157 g9 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 10 (by exact @boundg9) (by exact @boundg158) (by decide) (by decide)

def g159 : Edges 13 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g160 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g161 : Edges 7 := [(0,1), (0,3), (3,4), (3,5), (3,6)]

theorem boundg161 : Universal (edge g161) 8 :=
  LeafCertificates.relabel g161 g101 ([0, 1, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg101) (by decide)

def g160p2 : Rule (edge g160) :=
  labelled_rule g160 g9 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg9) (by exact @boundg161) (by decide) (by decide)

def g162 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g163 : Edges 7 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

theorem boundg163 : Universal (edge g163) 11 :=
  LeafCertificates.relabel g163 PendantCases.g660 ([5, 0, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg660) (by decide)

theorem boundg162 : Universal (edge g162) 13 :=
  combine_pieces g162 g163 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg163) (by exact @boundg31) (by decide) (by decide)

def g160p0 : Rule (edge g160) :=
  labelled_rule g160 g3 g162 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg162) (by decide) (by decide)

theorem boundg160 : Universal (edge g160) 17 :=
  by_window ([g160p2, g160p0] : List (Rule (edge g160))).get 17 0 8 (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 17 :=
  combine_pieces g159 g160 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    17 1 (by exact @boundg160) (by exact @boundg2) (by decide) (by decide)

def g157p12 : Rule (edge g157) :=
  labelled_rule g157 g3 g159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 17 (by exact @boundg3) (by exact @boundg159) (by decide) (by decide)

def g157p0 : Rule (edge g157) :=
  labelled_rule g157 g57 g162 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg57) (by exact @boundg162) (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 20 :=
  by_window ([g157p2, g157p12, g157p0] : List (Rule (edge g157))).get 20 0 10 (by decide) (by decide)

def g155p14 : Rule (edge g155) :=
  labelled_rule g155 g10 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg10) (by exact @boundg157) (by decide) (by decide)

def g155p0 : Rule (edge g155) :=
  labelled_rule g155 g39 g162 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg39) (by exact @boundg162) (by decide) (by decide)

theorem targetg155at30 : Universal (edge g155) 30 :=
  by_window ([g155p2, g155p14, g155p0] : List (Rule (edge g155))).get 30 2 13 (by decide) (by decide)

theorem fixed4s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g54) 0 1 false) 30 :=
  SingleCatalog.placed _ g155 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg155at30) (by decide)

def cell4s0 : ShortWindow.Cell := ⟨4,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 12 true (edge ForkSavingsGroup0.g54) 0
    ForkSavingsGroup0.site004Labels ForkSavingsGroup0.site004Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed4s0)⟩

def g164 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g165 : Edges 12 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0), (7,8), (9,7), (9,10), (9,11)]

theorem boundg165 : Universal (edge g165) 15 :=
  combine_pieces g165 g114 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg114) (by exact @boundg2) (by decide) (by decide)

def g164p2 : Rule (edge g164) :=
  labelled_rule g164 g9 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 15 (by exact @boundg9) (by exact @boundg165) (by decide) (by decide)

def g166 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13)]

theorem boundg166 : Universal (edge g166) 20 :=
  combine_pieces g166 g157 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg157) (by exact @boundg10) (by decide) (by decide)

def g164p14 : Rule (edge g164) :=
  labelled_rule g164 g3 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg166) (by decide) (by decide)

theorem targetg164at30 : Universal (edge g164) 30 :=
  by_window ([g164p2, g164p14] : List (Rule (edge g164))).get 30 0 15 (by decide) (by decide)

theorem fixed4s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g54) 0 1 true) 30 :=
  SingleCatalog.placed _ g164 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg164at30) (by decide)

def cell4s1 : ShortWindow.Cell := ⟨4,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 12 true (edge ForkSavingsGroup0.g54) 0
    ForkSavingsGroup0.site004Labels ForkSavingsGroup0.site004Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed4s1)⟩

def g167 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g168 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

def g169 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg169 : Universal (edge g169) 6 :=
  LeafCertificates.relabel g169 g42 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg42) (by decide)

theorem boundg168 : Universal (edge g168) 13 :=
  combine_pieces g168 g163 g169 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg163) (by exact @boundg169) (by decide) (by decide)

def g167p0 : Rule (edge g167) :=
  labelled_rule g167 g39 g168 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg39) (by exact @boundg168) (by decide) (by decide)

def g170 : Edges 14 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13)]

def g171 : Edges 14 := [(0,12), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,0), (8,9), (8,10), (8,11), (13,12)]

noncomputable def middle3grade : Fin 14 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g171) 22 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g171) middle3grade 22 10 14 {2}
    [(1,2,false,0), (4,2,true,0), (3,2,false,0), (0,1,true,0), (12,0,true,0), (8,0,false,0), (13,12,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,true,0), (6,2,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g171) (edge g2) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g170p0 : Rule (edge g170) :=
  labelled_rule g170 g57 g168 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg57) (by exact @boundg168) (by decide) (by decide)

def g172 : Edges 13 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (11,0), (11,12)]

def g173 : Edges 10 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9)]

def g174 : Edges 5 := [(0,1), (3,0), (3,4)]

theorem boundg174 : Universal (edge g174) 5 :=
  LeafCertificates.relabel g174 g143 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @boundg143) (by decide)

def g173p2 : Rule (edge g173) :=
  labelled_rule g173 g9 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg9) (by exact @boundg174) (by decide) (by decide)

def g173p0 : Rule (edge g173) :=
  labelled_rule g173 g57 g163 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 11 (by exact @boundg57) (by exact @boundg163) (by decide) (by decide)

theorem boundg173 : Universal (edge g173) 15 :=
  by_window ([g173p2, g173p0] : List (Rule (edge g173))).get 15 2 5 (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 15 :=
  combine_pieces g172 g173 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9]).get
    15 3 (by exact @boundg173) (by exact @boundg24) (by decide) (by decide)

def g170p8 : Rule (edge g170) :=
  labelled_rule g170 g172 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg172) (by exact @boundg3) (by decide) (by decide)

def g175 : Edges 13 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0), (11,12)]

def g176 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7)]

theorem boundg176 : Universal (edge g176) 11 :=
  combine_pieces g176 g163 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg163) (by exact @boundg32) (by decide) (by decide)

def g175p0 : Rule (edge g175) :=
  labelled_rule g175 g57 g176 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 11 (by exact @boundg57) (by exact @boundg176) (by decide) (by decide)

def g177 : Edges 8 := [(0,1), (0,3), (4,3), (5,3), (6,0), (6,7)]

def g178 : Edges 7 := [(0,1), (0,2), (3,2), (4,2), (5,0), (5,6)]

def g179 : Edges 4 := [(2,1), (3,1)]

theorem boundg179 : Universal (edge g179) 4 :=
  LeafCertificates.relabel g179 g77 ([0, 2, 1, 3]).get true (by decide) (by decide) (by exact @boundg77) (by decide)

def g178p0 : Rule (edge g178) :=
  labelled_rule g178 g57 g179 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg57) (by exact @boundg179) (by decide) (by decide)

def g180 : Edges 6 := [(0,1), (0,2), (3,2), (4,0), (4,5)]

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g57 g86 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg57) (by exact @boundg86) (by decide) (by decide)

def g181 : Edges 5 := [(0,1), (0,2), (3,0), (3,4)]

theorem boundg181 : Universal (edge g181) 5 :=
  LeafCertificates.relabel g181 g145 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg145) (by decide)

def g180p3 : Rule (edge g180) :=
  labelled_rule g180 g3 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg181) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 7 :=
  by_window ([g180p0, g180p3] : List (Rule (edge g180))).get 7 0 3 (by decide) (by decide)

def g178p3 : Rule (edge g178) :=
  labelled_rule g178 g3 g180 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg3) (by exact @boundg180) (by decide) (by decide)

theorem boundg178 : Universal (edge g178) 9 :=
  by_window ([g178p0, g178p3] : List (Rule (edge g178))).get 9 0 4 (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 9 :=
  combine_pieces g177 g178 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg178) (by exact @boundg2) (by decide) (by decide)

def g175p2 : Rule (edge g175) :=
  labelled_rule g175 g9 g177 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 9 (by exact @boundg9) (by exact @boundg177) (by decide) (by decide)

def g182 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,0), (10,11)]

def g183 : Edges 7 := [(0,1), (0,3), (4,3), (5,0), (5,6)]

theorem boundg183 : Universal (edge g183) 7 :=
  combine_pieces g183 g180 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg180) (by exact @boundg2) (by decide) (by decide)

def g182p2 : Rule (edge g182) :=
  labelled_rule g182 g9 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 7 (by exact @boundg9) (by exact @boundg183) (by decide) (by decide)

def g184 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7)]

theorem boundg184 : Universal (edge g184) 11 :=
  combine_pieces g184 g163 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg163) (by exact @boundg13) (by decide) (by decide)

def g182p0 : Rule (edge g182) :=
  labelled_rule g182 g57 g184 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 11 (by exact @boundg57) (by exact @boundg184) (by decide) (by decide)

def g185 : Edges 11 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,0), (9,10)]

def g185p2 : Rule (edge g185) :=
  labelled_rule g185 g24 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @boundg24) (by exact @boundg183) (by decide) (by decide)

def g186 : Edges 10 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7)]

def g187 : Edges 9 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7)]

def g188 : Edges 5 := [(0,1), (0,3), (4,3)]

theorem boundg188 : Universal (edge g188) 5 :=
  LeafCertificates.relabel g188 g132 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @boundg132) (by decide)

def g187p2 : Rule (edge g187) :=
  labelled_rule g187 g24 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg24) (by exact @boundg188) (by decide) (by decide)

def g189 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (7,6)]

theorem boundg189 : Universal (edge g189) 9 :=
  LeafCertificates.relabel g189 PortBatch.g413 ([6, 3, 7, 2, 4, 5, 0, 1]).get true (by decide) (by decide) (by exact @PortBatch.boundg413) (by decide)

def g187p0 : Rule (edge g187) :=
  labelled_rule g187 g3 g189 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg3) (by exact @boundg189) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 12 :=
  by_window ([g187p2, g187p0] : List (Rule (edge g187))).get 12 0 5 (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 12 :=
  combine_pieces g186 g187 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @boundg187) (by exact @boundg2) (by decide) (by decide)

def g185p9 : Rule (edge g185) :=
  labelled_rule g185 g3 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg186) (by decide) (by decide)

def g185p0 : Rule (edge g185) :=
  labelled_rule g185 g57 g189 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg57) (by exact @boundg189) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 14 :=
  by_window ([g185p2, g185p9, g185p0] : List (Rule (edge g185))).get 14 0 7 (by decide) (by decide)

def g182p4 : Rule (edge g182) :=
  labelled_rule g182 g3 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg185) (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 16 :=
  by_window ([g182p2, g182p0, g182p4] : List (Rule (edge g182))).get 16 0 7 (by decide) (by decide)

def g175p9 : Rule (edge g175) :=
  labelled_rule g175 g3 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg3) (by exact @boundg182) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 18 :=
  by_window ([g175p0, g175p2, g175p9] : List (Rule (edge g175))).get 18 0 9 (by decide) (by decide)

def g170p9 : Rule (edge g170) :=
  labelled_rule g170 g3 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg3) (by exact @boundg175) (by decide) (by decide)

def g190 : Edges 9 := [(0,1), (0,3), (4,3), (5,3), (6,3), (7,0), (7,8)]

def g191 : Edges 8 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g192 : Edges 5 := [(2,1), (3,1), (4,1)]

theorem boundg192 : Universal (edge g192) 6 :=
  LeafCertificates.relabel g192 g100 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg100) (by decide)

def g191p0 : Rule (edge g191) :=
  labelled_rule g191 g57 g192 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg57) (by exact @boundg192) (by decide) (by decide)

def g191p3 : Rule (edge g191) :=
  labelled_rule g191 g3 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg178) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 12 :=
  by_window ([g191p0, g191p3] : List (Rule (edge g191))).get 12 0 6 (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 12 :=
  combine_pieces g190 g191 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg191) (by exact @boundg2) (by decide) (by decide)

def g170p2 : Rule (edge g170) :=
  labelled_rule g170 g9 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg9) (by exact @boundg190) (by decide) (by decide)

theorem boundg170 : Universal (edge g170) 22 :=
  ScoreSeed.by_scores ([g170p0, g170p8, g170p9, g170p2] : List (Rule (edge g170))).get 22 7 11 (by decide) (PortOrder.turn_middle (D:=edge g170) (E:=edge g171) (by decide) middle3 (by decide))

def g167p14 : Rule (edge g167) :=
  labelled_rule g167 g10 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 22 (by exact @boundg10) (by exact @boundg170) (by decide) (by decide)

theorem targetg167at30 : Universal (edge g167) 30 :=
  by_window ([g167p0, g167p14] : List (Rule (edge g167))).get 30 2 13 (by decide) (by decide)

theorem fixed5s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g62) 0 1 false) 30 :=
  SingleCatalog.placed _ g167 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg167at30) (by decide)

def cell5s0 : ShortWindow.Cell := ⟨5,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g61) 12 true (edge ForkSavingsGroup0.g62) 0
    ForkSavingsGroup0.site005Labels ForkSavingsGroup0.site005Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed5s0)⟩

def g193 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g193p0 : Rule (edge g193) :=
  labelled_rule g193 g61 g168 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg61) (by exact @boundg168) (by decide) (by decide)

def g194 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13)]

theorem boundg194 : Universal (edge g194) 22 :=
  combine_pieces g194 g170 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    22 2 (by exact @boundg170) (by exact @boundg10) (by decide) (by decide)

def g193p14 : Rule (edge g193) :=
  labelled_rule g193 g3 g194 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg3) (by exact @boundg194) (by decide) (by decide)

theorem targetg193at30 : Universal (edge g193) 30 :=
  by_window ([g193p0, g193p14] : List (Rule (edge g193))).get 30 0 13 (by decide) (by decide)

theorem fixed5s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g62) 0 1 true) 30 :=
  SingleCatalog.placed _ g193 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg193at30) (by decide)

def cell5s1 : ShortWindow.Cell := ⟨5,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g61) 12 true (edge ForkSavingsGroup0.g62) 0
    ForkSavingsGroup0.site005Labels ForkSavingsGroup0.site005Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed5s1)⟩

def g195 : Edges 17 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g196 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (9,7), (10,9), (11,9)]

def g197 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6)]

theorem boundg197 : Universal (edge g197) 11 :=
  LeafCertificates.relabel g197 PendantCases.g669 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg669) (by decide)

theorem boundg196 : Universal (edge g196) 13 :=
  combine_pieces g196 g197 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 6 (by exact @boundg197) (by exact @boundg39) (by decide) (by decide)

def g195p0 : Rule (edge g195) :=
  labelled_rule g195 g196 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 6 (by exact @boundg196) (by exact @boundg31) (by decide) (by decide)

def g198 : Edges 16 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g198p0 : Rule (edge g198) :=
  labelled_rule g198 g196 g20 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 4 (by exact @boundg196) (by exact @boundg20) (by decide) (by decide)

def g199 : Edges 13 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g199p0 : Rule (edge g199) :=
  labelled_rule g199 g196 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg196) (by exact @boundg3) (by decide) (by decide)

def g200 : Edges 5 := []

theorem boundg200 : Universal (edge g200) 5 :=
  LeafCertificates.relabel g200 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g199p2 : Rule (edge g199) :=
  labelled_rule g199 g26 g200 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 5 (by exact @boundg26) (by exact @boundg200) (by decide) (by decide)

theorem boundg199 : Universal (edge g199) 18 :=
  by_window ([g199p0, g199p2] : List (Rule (edge g199))).get 18 8 0 (by decide) (by decide)

def g198p8 : Rule (edge g198) :=
  labelled_rule g198 g199 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 2 (by exact @boundg199) (by exact @boundg10) (by decide) (by decide)

def g201 : Edges 15 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (10,0), (10,11), (12,10), (13,12), (14,12)]

def g201p0 : Rule (edge g201) :=
  labelled_rule g201 g196 g57 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 2 (by exact @boundg196) (by exact @boundg57) (by decide) (by decide)

def g202 : Edges 9 := [(0,2), (1,0), (2,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g202p0 : Rule (edge g202) :=
  labelled_rule g202 g30 g57 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 2 (by exact @boundg30) (by exact @boundg57) (by decide) (by decide)

def g203 : Edges 5 := [(0,2), (1,0), (2,3)]

theorem boundg203 : Universal (edge g203) 5 :=
  LeafCertificates.relabel g203 PortPilot.g32 ([0, 4, 1, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg32) (by decide)

def g202p4 : Rule (edge g202) :=
  labelled_rule g202 g32 g203 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg203) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 11 :=
  by_window ([g202p0, g202p4] : List (Rule (edge g202))).get 11 4 2 (by decide) (by decide)

def g201p2 : Rule (edge g201) :=
  labelled_rule g201 g202 g200 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 5 (by exact @boundg202) (by exact @boundg200) (by decide) (by decide)

def g204 : Edges 14 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g204p0 : Rule (edge g204) :=
  labelled_rule g204 g196 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg196) (by exact @boundg2) (by decide) (by decide)

def g205 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g206 : Edges 5 := [(0,2), (1,0), (3,0), (3,4)]

theorem boundg206 : Universal (edge g206) 5 :=
  LeafCertificates.relabel g206 g29 ([2, 3, 4, 0, 1]).get true (by decide) (by decide) (by exact @boundg29) (by decide)

def g205p5 : Rule (edge g205) :=
  labelled_rule g205 g10 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg10) (by exact @boundg206) (by decide) (by decide)

def g205p1 : Rule (edge g205) :=
  labelled_rule g205 g3 g99 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg99) (by decide) (by decide)

theorem boundg205 : Universal (edge g205) 10 :=
  by_window ([g205p5, g205p1] : List (Rule (edge g205))).get 10 0 5 (by decide) (by decide)

def g204p2 : Rule (edge g204) :=
  labelled_rule g204 g205 g200 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 5 (by exact @boundg205) (by exact @boundg200) (by decide) (by decide)

def g204p8 : Rule (edge g204) :=
  labelled_rule g204 g199 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg199) (by exact @boundg3) (by decide) (by decide)

theorem boundg204 : Universal (edge g204) 20 :=
  by_window ([g204p0, g204p2, g204p8] : List (Rule (edge g204))).get 20 10 0 (by decide) (by decide)

def g201p9 : Rule (edge g201) :=
  labelled_rule g201 g204 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg204) (by exact @boundg3) (by decide) (by decide)

theorem boundg201 : Universal (edge g201) 22 :=
  by_window ([g201p0, g201p2, g201p9] : List (Rule (edge g201))).get 22 11 0 (by decide) (by decide)

def g198p9 : Rule (edge g198) :=
  labelled_rule g198 g201 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg201) (by exact @boundg3) (by decide) (by decide)

def g207 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g207p0 : Rule (edge g207) :=
  labelled_rule g207 g30 g20 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg30) (by exact @boundg20) (by decide) (by decide)

def g208 : Edges 6 := [(0,2), (1,0), (2,3), (2,4)]

theorem boundg208 : Universal (edge g208) 6 :=
  LeafCertificates.relabel g208 g30 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg30) (by decide)

def g207p5 : Rule (edge g207) :=
  labelled_rule g207 g32 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg32) (by exact @boundg208) (by decide) (by decide)

def g209 : Edges 7 := [(0,2), (1,0), (2,3), (2,4), (5,0), (5,6)]

theorem boundg209 : Universal (edge g209) 8 :=
  LeafCertificates.relabel g209 g26 ([2, 3, 4, 5, 6, 0, 1]).get true (by decide) (by decide) (by exact @boundg26) (by decide)

def g207p7 : Rule (edge g207) :=
  labelled_rule g207 g10 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg10) (by exact @boundg209) (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 12 :=
  by_window ([g207p0, g207p5, g207p7] : List (Rule (edge g207))).get 12 2 4 (by decide) (by decide)

def g198p2 : Rule (edge g198) :=
  labelled_rule g198 g207 g200 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 5 (by exact @boundg207) (by exact @boundg200) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 24 :=
  by_window ([g198p0, g198p8, g198p9, g198p2] : List (Rule (edge g198))).get 24 12 0 (by decide) (by decide)

def g195p9 : Rule (edge g195) :=
  labelled_rule g195 g198 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg198) (by exact @boundg3) (by decide) (by decide)

theorem proofr6s0 : Universal (edge g195) 30 :=
  by_window ([g195p0, g195p9] : List (Rule (edge g195))).get 30 13 0 (by decide) (by decide)

theorem fixed6s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g76) 0 1 false) 30 :=
  SingleCatalog.placed _ g195 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr6s0) (by decide)

def cell6s1 : ShortWindow.Cell := ⟨6,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 8 false (edge ForkSavingsGroup0.g76) 0
    ForkSavingsGroup0.site006Labels ForkSavingsGroup0.site006Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed6s0)⟩

def g210 : Edges 17 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g210p2 : Rule (edge g210) :=
  labelled_rule g210 g45 g200 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 5 (by exact @boundg45) (by exact @boundg200) (by decide) (by decide)

def g211 : Edges 16 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15)]

def g212 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,8), (9,7), (9,10)]

theorem boundg212 : Universal (edge g212) 11 :=
  combine_pieces g212 g197 g108 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @boundg197) (by exact @boundg108) (by decide) (by decide)

def g211p0 : Rule (edge g211) :=
  labelled_rule g211 g212 g31 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 6 (by exact @boundg212) (by exact @boundg31) (by decide) (by decide)

def g213 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,0), (8,9), (10,8), (10,11)]

def g213p0 : Rule (edge g213) :=
  labelled_rule g213 g212 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg212) (by exact @boundg3) (by decide) (by decide)

def g214 : Edges 6 := [(1,0), (2,0), (2,3), (4,2), (4,5)]

theorem boundg214 : Universal (edge g214) 7 :=
  LeafCertificates.relabel g214 g180 ([2, 3, 0, 1, 4, 5]).get false (by decide) (by decide) (by exact @boundg180) (by decide)

def g213p2 : Rule (edge g213) :=
  labelled_rule g213 g214 g200 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 5 (by exact @boundg214) (by exact @boundg200) (by decide) (by decide)

theorem boundg213 : Universal (edge g213) 16 :=
  by_window ([g213p0, g213p2] : List (Rule (edge g213))).get 16 7 0 (by decide) (by decide)

def g211p8 : Rule (edge g211) :=
  labelled_rule g211 g213 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg213) (by exact @boundg24) (by decide) (by decide)

def g215 : Edges 15 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (11,0), (11,12), (13,11), (13,14)]

def g215p0 : Rule (edge g215) :=
  labelled_rule g215 g212 g20 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 4 (by exact @boundg212) (by exact @boundg20) (by decide) (by decide)

def g216 : Edges 14 := [(0,7), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,0), (10,11), (12,10), (12,13)]

def g217 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,7), (8,6), (8,9)]

def g218 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (1,5)]

theorem boundg218 : Universal (edge g218) 9 :=
  LeafCertificates.relabel g218 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg217 : Universal (edge g217) 10 :=
  combine_pieces g217 g218 g108 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg218) (by exact @boundg108) (by decide) (by decide)

def g216p0 : Rule (edge g216) :=
  labelled_rule g216 g217 g20 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 4 (by exact @boundg217) (by exact @boundg20) (by decide) (by decide)

def g219 : Edges 13 := [(0,6), (1,0), (1,2), (2,3), (2,4), (2,5), (6,7), (6,8), (9,0), (9,10), (11,9), (11,12)]

def g220 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,6), (7,5), (7,8)]

theorem boundg220 : Universal (edge g220) 9 :=
  combine_pieces g220 g66 g108 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg66) (by exact @boundg108) (by decide) (by decide)

def g219p0 : Rule (edge g219) :=
  labelled_rule g219 g220 g20 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg220) (by exact @boundg20) (by decide) (by decide)

def g221 : Edges 12 := [(0,5), (1,0), (1,2), (2,3), (2,4), (5,6), (5,7), (8,0), (8,9), (10,8), (10,11)]

def g222 : Edges 8 := [(0,1), (1,2), (1,3), (4,5), (6,4), (6,7)]

def g223 : Edges 4 := [(0,1), (1,2), (1,3)]

theorem boundg223 : Universal (edge g223) 5 :=
  LeafCertificates.relabel g223 g125 ([3, 1, 0, 2]).get true (by decide) (by decide) (by exact @boundg125) (by decide)

theorem boundg222 : Universal (edge g222) 8 :=
  combine_pieces g222 g223 g108 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg223) (by exact @boundg108) (by decide) (by decide)

def g221p0 : Rule (edge g221) :=
  labelled_rule g221 g222 g20 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 4 (by exact @boundg222) (by exact @boundg20) (by decide) (by decide)

def g224 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (5,0), (5,6), (7,5), (7,8)]

def g224p5 : Rule (edge g224) :=
  labelled_rule g224 g57 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg57) (by exact @boundg208) (by decide) (by decide)

def g224p0 : Rule (edge g224) :=
  labelled_rule g224 g143 g20 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg143) (by exact @boundg20) (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 11 :=
  by_window ([g224p5, g224p0] : List (Rule (edge g224))).get 11 2 4 (by decide) (by decide)

def g221p2 : Rule (edge g221) :=
  labelled_rule g221 g224 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 2 (by exact @boundg224) (by exact @boundg10) (by decide) (by decide)

def g225 : Edges 11 := [(0,4), (1,0), (1,2), (2,3), (4,5), (4,6), (7,0), (7,8), (9,7), (9,10)]

def g226 : Edges 7 := [(0,1), (1,2), (3,4), (5,3), (5,6)]

def g227 : Edges 3 := [(0,1), (1,2)]

theorem boundg227 : Universal (edge g227) 3 :=
  LeafCertificates.relabel g227 g152 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg152) (by decide)

theorem boundg226 : Universal (edge g226) 7 :=
  combine_pieces g226 g227 g108 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    3 4 (by exact @boundg227) (by exact @boundg108) (by decide) (by decide)

def g225p0 : Rule (edge g225) :=
  labelled_rule g225 g226 g20 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @boundg226) (by exact @boundg20) (by decide) (by decide)

def g225p2 : Rule (edge g225) :=
  labelled_rule g225 g224 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @boundg224) (by exact @boundg2) (by decide) (by decide)

def g228 : Edges 10 := [(0,3), (1,0), (1,2), (3,4), (3,5), (6,0), (6,7), (8,6), (8,9)]

def g229 : Edges 6 := [(0,1), (2,3), (4,2), (4,5)]

theorem boundg229 : Universal (edge g229) 6 :=
  LeafCertificates.relabel g229 PortPilot.g82 ([4, 5, 0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g228p0 : Rule (edge g228) :=
  labelled_rule g228 g229 g20 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg229) (by exact @boundg20) (by decide) (by decide)

def g228p2 : Rule (edge g228) :=
  labelled_rule g228 g224 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg224) (by exact @boundg3) (by decide) (by decide)

def g230 : Edges 7 := [(1,0), (1,2), (3,0), (3,4), (5,3), (5,6)]

def g231 : Edges 6 := [(2,0), (2,3), (4,2), (4,5)]

theorem boundg231 : Universal (edge g231) 6 :=
  LeafCertificates.relabel g231 PendantCorners61.g89 ([4, 3, 0, 5, 1, 2]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg89) (by decide)

def g230p1 : Rule (edge g230) :=
  labelled_rule g230 g3 g231 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg231) (by decide) (by decide)

def g232 : Edges 4 := [(1,0), (1,2)]

theorem boundg232 : Universal (edge g232) 4 :=
  LeafCertificates.relabel g232 g179 ([2, 1, 3, 0]).get true (by decide) (by decide) (by exact @boundg179) (by decide)

def g230p3 : Rule (edge g230) :=
  labelled_rule g230 g57 g232 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg57) (by exact @boundg232) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 8 :=
  by_window ([g230p1, g230p3] : List (Rule (edge g230))).get 8 0 4 (by decide) (by decide)

def g228p3 : Rule (edge g228) :=
  labelled_rule g228 g230 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg230) (by exact @boundg10) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 13 :=
  by_window ([g228p0, g228p2, g228p3] : List (Rule (edge g228))).get 13 6 0 (by decide) (by decide)

def g225p3 : Rule (edge g225) :=
  labelled_rule g225 g228 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg228) (by exact @boundg3) (by decide) (by decide)

def g233 : Edges 8 := [(1,0), (1,2), (2,3), (4,0), (4,5), (6,4), (6,7)]

def g234 : Edges 7 := [(1,2), (3,0), (3,4), (5,3), (5,6)]

theorem boundg234 : Universal (edge g234) 7 :=
  combine_pieces g234 g145 g57 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg145) (by exact @boundg57) (by decide) (by decide)

def g233p1 : Rule (edge g233) :=
  labelled_rule g233 g3 g234 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg234) (by decide) (by decide)

def g235 : Edges 5 := [(1,0), (1,2), (2,3)]

theorem boundg235 : Universal (edge g235) 5 :=
  LeafCertificates.relabel g235 g174 ([4, 3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg174) (by decide)

def g233p4 : Rule (edge g233) :=
  labelled_rule g233 g57 g235 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg57) (by exact @boundg235) (by decide) (by decide)

theorem boundg233 : Universal (edge g233) 10 :=
  by_window ([g233p1, g233p4] : List (Rule (edge g233))).get 10 0 5 (by decide) (by decide)

def g225p4 : Rule (edge g225) :=
  labelled_rule g225 g233 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg233) (by exact @boundg10) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 14 :=
  by_window ([g225p0, g225p2, g225p3, g225p4] : List (Rule (edge g225))).get 14 7 0 (by decide) (by decide)

def g221p3 : Rule (edge g221) :=
  labelled_rule g221 g225 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg225) (by exact @boundg3) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 16 :=
  by_window ([g221p0, g221p2, g221p3] : List (Rule (edge g221))).get 16 8 0 (by decide) (by decide)

def g219p3 : Rule (edge g219) :=
  labelled_rule g219 g221 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg221) (by exact @boundg3) (by decide) (by decide)

def g236 : Edges 10 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (8,9)]

def g236p0 : Rule (edge g236) :=
  labelled_rule g236 g220 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg220) (by exact @boundg3) (by decide) (by decide)

def g236p2 : Rule (edge g236) :=
  labelled_rule g236 g214 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg214) (by exact @boundg24) (by decide) (by decide)

theorem boundg236 : Universal (edge g236) 14 :=
  by_window ([g236p0, g236p2] : List (Rule (edge g236))).get 14 7 0 (by decide) (by decide)

def g219p6 : Rule (edge g219) :=
  labelled_rule g219 g236 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg236) (by exact @boundg10) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 18 :=
  by_window ([g219p0, g219p3, g219p6] : List (Rule (edge g219))).get 18 9 0 (by decide) (by decide)

def g216p3 : Rule (edge g216) :=
  labelled_rule g216 g219 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg219) (by exact @boundg3) (by decide) (by decide)

def g237 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,0), (7,8), (9,7), (9,10)]

def g237p0 : Rule (edge g237) :=
  labelled_rule g237 g217 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg217) (by exact @boundg3) (by decide) (by decide)

def g237p2 : Rule (edge g237) :=
  labelled_rule g237 g214 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg214) (by exact @boundg9) (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 14 :=
  by_window ([g237p0, g237p2] : List (Rule (edge g237))).get 14 7 0 (by decide) (by decide)

def g216p7 : Rule (edge g216) :=
  labelled_rule g216 g237 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg237) (by exact @boundg10) (by decide) (by decide)

theorem boundg216 : Universal (edge g216) 20 :=
  by_window ([g216p0, g216p3, g216p7] : List (Rule (edge g216))).get 20 10 0 (by decide) (by decide)

def g215p3 : Rule (edge g215) :=
  labelled_rule g215 g216 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg216) (by exact @boundg3) (by decide) (by decide)

def g215p8 : Rule (edge g215) :=
  labelled_rule g215 g213 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg213) (by exact @boundg10) (by decide) (by decide)

theorem boundg215 : Universal (edge g215) 22 :=
  by_window ([g215p0, g215p3, g215p8] : List (Rule (edge g215))).get 22 11 0 (by decide) (by decide)

def g211p9 : Rule (edge g211) :=
  labelled_rule g211 g215 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg215) (by exact @boundg3) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 25 :=
  by_window ([g211p0, g211p8, g211p9] : List (Rule (edge g211))).get 25 11 0 (by decide) (by decide)

def g210p15 : Rule (edge g210) :=
  labelled_rule g210 g211 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr (.inr ()), .inl 15]).get
    25 0 (by exact @boundg211) (by exact @boundg3) (by decide) (by decide)

theorem proofr6s1 : Universal (edge g210) 30 :=
  by_window ([g210p2, g210p15] : List (Rule (edge g210))).get 30 15 0 (by decide) (by decide)

theorem fixed6s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g76) 0 1 true) 30 :=
  SingleCatalog.placed _ g210 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr6s1) (by decide)

def cell6s0 : ShortWindow.Cell := ⟨6,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 8 false (edge ForkSavingsGroup0.g76) 0
    ForkSavingsGroup0.site006Labels ForkSavingsGroup0.site006Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed6s1)⟩

def g238 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g239 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g240 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg240 : Universal (edge g240) 11 :=
  LeafCertificates.relabel g240 g197 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg197) (by decide)

theorem boundg239 : Universal (edge g239) 13 :=
  combine_pieces g239 g240 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg240) (by exact @boundg31) (by decide) (by decide)

def g238p0 : Rule (edge g238) :=
  labelled_rule g238 g39 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg39) (by exact @boundg239) (by decide) (by decide)

def g241 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13)]

def g241p0 : Rule (edge g241) :=
  labelled_rule g241 g57 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg57) (by exact @boundg239) (by decide) (by decide)

def g241p2 : Rule (edge g241) :=
  labelled_rule g241 g200 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 10 (by exact @boundg200) (by exact @boundg107) (by decide) (by decide)

def g242 : Edges 13 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g243 : Edges 12 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g243p0 : Rule (edge g243) :=
  labelled_rule g243 g3 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg239) (by decide) (by decide)

def g243p2 : Rule (edge g243) :=
  labelled_rule g243 g200 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg200) (by exact @boundg102) (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 18 :=
  by_window ([g243p0, g243p2] : List (Rule (edge g243))).get 18 0 8 (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 18 :=
  combine_pieces g242 g243 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @boundg243) (by exact @boundg2) (by decide) (by decide)

def g241p12 : Rule (edge g241) :=
  labelled_rule g241 g3 g242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 18 (by exact @boundg3) (by exact @boundg242) (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 20 :=
  by_window ([g241p0, g241p2, g241p12] : List (Rule (edge g241))).get 20 0 10 (by decide) (by decide)

def g238p14 : Rule (edge g238) :=
  labelled_rule g238 g10 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg10) (by exact @boundg241) (by decide) (by decide)

theorem targetg238at30 : Universal (edge g238) 30 :=
  by_window ([g238p0, g238p14] : List (Rule (edge g238))).get 30 2 13 (by decide) (by decide)

theorem fixed7s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g84) 0 1 false) 30 :=
  SingleCatalog.placed _ g238 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg238at30) (by decide)

def cell7s0 : ShortWindow.Cell := ⟨7,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 12 true (edge ForkSavingsGroup0.g84) 0
    ForkSavingsGroup0.site007Labels ForkSavingsGroup0.site007Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed7s0)⟩

def g244 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g244p0 : Rule (edge g244) :=
  labelled_rule g244 g61 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg61) (by exact @boundg239) (by decide) (by decide)

def g245 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13)]

theorem boundg245 : Universal (edge g245) 20 :=
  combine_pieces g245 g241 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg241) (by exact @boundg10) (by decide) (by decide)

def g244p14 : Rule (edge g244) :=
  labelled_rule g244 g3 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg245) (by decide) (by decide)

theorem targetg244at30 : Universal (edge g244) 30 :=
  by_window ([g244p0, g244p14] : List (Rule (edge g244))).get 30 0 13 (by decide) (by decide)

theorem fixed7s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g84) 0 1 true) 30 :=
  SingleCatalog.placed _ g244 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg244at30) (by decide)

def cell7s1 : ShortWindow.Cell := ⟨7,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 12 true (edge ForkSavingsGroup0.g84) 0
    ForkSavingsGroup0.site007Labels ForkSavingsGroup0.site007Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed7s1)⟩

def g246 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g247 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

theorem boundg247 : Universal (edge g247) 13 :=
  combine_pieces g247 g240 g169 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg240) (by exact @boundg169) (by decide) (by decide)

def g246p0 : Rule (edge g246) :=
  labelled_rule g246 g39 g247 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg39) (by exact @boundg247) (by decide) (by decide)

def g248 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13)]

def g248p0 : Rule (edge g248) :=
  labelled_rule g248 g57 g247 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg57) (by exact @boundg247) (by decide) (by decide)

def g249 : Edges 13 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7), (11,0), (11,12)]

def g250 : Edges 13 := [(0,11), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,0), (7,8), (7,9), (7,10), (12,11)]

noncomputable def middle4grade : Fin 13 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g250) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g250) middle4grade 22 10 12 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (11,0,true,0), (7,0,false,0), (12,11,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g250) (edge g2) middle4grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g251 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (10,0), (10,11)]

def g252 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8)]

def g252p2 : Rule (edge g252) :=
  labelled_rule g252 g9 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg9) (by exact @boundg108) (by decide) (by decide)

def g253 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg253 : Universal (edge g253) 9 :=
  LeafCertificates.relabel g253 g218 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg218) (by decide)

def g252p0 : Rule (edge g252) :=
  labelled_rule g252 g57 g253 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg57) (by exact @boundg253) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 13 :=
  by_window ([g252p2, g252p0] : List (Rule (edge g252))).get 13 2 4 (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 13 :=
  combine_pieces g251 g252 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    13 3 (by exact @boundg252) (by exact @boundg24) (by decide) (by decide)

def g249p7 : Rule (edge g249) :=
  labelled_rule g249 g251 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg251) (by exact @boundg3) (by decide) (by decide)

def g254 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (7,6), (8,6), (9,6)]

theorem boundg254 : Universal (edge g254) 12 :=
  combine_pieces g254 g253 g169 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg253) (by exact @boundg169) (by decide) (by decide)

def g249p0 : Rule (edge g249) :=
  labelled_rule g249 g57 g254 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 12 (by exact @boundg57) (by exact @boundg254) (by decide) (by decide)

def g255 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (10,0), (10,11)]

def g256 : Edges 12 := [(0,10), (1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (6,9), (11,10)]

noncomputable def middle5grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g256) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g256) middle5grade 20 9 10 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (10,0,true,0), (6,0,false,0), (11,10,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g256) (edge g2) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g257 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (9,0), (9,10)]

def g258 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g258p2 : Rule (edge g258) :=
  labelled_rule g258 g24 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg24) (by exact @boundg108) (by decide) (by decide)

def g259 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6)]

def g259p2 : Rule (edge g259) :=
  labelled_rule g259 g10 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg10) (by exact @boundg108) (by decide) (by decide)

def g260 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (4,5)]

def g261 : Edges 3 := [(1,0), (2,1)]

theorem boundg261 : Universal (edge g261) 3 :=
  LeafCertificates.relabel g261 g227 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg227) (by decide)

def g260p0 : Rule (edge g260) :=
  labelled_rule g260 g57 g261 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg57) (by exact @boundg261) (by decide) (by decide)

def g260p2 : Rule (edge g260) :=
  labelled_rule g260 g2 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg108) (by decide) (by decide)

def g262 : Edges 5 := [(0,1), (2,1), (3,0), (3,4)]

theorem boundg262 : Universal (edge g262) 5 :=
  LeafCertificates.relabel g262 g21 ([2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

def g260p3 : Rule (edge g260) :=
  labelled_rule g260 g3 g262 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg262) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 6 :=
  by_window ([g260p0, g260p2, g260p3] : List (Rule (edge g260))).get 6 0 3 (by decide) (by decide)

def g259p3 : Rule (edge g259) :=
  labelled_rule g259 g3 g260 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg260) (by decide) (by decide)

theorem boundg259 : Universal (edge g259) 8 :=
  by_window ([g259p2, g259p3] : List (Rule (edge g259))).get 8 0 4 (by decide) (by decide)

def g258p3 : Rule (edge g258) :=
  labelled_rule g258 g3 g259 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg259) (by decide) (by decide)

def g263 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg263 : Universal (edge g263) 7 :=
  LeafCertificates.relabel g263 g66 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg66) (by decide)

def g258p0 : Rule (edge g258) :=
  labelled_rule g258 g57 g263 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 7 (by exact @boundg57) (by exact @boundg263) (by decide) (by decide)

theorem boundg258 : Universal (edge g258) 10 :=
  by_window ([g258p2, g258p3, g258p0] : List (Rule (edge g258))).get 10 0 4 (by decide) (by decide)

theorem boundg257 : Universal (edge g257) 11 :=
  combine_pieces g257 g258 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7]).get
    10 3 (by exact @boundg258) (by exact @boundg24) (by decide) (by decide)

def g255p6 : Rule (edge g255) :=
  labelled_rule g255 g257 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg257) (by exact @boundg3) (by decide) (by decide)

def g264 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5)]

theorem boundg264 : Universal (edge g264) 11 :=
  combine_pieces g264 g263 g169 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 6 (by exact @boundg263) (by exact @boundg169) (by decide) (by decide)

def g255p0 : Rule (edge g255) :=
  labelled_rule g255 g57 g264 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 11 (by exact @boundg57) (by exact @boundg264) (by decide) (by decide)

def g265 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,5), (7,5), (8,5), (9,0), (9,10)]

def g266 : Edges 8 := [(1,0), (2,1), (3,1), (5,4), (6,4), (7,4)]

theorem boundg266 : Universal (edge g266) 9 :=
  LeafCertificates.relabel g266 PortBatch.g374 ([5, 0, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

def g265p0 : Rule (edge g265) :=
  labelled_rule g265 g57 g266 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg57) (by exact @boundg266) (by decide) (by decide)

def g267 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (5,4), (6,4), (7,4), (8,0), (8,9)]

def g268 : Edges 7 := [(1,0), (2,1), (4,3), (5,3), (6,3)]

theorem boundg268 : Universal (edge g268) 7 :=
  LeafCertificates.relabel g268 PortPilot.g53 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg53) (by decide)

def g267p0 : Rule (edge g267) :=
  labelled_rule g267 g57 g268 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg57) (by exact @boundg268) (by decide) (by decide)

def g269 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (5,4), (6,4), (7,0), (7,8)]

def g270 : Edges 6 := [(1,0), (2,1), (4,3), (5,3)]

theorem boundg270 : Universal (edge g270) 6 :=
  LeafCertificates.relabel g270 PortBatch.g105 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

def g269p0 : Rule (edge g269) :=
  labelled_rule g269 g57 g270 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg57) (by exact @boundg270) (by decide) (by decide)

def g271 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (5,4), (6,0), (6,7)]

def g272 : Edges 5 := [(1,0), (2,1), (4,3)]

theorem boundg272 : Universal (edge g272) 5 :=
  LeafCertificates.relabel g272 PortPilot.g21 ([2, 1, 3, 0, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g271p0 : Rule (edge g271) :=
  labelled_rule g271 g57 g272 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg57) (by exact @boundg272) (by decide) (by decide)

def g273 : Edges 7 := [(0,1), (0,4), (2,1), (3,2), (5,0), (5,6)]

def g274 : Edges 4 := [(1,0), (2,1)]

theorem boundg274 : Universal (edge g274) 4 :=
  LeafCertificates.relabel g274 PortBatch.g312 ([2, 0, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

def g273p0 : Rule (edge g273) :=
  labelled_rule g273 g57 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg57) (by exact @boundg274) (by decide) (by decide)

def g275 : Edges 6 := [(0,1), (0,4), (2,1), (3,2)]

def g276 : Edges 5 := [(0,1), (0,4), (2,1), (3,2)]

theorem boundg276 : Universal (edge g276) 5 :=
  PortSmall.certified g276 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 4, 3, 2, 1]).get, ([0, 1, 4, 3, 2]).get, ([1, 4, 3, 0, 2]).get, ([3, 0, 2, 1, 4]).get, ([1, 2, 0, 3, 4]).get, ([0, 1, 4, 2, 3]).get, ([0, 3, 2, 4, 1]).get] (by decide) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 6 :=
  combine_pieces g275 g276 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg276) (by exact @boundg2) (by decide) (by decide)

def g273p5 : Rule (edge g273) :=
  labelled_rule g273 g3 g275 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg275) (by decide) (by decide)

theorem boundg273 : Universal (edge g273) 8 :=
  by_window ([g273p0, g273p5] : List (Rule (edge g273))).get 8 0 4 (by decide) (by decide)

def g271p5 : Rule (edge g271) :=
  labelled_rule g271 g3 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg273) (by decide) (by decide)

theorem boundg271 : Universal (edge g271) 10 :=
  by_window ([g271p0, g271p5] : List (Rule (edge g271))).get 10 0 5 (by decide) (by decide)

def g269p5 : Rule (edge g269) :=
  labelled_rule g269 g3 g271 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg271) (by decide) (by decide)

theorem boundg269 : Universal (edge g269) 12 :=
  by_window ([g269p0, g269p5] : List (Rule (edge g269))).get 12 0 6 (by decide) (by decide)

def g267p5 : Rule (edge g267) :=
  labelled_rule g267 g3 g269 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg269) (by decide) (by decide)

theorem boundg267 : Universal (edge g267) 14 :=
  by_window ([g267p0, g267p5] : List (Rule (edge g267))).get 14 0 7 (by decide) (by decide)

def g265p3 : Rule (edge g265) :=
  labelled_rule g265 g3 g267 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg267) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 18 :=
  by_window ([g265p0, g265p3] : List (Rule (edge g265))).get 18 0 9 (by decide) (by decide)

def g255p3 : Rule (edge g255) :=
  labelled_rule g255 g3 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @boundg3) (by exact @boundg265) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 20 :=
  ScoreSeed.by_scores ([g255p6, g255p0, g255p3] : List (Rule (edge g255))).get 20 9 10 (by decide) (PortOrder.turn_middle (D:=edge g255) (E:=edge g256) (by decide) middle5 (by decide))

def g249p3 : Rule (edge g249) :=
  labelled_rule g249 g3 g255 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 20 (by exact @boundg3) (by exact @boundg255) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 22 :=
  ScoreSeed.by_scores ([g249p7, g249p0, g249p3] : List (Rule (edge g249))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge g249) (E:=edge g250) (by decide) middle4 (by decide))

def g248p3 : Rule (edge g248) :=
  labelled_rule g248 g3 g249 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 22 (by exact @boundg3) (by exact @boundg249) (by decide) (by decide)

def g248p2 : Rule (edge g248) :=
  labelled_rule g248 g200 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 12 (by exact @boundg200) (by exact @boundg191) (by decide) (by decide)

theorem boundg248 : Universal (edge g248) 24 :=
  by_window ([g248p0, g248p3, g248p2] : List (Rule (edge g248))).get 24 0 12 (by decide) (by decide)

def g246p14 : Rule (edge g246) :=
  labelled_rule g246 g10 g248 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 24 (by exact @boundg10) (by exact @boundg248) (by decide) (by decide)

theorem targetg246at30 : Universal (edge g246) 30 :=
  by_window ([g246p0, g246p14] : List (Rule (edge g246))).get 30 2 13 (by decide) (by decide)

theorem fixed8s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g91) 0 1 false) 30 :=
  SingleCatalog.placed _ g246 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg246at30) (by decide)

def cell8s0 : ShortWindow.Cell := ⟨8,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g90) 12 true (edge ForkSavingsGroup0.g91) 0
    ForkSavingsGroup0.site008Labels ForkSavingsGroup0.site008Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed8s0)⟩

def g277 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g277p0 : Rule (edge g277) :=
  labelled_rule g277 g61 g247 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg61) (by exact @boundg247) (by decide) (by decide)

def g278 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13)]

theorem boundg278 : Universal (edge g278) 24 :=
  combine_pieces g278 g248 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    24 2 (by exact @boundg248) (by exact @boundg10) (by decide) (by decide)

def g277p14 : Rule (edge g277) :=
  labelled_rule g277 g3 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg3) (by exact @boundg278) (by decide) (by decide)

def g279 : Edges 11 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g280 : Edges 10 := [(0,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g281 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (4,5), (4,6)]

def g282 : Edges 6 := [(0,1), (2,0), (2,3)]

theorem boundg282 : Universal (edge g282) 6 :=
  LeafCertificates.relabel g282 PortBatch.g111 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g281p4 : Rule (edge g281) :=
  labelled_rule g281 g3 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg282) (by decide) (by decide)

def g283 : Edges 3 := [(0,1)]

theorem boundg283 : Universal (edge g283) 3 :=
  LeafCertificates.relabel g283 g86 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg86) (by decide)

def g281p2 : Rule (edge g281) :=
  labelled_rule g281 g20 g283 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg20) (by exact @boundg283) (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 10 :=
  by_window ([g281p4, g281p2] : List (Rule (edge g281))).get 10 0 3 (by decide) (by decide)

theorem boundg280 : Universal (edge g280) 10 :=
  combine_pieces g280 g281 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg281) (by exact @boundg24) (by decide) (by decide)

def g279p2 : Rule (edge g279) :=
  labelled_rule g279 g280 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg280) (by exact @boundg3) (by decide) (by decide)

def g279p0 : Rule (edge g279) :=
  labelled_rule g279 g61 g192 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg61) (by exact @boundg192) (by decide) (by decide)

theorem boundg279 : Universal (edge g279) 16 :=
  by_window ([g279p2, g279p0] : List (Rule (edge g279))).get 16 7 0 (by decide) (by decide)

def g277p2 : Rule (edge g277) :=
  labelled_rule g277 g200 g279 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 16 (by exact @boundg200) (by exact @boundg279) (by decide) (by decide)

theorem targetg277at30 : Universal (edge g277) 30 :=
  by_window ([g277p0, g277p14, g277p2] : List (Rule (edge g277))).get 30 0 13 (by decide) (by decide)

theorem fixed8s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g91) 0 1 true) 30 :=
  SingleCatalog.placed _ g277 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg277at30) (by decide)

def cell8s1 : ShortWindow.Cell := ⟨8,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g90) 12 true (edge ForkSavingsGroup0.g91) 0
    ForkSavingsGroup0.site008Labels ForkSavingsGroup0.site008Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed8s1)⟩

def g284 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g285 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (10,0), (10,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle6grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g285) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g285) middle6grade 30 8 16 {14}
    [(12,14,false,0), (1,12,false,0), (0,1,true,0), (2,1,true,0), (6,1,true,0), (10,0,false,0), (3,2,false,0), (11,10,true,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g285) (edge g2) middle6grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g286 : Edges 16 := [(0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,12), (13,11), (14,13), (15,13)]

def g287 : Edges 12 := [(0,5), (1,2), (1,3), (1,4), (6,5), (7,8), (9,7), (10,9), (11,9)]

theorem boundg287 : Universal (edge g287) 13 :=
  combine_pieces g287 g31 g127 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg31) (by exact @boundg127) (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 17 :=
  combine_pieces g286 g31 g287 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg31) (by exact @boundg287) (by decide) (by decide)

def g284p1 : Rule (edge g284) :=
  labelled_rule g284 g286 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg286) (by exact @boundg3) (by decide) (by decide)

def g288 : Edges 16 := [(0,1), (0,9), (5,1), (5,6), (5,7), (5,8), (10,9), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g289 : Edges 13 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (8,1), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle7grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g289) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g289) middle7grade 22 9 11 {8}
    [(1,8,true,0), (10,8,false,0), (0,1,false,0), (2,1,false,0), (11,10,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,false,0), (12,10,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g289) (edge g2) middle7grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g290 : Edges 12 := [(0,1), (0,5), (6,5), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g291 : Edges 9 := [(0,1), (0,2), (3,2), (4,1), (4,5), (6,4), (7,6), (8,6)]

theorem boundg291 : Universal (edge g291) 12 :=
  LeafCertificates.relabel g291 g129 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg129) (by decide)

theorem boundg290 : Universal (edge g290) 12 :=
  combine_pieces g290 g291 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg291) (by exact @boundg24) (by decide) (by decide)

def g289p2 : Rule (edge g289) :=
  labelled_rule g289 g3 g290 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg290) (by decide) (by decide)

def g289p1 : Rule (edge g289) :=
  labelled_rule g289 g287 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg287) (by exact @boundg3) (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 22 :=
  ScoreSeed.by_scores ([g289p2, g289p1] : List (Rule (edge g289))).get 22 9 11 (by decide) middle7

theorem boundg288 : Universal (edge g288) 22 :=
  combine_pieces g288 g289 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg289) (by exact @boundg24) (by decide) (by decide)

def g284p2 : Rule (edge g284) :=
  labelled_rule g284 g3 g288 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg3) (by exact @boundg288) (by decide) (by decide)

theorem proofr9s0 : Universal (edge g284) 30 :=
  ScoreSeed.by_scores ([g284p1, g284p2] : List (Rule (edge g284))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g284) (E:=edge g285) (by decide) middle6 (by decide))

theorem fixed9s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g96) 1 1 false) 30 :=
  SingleCatalog.placed _ g284 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr9s0) (by decide)

def cell9s0 : ShortWindow.Cell := ⟨9,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g95) 10 true (edge ForkSavingsGroup0.g96) 1
    ForkSavingsGroup0.site009Labels ForkSavingsGroup0.site009Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed9s0)⟩

def g292 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g293 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle8grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g293) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g293) middle8grade 30 10 16 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,false,0), (3,2,false,0), (14,12,true,0), (11,10,true,0), (15,14,true,0), (16,14,true,0), (4,2,false,0), (5,2,false,0), (13,12,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g293) (edge g2) middle8grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g294 : Edges 16 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,12), (13,11), (14,13), (15,13)]

def g295 : Edges 12 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,8), (9,7), (10,9), (11,9)]

theorem boundg295 : Universal (edge g295) 13 :=
  combine_pieces g295 g169 g127 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg169) (by exact @boundg127) (by decide) (by decide)

theorem boundg294 : Universal (edge g294) 17 :=
  combine_pieces g294 g31 g295 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg31) (by exact @boundg295) (by decide) (by decide)

def g292p1 : Rule (edge g292) :=
  labelled_rule g292 g294 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg294) (by exact @boundg3) (by decide) (by decide)

def g296 : Edges 16 := [(0,1), (0,9), (5,1), (6,5), (7,5), (8,5), (10,9), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g297 : Edges 13 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,1), (8,9), (10,8), (11,10), (12,10)]

def g298 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g299 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g299p1 : Rule (edge g299) :=
  labelled_rule g299 g24 g131 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg24) (by exact @boundg131) (by decide) (by decide)

def g300 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g301 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg301 : Universal (edge g301) 5 :=
  LeafCertificates.relabel g301 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g300p4 : Rule (edge g300) :=
  labelled_rule g300 g32 g301 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg301) (by decide) (by decide)

def g300p1 : Rule (edge g300) :=
  labelled_rule g300 g10 g131 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg10) (by exact @boundg131) (by decide) (by decide)

def g302 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g303 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg303 : Universal (edge g303) 5 :=
  LeafCertificates.relabel g303 g276 ([1, 2, 3, 0, 4]).get false (by decide) (by decide) (by exact @boundg276) (by decide)

def g302p5 : Rule (edge g302) :=
  labelled_rule g302 g10 g303 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg10) (by exact @boundg303) (by decide) (by decide)

def g302p2 : Rule (edge g302) :=
  labelled_rule g302 g3 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg26) (by decide) (by decide)

theorem boundg302 : Universal (edge g302) 10 :=
  by_window ([g302p5, g302p2] : List (Rule (edge g302))).get 10 0 5 (by decide) (by decide)

def g300p2 : Rule (edge g300) :=
  labelled_rule g300 g3 g302 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg3) (by exact @boundg302) (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 12 :=
  by_window ([g300p4, g300p1, g300p2] : List (Rule (edge g300))).get 12 0 5 (by decide) (by decide)

def g299p2 : Rule (edge g299) :=
  labelled_rule g299 g3 g300 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg300) (by decide) (by decide)

def g304 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg304 : Universal (edge g304) 7 :=
  LeafCertificates.relabel g304 g58 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg58) (by decide)

def g299p5 : Rule (edge g299) :=
  labelled_rule g299 g32 g304 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg32) (by exact @boundg304) (by decide) (by decide)

def g305 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg305 : Universal (edge g305) 10 :=
  LeafCertificates.relabel g305 PendantCases.g35 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

def g299p7 : Rule (edge g299) :=
  labelled_rule g299 g10 g305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg10) (by exact @boundg305) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 14 :=
  by_window ([g299p1, g299p2, g299p5, g299p7] : List (Rule (edge g299))).get 14 0 7 (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 14 :=
  combine_pieces g298 g299 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg299) (by exact @boundg13) (by decide) (by decide)

def g297p0 : Rule (edge g297) :=
  labelled_rule g297 g3 g298 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg298) (by decide) (by decide)

def g306 : Edges 9 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6)]

def g307 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6)]

def g308 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (6,5)]

theorem boundg308 : Universal (edge g308) 7 :=
  LeafCertificates.relabel g308 g87 ([4, 1, 0, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @boundg87) (by decide)

def g307p0 : Rule (edge g307) :=
  labelled_rule g307 g3 g308 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg308) (by decide) (by decide)

def g309 : Edges 4 := [(0,1), (0,2), (3,2)]

theorem boundg309 : Universal (edge g309) 4 :=
  LeafCertificates.relabel g309 g133 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg133) (by decide)

def g307p2 : Rule (edge g307) :=
  labelled_rule g307 g24 g309 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg24) (by exact @boundg309) (by decide) (by decide)

theorem boundg307 : Universal (edge g307) 10 :=
  by_window ([g307p0, g307p2] : List (Rule (edge g307))).get 10 0 4 (by decide) (by decide)

theorem boundg306 : Universal (edge g306) 10 :=
  combine_pieces g306 g307 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @boundg307) (by exact @boundg2) (by decide) (by decide)

def g297p8 : Rule (edge g297) :=
  labelled_rule g297 g32 g306 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg32) (by exact @boundg306) (by decide) (by decide)

theorem boundg297 : Universal (edge g297) 20 :=
  by_window ([g297p0, g297p8] : List (Rule (edge g297))).get 20 0 10 (by decide) (by decide)

theorem boundg296 : Universal (edge g296) 20 :=
  combine_pieces g296 g297 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg297) (by exact @boundg24) (by decide) (by decide)

def g292p2 : Rule (edge g292) :=
  labelled_rule g292 g3 g296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg296) (by decide) (by decide)

theorem proofr10s0 : Universal (edge g292) 30 :=
  ScoreSeed.by_scores ([g292p1, g292p2] : List (Rule (edge g292))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g292) (E:=edge g293) (by decide) middle8 (by decide))

theorem fixed10s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 1 false) 30 :=
  SingleCatalog.placed _ g292 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr10s0) (by decide)

def cell10s0 : ShortWindow.Cell := ⟨10,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 6 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site010Labels ForkSavingsGroup0.site010Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed10s0)⟩

theorem fixed11s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 1 false) 30 :=
  SingleCatalog.placed _ g292 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr10s0) (by decide)

def cell11s0 : ShortWindow.Cell := ⟨11,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 10 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site011Labels ForkSavingsGroup0.site011Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed11s0)⟩

def g310 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g311 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle9grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g311) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g311) middle9grade 30 10 16 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g311) (edge g2) middle9grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g312 : Edges 16 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,12), (13,11), (13,14), (13,15)]

def g313 : Edges 12 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,8), (9,7), (9,10), (9,11)]

def g314 : Edges 8 := [(0,1), (2,1), (3,4), (5,3), (5,6), (5,7)]

theorem boundg314 : Universal (edge g314) 9 :=
  combine_pieces g314 g61 g128 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg61) (by exact @boundg128) (by decide) (by decide)

theorem boundg313 : Universal (edge g313) 13 :=
  combine_pieces g313 g169 g314 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg169) (by exact @boundg314) (by decide) (by decide)

theorem boundg312 : Universal (edge g312) 17 :=
  combine_pieces g312 g31 g313 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg31) (by exact @boundg313) (by decide) (by decide)

def g310p1 : Rule (edge g310) :=
  labelled_rule g310 g312 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg312) (by exact @boundg3) (by decide) (by decide)

def g315 : Edges 16 := [(0,1), (0,9), (5,1), (6,5), (7,5), (8,5), (10,9), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g316 : Edges 13 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,1), (8,9), (10,8), (10,11), (10,12)]

def g317 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g318 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g319 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg319 : Universal (edge g319) 10 :=
  combine_pieces g319 g305 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg305) (by exact @boundg10) (by decide) (by decide)

def g318p7 : Rule (edge g318) :=
  labelled_rule g318 g3 g319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg319) (by decide) (by decide)

def g318p5 : Rule (edge g318) :=
  labelled_rule g318 g20 g304 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg20) (by exact @boundg304) (by decide) (by decide)

theorem boundg318 : Universal (edge g318) 14 :=
  by_window ([g318p7, g318p5] : List (Rule (edge g318))).get 14 0 7 (by decide) (by decide)

theorem boundg317 : Universal (edge g317) 14 :=
  combine_pieces g317 g318 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg318) (by exact @boundg13) (by decide) (by decide)

def g316p0 : Rule (edge g316) :=
  labelled_rule g316 g3 g317 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg317) (by decide) (by decide)

def g316p8 : Rule (edge g316) :=
  labelled_rule g316 g20 g306 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg20) (by exact @boundg306) (by decide) (by decide)

theorem boundg316 : Universal (edge g316) 20 :=
  by_window ([g316p0, g316p8] : List (Rule (edge g316))).get 20 0 10 (by decide) (by decide)

theorem boundg315 : Universal (edge g315) 20 :=
  combine_pieces g315 g316 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg316) (by exact @boundg24) (by decide) (by decide)

def g310p2 : Rule (edge g310) :=
  labelled_rule g310 g3 g315 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg315) (by decide) (by decide)

theorem proofr10s1 : Universal (edge g310) 30 :=
  ScoreSeed.by_scores ([g310p1, g310p2] : List (Rule (edge g310))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g310) (E:=edge g311) (by decide) middle9 (by decide))

theorem fixed10s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 1 true) 30 :=
  SingleCatalog.placed _ g310 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr10s1) (by decide)

def cell10s1 : ShortWindow.Cell := ⟨10,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 6 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site010Labels ForkSavingsGroup0.site010Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed10s1)⟩

theorem fixed11s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 1 true) 30 :=
  SingleCatalog.placed _ g310 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr10s1) (by decide)

def cell11s1 : ShortWindow.Cell := ⟨11,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 10 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site011Labels ForkSavingsGroup0.site011Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed11s1)⟩

def g320 : Edges 17 := [(0,1), (0,10), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g321 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,0), (10,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle10grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g321) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g321) middle10grade 30 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g321) (edge g2) middle10grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g322 : Edges 16 := [(0,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,12), (13,11), (13,14), (13,15)]

theorem boundg322 : Universal (edge g322) 17 :=
  combine_pieces g322 g169 g313 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg169) (by exact @boundg313) (by decide) (by decide)

def g320p1 : Rule (edge g320) :=
  labelled_rule g320 g322 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg322) (by exact @boundg3) (by decide) (by decide)

def g320p2 : Rule (edge g320) :=
  labelled_rule g320 g24 g316 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 20 (by exact @boundg24) (by exact @boundg316) (by decide) (by decide)

def g323 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (10,9), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g324 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (11,9), (11,12), (11,13)]

def g325 : Edges 14 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (9,11), (10,9), (12,11), (13,11)]

noncomputable def middle11grade : Fin 14 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g325) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g325) middle11grade 24 10 14 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (11,9,true,0), (12,11,false,0), (13,11,false,0), (10,9,false,0), (8,5,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g325) (edge g2) middle11grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g326 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (10,8), (10,11), (10,12)]

def g327 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg327 : Universal (edge g327) 11 :=
  combine_pieces g327 g169 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 7 (by exact @boundg169) (by exact @boundg61) (by decide) (by decide)

theorem boundg326 : Universal (edge g326) 15 :=
  combine_pieces g326 g169 g327 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg169) (by exact @boundg327) (by decide) (by decide)

def g324p0 : Rule (edge g324) :=
  labelled_rule g324 g326 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg326) (by exact @boundg3) (by decide) (by decide)

def g324p1 : Rule (edge g324) :=
  labelled_rule g324 g24 g318 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @boundg24) (by exact @boundg318) (by decide) (by decide)

def g328 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10)]

def g329 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10)]

def g330 : Edges 11 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9)]

noncomputable def middle12grade : Fin 11 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g330) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g330) middle12grade 18 8 9 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (10,9,false,0), (8,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g330) (edge g2) middle12grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g331 : Edges 10 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9)]

def g332 : Edges 6 := [(1,0), (2,0), (3,0), (4,5)]

theorem boundg332 : Universal (edge g332) 6 :=
  LeafCertificates.relabel g332 PortPilot.g39 ([1, 2, 3, 4, 0, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

theorem boundg331 : Universal (edge g331) 10 :=
  combine_pieces g331 g169 g332 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg169) (by exact @boundg332) (by decide) (by decide)

def g329p0 : Rule (edge g329) :=
  labelled_rule g329 g331 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg331) (by exact @boundg3) (by decide) (by decide)

def g329p1 : Rule (edge g329) :=
  labelled_rule g329 g24 g305 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg24) (by exact @boundg305) (by decide) (by decide)

def g333 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

def g334 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg334 : Universal (edge g334) 14 :=
  LeafCertificates.relabel g334 PendantCorners08.g53 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg53) (by decide)

theorem boundg333 : Universal (edge g333) 14 :=
  combine_pieces g333 g334 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    14 1 (by exact @boundg334) (by exact @boundg2) (by decide) (by decide)

def g329p9 : Rule (edge g329) :=
  labelled_rule g329 g3 g333 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg333) (by decide) (by decide)

theorem boundg329 : Universal (edge g329) 18 :=
  ScoreSeed.by_scores ([g329p0, g329p1, g329p9] : List (Rule (edge g329))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g329) (E:=edge g330) (by decide) middle12 (by decide))

theorem boundg328 : Universal (edge g328) 18 :=
  combine_pieces g328 g329 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    18 2 (by exact @boundg329) (by exact @boundg10) (by decide) (by decide)

def g324p11 : Rule (edge g324) :=
  labelled_rule g324 g3 g328 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg3) (by exact @boundg328) (by decide) (by decide)

theorem boundg324 : Universal (edge g324) 24 :=
  ScoreSeed.by_scores ([g324p0, g324p1, g324p11] : List (Rule (edge g324))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g324) (E:=edge g325) (by decide) middle11 (by decide))

theorem boundg323 : Universal (edge g323) 24 :=
  combine_pieces g323 g324 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg324) (by exact @boundg13) (by decide) (by decide)

def g320p0 : Rule (edge g320) :=
  labelled_rule g320 g3 g323 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg3) (by exact @boundg323) (by decide) (by decide)

theorem proofr12s1 : Universal (edge g320) 30 :=
  ScoreSeed.by_scores ([g320p1, g320p2, g320p0] : List (Rule (edge g320))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g320) (E:=edge g321) (by decide) middle10 (by decide))

theorem fixed12s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 1 true) 30 :=
  SingleCatalog.placed _ g320 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr12s1) (by decide)

def cell12s1 : ShortWindow.Cell := ⟨12,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 2 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site012Labels ForkSavingsGroup0.site012Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed12s1)⟩

theorem fixed13s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 1 true) 30 :=
  SingleCatalog.placed _ g320 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr12s1) (by decide)

def cell13s1 : ShortWindow.Cell := ⟨13,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 6 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site013Labels ForkSavingsGroup0.site013Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed13s1)⟩

theorem fixed14s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g110) 1 1 true) 30 :=
  SingleCatalog.placed _ g320 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr12s1) (by decide)

def cell14s1 : ShortWindow.Cell := ⟨14,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g109) 10 true (edge ForkSavingsGroup0.g110) 1
    ForkSavingsGroup0.site014Labels ForkSavingsGroup0.site014Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed14s1)⟩

def g335 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,0), (10,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g336 : Edges 17 := [(0,10), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle13grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g336) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g336) middle13grade 30 8 16 {14}
    [(12,14,false,0), (1,12,false,0), (0,1,true,0), (2,1,true,0), (6,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g336) (edge g2) middle13grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g337 : Edges 16 := [(1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (9,0), (9,10), (11,12), (13,11), (14,13), (15,13)]

def g338 : Edges 12 := [(1,2), (1,3), (1,4), (5,0), (5,6), (7,8), (9,7), (10,9), (11,9)]

def g339 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (6,5), (7,5)]

theorem boundg339 : Universal (edge g339) 9 :=
  combine_pieces g339 g56 g39 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg56) (by exact @boundg39) (by decide) (by decide)

theorem boundg338 : Universal (edge g338) 13 :=
  combine_pieces g338 g31 g339 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg31) (by exact @boundg339) (by decide) (by decide)

theorem boundg337 : Universal (edge g337) 17 :=
  combine_pieces g337 g31 g338 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg31) (by exact @boundg338) (by decide) (by decide)

def g335p1 : Rule (edge g335) :=
  labelled_rule g335 g337 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg337) (by exact @boundg3) (by decide) (by decide)

def g340 : Edges 16 := [(0,1), (5,1), (5,6), (5,7), (5,8), (9,0), (9,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g341 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (6,7), (8,1), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle14grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g341) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g341) middle14grade 22 9 11 {8}
    [(1,8,true,0), (10,8,false,0), (0,1,false,0), (2,1,false,0), (6,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (11,10,false,0), (12,10,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g341) (edge g2) middle14grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g342 : Edges 12 := [(0,1), (5,0), (5,6), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g343 : Edges 9 := [(0,1), (2,0), (2,3), (4,1), (4,5), (6,4), (7,6), (8,6)]

def g344 : Edges 8 := [(0,1), (3,1), (3,4), (5,3), (6,5), (7,5)]

def g345 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg345 : Universal (edge g345) 8 :=
  LeafCertificates.relabel g345 g209 ([6, 5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg209) (by decide)

theorem boundg344 : Universal (edge g344) 8 :=
  combine_pieces g344 g345 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg345) (by exact @boundg2) (by decide) (by decide)

def g343p2 : Rule (edge g343) :=
  labelled_rule g343 g3 g344 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg344) (by decide) (by decide)

def g346 : Edges 5 := [(0,1), (2,0), (2,3)]

theorem boundg346 : Universal (edge g346) 5 :=
  LeafCertificates.relabel g346 g235 ([2, 3, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg235) (by decide)

def g343p4 : Rule (edge g343) :=
  labelled_rule g343 g32 g346 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg346) (by decide) (by decide)

theorem boundg343 : Universal (edge g343) 12 :=
  by_window ([g343p2, g343p4] : List (Rule (edge g343))).get 12 0 5 (by decide) (by decide)

theorem boundg342 : Universal (edge g342) 12 :=
  combine_pieces g342 g343 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg343) (by exact @boundg24) (by decide) (by decide)

def g341p2 : Rule (edge g341) :=
  labelled_rule g341 g3 g342 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg342) (by decide) (by decide)

def g341p1 : Rule (edge g341) :=
  labelled_rule g341 g338 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg338) (by exact @boundg3) (by decide) (by decide)

theorem boundg341 : Universal (edge g341) 22 :=
  ScoreSeed.by_scores ([g341p2, g341p1] : List (Rule (edge g341))).get 22 9 11 (by decide) middle14

theorem boundg340 : Universal (edge g340) 22 :=
  combine_pieces g340 g341 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg341) (by exact @boundg24) (by decide) (by decide)

def g335p2 : Rule (edge g335) :=
  labelled_rule g335 g3 g340 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg3) (by exact @boundg340) (by decide) (by decide)

theorem proofr15s0 : Universal (edge g335) 30 :=
  ScoreSeed.by_scores ([g335p1, g335p2] : List (Rule (edge g335))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g335) (E:=edge g336) (by decide) middle13 (by decide))

theorem fixed15s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g116) 1 1 false) 30 :=
  SingleCatalog.placed _ g335 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr15s0) (by decide)

def cell15s0 : ShortWindow.Cell := ⟨15,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g115) 10 true (edge ForkSavingsGroup0.g116) 1
    ForkSavingsGroup0.site015Labels ForkSavingsGroup0.site015Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed15s0)⟩

def g347 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g348 : Edges 17 := [(0,10), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,10), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle15grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g348) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g348) middle15grade 30 10 16 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (5,2,false,0), (11,10,false,0), (13,12,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g348) (edge g2) middle15grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g349 : Edges 16 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10), (11,12), (13,11), (14,13), (15,13)]

def g350 : Edges 12 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,8), (9,7), (10,9), (11,9)]

theorem boundg350 : Universal (edge g350) 13 :=
  combine_pieces g350 g169 g339 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg169) (by exact @boundg339) (by decide) (by decide)

theorem boundg349 : Universal (edge g349) 17 :=
  combine_pieces g349 g31 g350 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg31) (by exact @boundg350) (by decide) (by decide)

def g347p1 : Rule (edge g347) :=
  labelled_rule g347 g349 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg349) (by exact @boundg3) (by decide) (by decide)

def g351 : Edges 16 := [(0,1), (5,1), (6,5), (7,5), (8,5), (9,0), (9,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g352 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,1), (8,9), (10,8), (11,10), (12,10)]

def g353 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7)]

theorem boundg353 : Universal (edge g353) 10 :=
  combine_pieces g353 g258 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @boundg258) (by exact @boundg2) (by decide) (by decide)

def g352p8 : Rule (edge g352) :=
  labelled_rule g352 g32 g353 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg32) (by exact @boundg353) (by decide) (by decide)

def g354 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g355 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6)]

theorem boundg355 : Universal (edge g355) 8 :=
  combine_pieces g355 g259 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @boundg259) (by exact @boundg2) (by decide) (by decide)

def g354p7 : Rule (edge g354) :=
  labelled_rule g354 g32 g355 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg32) (by exact @boundg355) (by decide) (by decide)

def g354p0 : Rule (edge g354) :=
  labelled_rule g354 g57 g300 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 12 (by exact @boundg57) (by exact @boundg300) (by decide) (by decide)

def g356 : Edges 11 := [(0,1), (2,1), (3,2), (4,0), (4,5), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g357 : Edges 7 := [(0,1), (2,1), (3,2), (4,0), (4,5)]

theorem boundg357 : Universal (edge g357) 7 :=
  combine_pieces g357 g260 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    6 1 (by exact @boundg260) (by exact @boundg2) (by decide) (by decide)

def g356p6 : Rule (edge g356) :=
  labelled_rule g356 g32 g357 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg32) (by exact @boundg357) (by decide) (by decide)

def g356p0 : Rule (edge g356) :=
  labelled_rule g356 g57 g302 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 10 (by exact @boundg57) (by exact @boundg302) (by decide) (by decide)

def g358 : Edges 10 := [(0,1), (2,1), (3,2), (5,1), (5,6), (7,5), (8,7), (9,7)]

def g359 : Edges 9 := [(0,1), (2,1), (3,2), (4,1), (4,5), (6,4), (7,6), (8,6)]

def g359p2 : Rule (edge g359) :=
  labelled_rule g359 g2 g345 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg2) (by exact @boundg345) (by decide) (by decide)

def g360 : Edges 5 := [(0,1), (2,1), (3,2)]

theorem boundg360 : Universal (edge g360) 5 :=
  LeafCertificates.relabel g360 g346 ([3, 2, 0, 1, 4]).get true (by decide) (by decide) (by exact @boundg346) (by decide)

def g359p4 : Rule (edge g359) :=
  labelled_rule g359 g32 g360 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg360) (by decide) (by decide)

theorem boundg359 : Universal (edge g359) 12 :=
  by_window ([g359p2, g359p4] : List (Rule (edge g359))).get 12 1 5 (by decide) (by decide)

theorem boundg358 : Universal (edge g358) 12 :=
  combine_pieces g358 g359 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg359) (by exact @boundg2) (by decide) (by decide)

def g356p4 : Rule (edge g356) :=
  labelled_rule g356 g3 g358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg358) (by decide) (by decide)

theorem boundg356 : Universal (edge g356) 14 :=
  by_window ([g356p6, g356p0, g356p4] : List (Rule (edge g356))).get 14 0 7 (by decide) (by decide)

def g354p3 : Rule (edge g354) :=
  labelled_rule g354 g3 g356 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg356) (by decide) (by decide)

theorem boundg354 : Universal (edge g354) 16 :=
  by_window ([g354p7, g354p0, g354p3] : List (Rule (edge g354))).get 16 0 8 (by decide) (by decide)

def g352p3 : Rule (edge g352) :=
  labelled_rule g352 g3 g354 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg3) (by exact @boundg354) (by decide) (by decide)

theorem boundg352 : Universal (edge g352) 20 :=
  by_window ([g352p8, g352p3] : List (Rule (edge g352))).get 20 0 10 (by decide) (by decide)

theorem boundg351 : Universal (edge g351) 20 :=
  combine_pieces g351 g352 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg352) (by exact @boundg24) (by decide) (by decide)

def g347p2 : Rule (edge g347) :=
  labelled_rule g347 g3 g351 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg351) (by decide) (by decide)

theorem proofr16s0 : Universal (edge g347) 30 :=
  ScoreSeed.by_scores ([g347p1, g347p2] : List (Rule (edge g347))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g347) (E:=edge g348) (by decide) middle15 (by decide))

theorem fixed16s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 1 false) 30 :=
  SingleCatalog.placed _ g347 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr16s0) (by decide)

def cell16s0 : ShortWindow.Cell := ⟨16,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 6 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site016Labels ForkSavingsGroup0.site016Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed16s0)⟩

theorem fixed17s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 1 false) 30 :=
  SingleCatalog.placed _ g347 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr16s0) (by decide)

def cell17s0 : ShortWindow.Cell := ⟨17,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 10 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site017Labels ForkSavingsGroup0.site017Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed17s0)⟩

def g361 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g362 : Edges 17 := [(0,10), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,10), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle16grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g362) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g362) middle16grade 30 10 16 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (14,12,true,0), (11,10,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g362) (edge g2) middle16grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g363 : Edges 16 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10), (11,12), (13,11), (13,14), (13,15)]

def g364 : Edges 12 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,8), (9,7), (9,10), (9,11)]

def g365 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg365 : Universal (edge g365) 9 :=
  combine_pieces g365 g61 g56 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg61) (by exact @boundg56) (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 13 :=
  combine_pieces g364 g169 g365 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg169) (by exact @boundg365) (by decide) (by decide)

theorem boundg363 : Universal (edge g363) 17 :=
  combine_pieces g363 g31 g364 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg31) (by exact @boundg364) (by decide) (by decide)

def g361p1 : Rule (edge g361) :=
  labelled_rule g361 g363 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg363) (by exact @boundg3) (by decide) (by decide)

def g366 : Edges 16 := [(0,1), (5,1), (6,5), (7,5), (8,5), (9,0), (9,10), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g367 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,1), (8,9), (10,8), (10,11), (10,12)]

def g367p8 : Rule (edge g367) :=
  labelled_rule g367 g20 g353 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg20) (by exact @boundg353) (by decide) (by decide)

def g368 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (7,1), (7,8), (9,7), (9,10), (9,11)]

def g368p7 : Rule (edge g368) :=
  labelled_rule g368 g20 g355 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg20) (by exact @boundg355) (by decide) (by decide)

def g369 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (6,1), (6,7), (8,6), (8,9), (8,10)]

def g370 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6), (7,5), (7,8), (7,9)]

def g371 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6)]

def g372 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6)]

def g373 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg373 : Universal (edge g373) 4 :=
  LeafCertificates.relabel g373 g309 ([3, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg309) (by decide)

def g372p2 : Rule (edge g372) :=
  labelled_rule g372 g10 g373 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg10) (by exact @boundg373) (by decide) (by decide)

def g374 : Edges 6 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg374 : Universal (edge g374) 6 :=
  LeafCertificates.relabel g374 g231 ([5, 4, 2, 0, 3, 1]).get true (by decide) (by decide) (by exact @boundg231) (by decide)

def g372p5 : Rule (edge g372) :=
  labelled_rule g372 g3 g374 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg374) (by decide) (by decide)

theorem boundg372 : Universal (edge g372) 8 :=
  by_window ([g372p2, g372p5] : List (Rule (edge g372))).get 8 0 4 (by decide) (by decide)

theorem boundg371 : Universal (edge g371) 9 :=
  combine_pieces g371 g372 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @boundg372) (by exact @boundg10) (by decide) (by decide)

def g370p7 : Rule (edge g370) :=
  labelled_rule g370 g3 g371 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg371) (by decide) (by decide)

def g370p5 : Rule (edge g370) :=
  labelled_rule g370 g20 g374 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg20) (by exact @boundg374) (by decide) (by decide)

theorem boundg370 : Universal (edge g370) 13 :=
  by_window ([g370p7, g370p5] : List (Rule (edge g370))).get 13 0 6 (by decide) (by decide)

theorem boundg369 : Universal (edge g369) 13 :=
  combine_pieces g369 g370 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg370) (by exact @boundg2) (by decide) (by decide)

def g368p5 : Rule (edge g368) :=
  labelled_rule g368 g3 g369 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg369) (by decide) (by decide)

def g375 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (6,7), (6,8)]

def g376 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (4,5)]

def g377 : Edges 6 := [(1,0), (2,1), (3,1), (4,0), (4,5)]

def g377p2 : Rule (edge g377) :=
  labelled_rule g377 g3 g303 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg303) (by decide) (by decide)

def g377p1 : Rule (edge g377) :=
  labelled_rule g377 g10 g56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg10) (by exact @boundg56) (by decide) (by decide)

theorem boundg377 : Universal (edge g377) 8 :=
  by_window ([g377p2, g377p1] : List (Rule (edge g377))).get 8 0 4 (by decide) (by decide)

theorem boundg376 : Universal (edge g376) 8 :=
  combine_pieces g376 g377 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg377) (by exact @boundg10) (by decide) (by decide)

def g375p6 : Rule (edge g375) :=
  labelled_rule g375 g3 g376 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg376) (by decide) (by decide)

def g375p4 : Rule (edge g375) :=
  labelled_rule g375 g20 g301 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg20) (by exact @boundg301) (by decide) (by decide)

theorem boundg375 : Universal (edge g375) 12 :=
  by_window ([g375p6, g375p4] : List (Rule (edge g375))).get 12 0 5 (by decide) (by decide)

def g368p0 : Rule (edge g368) :=
  labelled_rule g368 g57 g375 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 12 (by exact @boundg57) (by exact @boundg375) (by decide) (by decide)

theorem boundg368 : Universal (edge g368) 16 :=
  by_window ([g368p7, g368p5, g368p0] : List (Rule (edge g368))).get 16 0 8 (by decide) (by decide)

def g367p3 : Rule (edge g367) :=
  labelled_rule g367 g3 g368 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg3) (by exact @boundg368) (by decide) (by decide)

theorem boundg367 : Universal (edge g367) 20 :=
  by_window ([g367p8, g367p3] : List (Rule (edge g367))).get 20 0 10 (by decide) (by decide)

theorem boundg366 : Universal (edge g366) 20 :=
  combine_pieces g366 g367 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg367) (by exact @boundg24) (by decide) (by decide)

def g361p2 : Rule (edge g361) :=
  labelled_rule g361 g3 g366 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg366) (by decide) (by decide)

theorem proofr16s1 : Universal (edge g361) 30 :=
  ScoreSeed.by_scores ([g361p1, g361p2] : List (Rule (edge g361))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g361) (E:=edge g362) (by decide) middle16 (by decide))

theorem fixed16s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 1 true) 30 :=
  SingleCatalog.placed _ g361 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr16s1) (by decide)

def cell16s1 : ShortWindow.Cell := ⟨16,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 6 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site016Labels ForkSavingsGroup0.site016Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed16s1)⟩

theorem fixed17s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 1 true) 30 :=
  SingleCatalog.placed _ g361 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr16s1) (by decide)

def cell17s1 : ShortWindow.Cell := ⟨17,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 10 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site017Labels ForkSavingsGroup0.site017Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed17s1)⟩

def g378 : Edges 17 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g379 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (9,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle17grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g379) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g379) middle17grade 30 8 16 {14}
    [(12,14,false,0), (1,12,false,0), (0,1,true,0), (2,1,true,0), (6,1,true,0), (9,0,false,0), (10,9,true,0), (11,9,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g379) (edge g2) middle17grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g380 : Edges 16 := [(0,8), (1,2), (1,3), (1,4), (5,6), (5,7), (9,8), (10,8), (11,12), (13,11), (14,13), (15,13)]

theorem boundg380 : Universal (edge g380) 17 :=
  LeafCertificates.relabel g380 g349 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @boundg349) (by decide)

def g378p1 : Rule (edge g378) :=
  labelled_rule g378 g380 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg380) (by exact @boundg3) (by decide) (by decide)

def g381 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (9,8), (10,8), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g382 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle18grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g382) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g382) middle18grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,true,0), (7,5,true,0), (11,10,false,0), (12,10,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g382) (edge g2) middle18grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g383 : Edges 12 := [(4,0), (4,5), (4,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g384 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g385 : Edges 8 := [(3,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg385 : Universal (edge g385) 8 :=
  combine_pieces g385 g131 g10 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg131) (by exact @boundg10) (by decide) (by decide)

def g384p1 : Rule (edge g384) :=
  labelled_rule g384 g3 g385 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg385) (by decide) (by decide)

def g386 : Edges 5 := [(1,0), (1,2), (1,3)]

theorem boundg386 : Universal (edge g386) 6 :=
  LeafCertificates.relabel g386 g192 ([2, 1, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg192) (by decide)

def g384p4 : Rule (edge g384) :=
  labelled_rule g384 g32 g386 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg32) (by exact @boundg386) (by decide) (by decide)

theorem boundg384 : Universal (edge g384) 12 :=
  by_window ([g384p1, g384p4] : List (Rule (edge g384))).get 12 0 6 (by decide) (by decide)

theorem boundg383 : Universal (edge g383) 12 :=
  combine_pieces g383 g384 g24 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg384) (by exact @boundg24) (by decide) (by decide)

def g382p1 : Rule (edge g382) :=
  labelled_rule g382 g3 g383 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg383) (by decide) (by decide)

def g387 : Edges 12 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

theorem boundg387 : Universal (edge g387) 13 :=
  LeafCertificates.relabel g387 g338 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg338) (by decide)

def g382p0 : Rule (edge g382) :=
  labelled_rule g382 g387 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg387) (by exact @boundg3) (by decide) (by decide)

theorem boundg382 : Universal (edge g382) 22 :=
  ScoreSeed.by_scores ([g382p1, g382p0] : List (Rule (edge g382))).get 22 9 11 (by decide) middle18

theorem boundg381 : Universal (edge g381) 22 :=
  combine_pieces g381 g382 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg382) (by exact @boundg32) (by decide) (by decide)

def g378p0 : Rule (edge g378) :=
  labelled_rule g378 g3 g381 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg3) (by exact @boundg381) (by decide) (by decide)

theorem proofr18s0 : Universal (edge g378) 30 :=
  ScoreSeed.by_scores ([g378p1, g378p0] : List (Rule (edge g378))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g378) (E:=edge g379) (by decide) middle17 (by decide))

theorem fixed18s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g1) 1 1 false) 30 :=
  SingleCatalog.placed _ g378 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr18s0) (by decide)

def cell18s0 : ShortWindow.Cell := ⟨18,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g0) 6 true (edge ForkSavingsGroup1.g1) 1
    ForkSavingsGroup1.site018Labels ForkSavingsGroup1.site018Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed18s0)⟩

def g388 : Edges 17 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g389 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (9,0), (9,10), (9,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle19grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g389) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g389) middle19grade 30 9 16 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (9,0,false,0), (14,12,true,0), (10,9,true,0), (11,9,true,0), (15,14,true,0), (16,14,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,12,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g389) (edge g2) middle19grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g390 : Edges 16 := [(0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (9,8), (10,8), (11,12), (13,11), (14,13), (15,13)]

theorem boundg390 : Universal (edge g390) 17 :=
  LeafCertificates.relabel g390 g294 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @boundg294) (by decide)

def g388p1 : Rule (edge g388) :=
  labelled_rule g388 g390 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg390) (by exact @boundg3) (by decide) (by decide)

def g391 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (9,8), (10,8), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g392 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle20grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g392) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g392) middle20grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (11,10,false,0), (12,10,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g392) (edge g2) middle20grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g393 : Edges 12 := [(4,0), (5,4), (6,4), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg393 : Universal (edge g393) 12 :=
  combine_pieces g393 g300 g24 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg300) (by exact @boundg24) (by decide) (by decide)

def g392p1 : Rule (edge g392) :=
  labelled_rule g392 g3 g393 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg393) (by decide) (by decide)

def g394 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

theorem boundg394 : Universal (edge g394) 13 :=
  LeafCertificates.relabel g394 g287 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg287) (by decide)

def g392p0 : Rule (edge g392) :=
  labelled_rule g392 g394 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg394) (by exact @boundg3) (by decide) (by decide)

theorem boundg392 : Universal (edge g392) 22 :=
  ScoreSeed.by_scores ([g392p1, g392p0] : List (Rule (edge g392))).get 22 9 11 (by decide) middle20

theorem boundg391 : Universal (edge g391) 22 :=
  combine_pieces g391 g392 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg392) (by exact @boundg32) (by decide) (by decide)

def g388p0 : Rule (edge g388) :=
  labelled_rule g388 g3 g391 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg3) (by exact @boundg391) (by decide) (by decide)

def g395 : Edges 13 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g396 : Edges 12 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g397 : Edges 12 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (6,7), (6,8), (9,0), (9,10), (9,11)]

noncomputable def middle21grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g397) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g397) middle21grade 21 8 11 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (9,0,false,0), (3,2,false,0), (4,2,false,0), (10,9,true,0), (11,9,true,0), (5,2,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g397) (edge g2) middle21grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g398 : Edges 11 := [(0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (9,8), (10,8)]

def g399 : Edges 7 := [(0,1), (0,2), (0,3), (5,4), (6,4)]

theorem boundg399 : Universal (edge g399) 8 :=
  LeafCertificates.relabel g399 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg398 : Universal (edge g398) 12 :=
  combine_pieces g398 g42 g399 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg42) (by exact @boundg399) (by decide) (by decide)

def g396p1 : Rule (edge g396) :=
  labelled_rule g396 g398 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg398) (by exact @boundg3) (by decide) (by decide)

def g400 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (9,8), (10,8)]

def g401 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5)]

noncomputable def middle22grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g401) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g401) middle22grade 13 5 6 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g401) (edge g2) middle22grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g402 : Edges 7 := [(4,0), (5,4), (6,4)]

theorem boundg402 : Universal (edge g402) 7 :=
  LeafCertificates.relabel g402 PortBatch.g319 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg319) (by decide)

def g401p1 : Rule (edge g401) :=
  labelled_rule g401 g3 g402 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg402) (by decide) (by decide)

def g401p0 : Rule (edge g401) :=
  labelled_rule g401 g399 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg399) (by exact @boundg3) (by decide) (by decide)

theorem boundg401 : Universal (edge g401) 13 :=
  ScoreSeed.by_scores ([g401p1, g401p0] : List (Rule (edge g401))).get 13 5 6 (by decide) middle22

theorem boundg400 : Universal (edge g400) 13 :=
  combine_pieces g400 g401 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 4 (by exact @boundg401) (by exact @boundg32) (by decide) (by decide)

def g396p0 : Rule (edge g396) :=
  labelled_rule g396 g3 g400 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg3) (by exact @boundg400) (by decide) (by decide)

theorem boundg396 : Universal (edge g396) 21 :=
  ScoreSeed.by_scores ([g396p1, g396p0] : List (Rule (edge g396))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge g396) (E:=edge g397) (by decide) middle21 (by decide))

theorem boundg395 : Universal (edge g395) 21 :=
  combine_pieces g395 g396 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    21 1 (by exact @boundg396) (by exact @boundg2) (by decide) (by decide)

def g388p12 : Rule (edge g388) :=
  labelled_rule g388 g32 g395 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg32) (by exact @boundg395) (by decide) (by decide)

theorem proofr19s0 : Universal (edge g388) 30 :=
  ScoreSeed.by_scores ([g388p1, g388p0, g388p12] : List (Rule (edge g388))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g388) (E:=edge g389) (by decide) middle19 (by decide))

theorem fixed19s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g7) 1 1 false) 30 :=
  SingleCatalog.placed _ g388 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr19s0) (by decide)

def cell19s0 : ShortWindow.Cell := ⟨19,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g6) 6 true (edge ForkSavingsGroup1.g7) 1
    ForkSavingsGroup1.site019Labels ForkSavingsGroup1.site019Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed19s0)⟩

def g403 : Edges 17 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g404 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (9,0), (9,10), (9,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle23grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g404) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g404) middle23grade 30 9 16 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (9,0,false,0), (3,2,false,0), (4,2,false,0), (10,9,true,0), (11,9,true,0), (14,12,true,0), (5,2,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g404) (edge g2) middle23grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g405 : Edges 16 := [(0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (9,8), (10,8), (11,12), (13,11), (13,14), (13,15)]

theorem boundg405 : Universal (edge g405) 17 :=
  LeafCertificates.relabel g405 g312 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @boundg312) (by decide)

def g403p1 : Rule (edge g403) :=
  labelled_rule g403 g405 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg405) (by exact @boundg3) (by decide) (by decide)

def g406 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (9,8), (10,8), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g407 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (10,11), (10,12)]

noncomputable def middle24grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g407) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g407) middle24grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (11,10,true,0), (12,10,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g407) (edge g2) middle24grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g408 : Edges 12 := [(4,0), (5,4), (6,4), (7,0), (7,8), (9,7), (9,10), (9,11)]

theorem boundg408 : Universal (edge g408) 12 :=
  combine_pieces g408 g375 g24 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg375) (by exact @boundg24) (by decide) (by decide)

def g407p1 : Rule (edge g407) :=
  labelled_rule g407 g3 g408 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg408) (by decide) (by decide)

def g409 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

def g410 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg410 : Universal (edge g410) 9 :=
  LeafCertificates.relabel g410 g314 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg314) (by decide)

theorem boundg409 : Universal (edge g409) 13 :=
  combine_pieces g409 g31 g410 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg31) (by exact @boundg410) (by decide) (by decide)

def g407p0 : Rule (edge g407) :=
  labelled_rule g407 g409 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg409) (by exact @boundg3) (by decide) (by decide)

theorem boundg407 : Universal (edge g407) 22 :=
  ScoreSeed.by_scores ([g407p1, g407p0] : List (Rule (edge g407))).get 22 9 11 (by decide) middle24

theorem boundg406 : Universal (edge g406) 22 :=
  combine_pieces g406 g407 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg407) (by exact @boundg32) (by decide) (by decide)

def g403p0 : Rule (edge g403) :=
  labelled_rule g403 g3 g406 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg3) (by exact @boundg406) (by decide) (by decide)

def g403p12 : Rule (edge g403) :=
  labelled_rule g403 g20 g395 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg20) (by exact @boundg395) (by decide) (by decide)

theorem proofr19s1 : Universal (edge g403) 30 :=
  ScoreSeed.by_scores ([g403p1, g403p0, g403p12] : List (Rule (edge g403))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g403) (E:=edge g404) (by decide) middle23 (by decide))

theorem fixed19s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g7) 1 1 true) 30 :=
  SingleCatalog.placed _ g403 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr19s1) (by decide)

def cell19s1 : ShortWindow.Cell := ⟨19,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g6) 6 true (edge ForkSavingsGroup1.g7) 1
    ForkSavingsGroup1.site019Labels ForkSavingsGroup1.site019Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed19s1)⟩

def cells : List ShortWindow.Cell := [cell0s0, cell1s1, cell1s0, cell2s0, cell2s1, cell3s1, cell3s0, cell4s0, cell4s1, cell5s0, cell5s1, cell6s1, cell6s0, cell7s0, cell7s1, cell8s0, cell8s1, cell9s0, cell10s0, cell11s0, cell10s1, cell11s1, cell12s1, cell13s1, cell14s1, cell15s0, cell16s0, cell17s0, cell16s1, cell17s1, cell18s0, cell19s0, cell19s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group0
