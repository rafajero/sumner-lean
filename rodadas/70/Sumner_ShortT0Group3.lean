import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group3
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (14,13), (15,13)]

def g1 : Edges 16 := [(1,0), (1,2), (1,7), (2,3), (3,4), (5,4), (6,4), (7,12), (8,0), (8,9), (10,9), (10,11), (12,13), (13,14), (13,15)]

def targetg0at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0]).get

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg0at28mid : PortOrder.Middle (edge g1) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) targetg0at28grade 28 13 15 {13}
    [(12,13,false,0), (7,12,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (8,0,false,0), (3,2,true,0), (9,8,true,0), (4,3,true,0), (10,9,false,0), (5,4,false,0), (6,4,false,0), (11,10,true,0), (14,13,true,0), (15,13,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) targetg0at28grade {13} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 0 := []

def g4 : Edges 15 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (8,7), (8,9), (10,9), (11,6), (12,11), (13,12), (14,12)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g5 : Edges 11 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g6 : Edges 4 := [(1,0), (1,2), (3,2)]

def g7 : Edges 10 := [(1,0), (2,1), (5,0), (6,5), (7,6), (8,7), (9,7)]

def g8 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5), (7,5)]

def g9 : Edges 2 := []

def g10 : Edges 5 := [(1,0), (2,1), (3,0), (4,3)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg10 : Universal (edge g10) 5 :=
  LeafCertificates.relabel g10 PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

def g8p5 : Rule (edge g8) :=
  labelled_rule g8 g9 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5)]

def g12 : Edges 5 := [(1,0), (2,1), (3,2), (4,3)]

theorem boundg12 : Universal (edge g12) 5 :=
  LeafCertificates.relabel g12 PortBatch.g585 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

def g11p1 : Rule (edge g11) :=
  labelled_rule g11 g2 g12 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 3 := [(1,0), (2,1)]

theorem boundg13 : Universal (edge g13) 3 :=
  LeafCertificates.relabel g13 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g11p3 : Rule (edge g11) :=
  labelled_rule g11 g13 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg13) (by exact @boundg13) (by decide) (by decide)

def g14 : Edges 2 := [(1,0)]

def g15 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg14 : Universal (edge g14) 2 :=
  LeafCertificates.relabel g14 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg15 : Universal (edge g15) 4 :=
  LeafCertificates.relabel g15 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g11p4 : Rule (edge g11) :=
  labelled_rule g11 g14 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 7 :=
  by_window ([g11p1, g11p3, g11p4] : List (Rule (edge g11))).get 7 1 3 (by decide) (by decide)

def g8p6 : Rule (edge g8) :=
  labelled_rule g8 g3 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg11) (by decide) (by decide)

def g16 : Edges 3 := [(1,0), (2,0)]

theorem boundg16 : Universal (edge g16) 4 :=
  LeafCertificates.relabel g16 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g8p4 : Rule (edge g8) :=
  labelled_rule g8 g16 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg16) (by exact @boundg15) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 9 :=
  by_window ([g8p5, g8p6, g8p4] : List (Rule (edge g8))).get 9 0 4 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 10 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 2 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g5p3 : Rule (edge g5) :=
  labelled_rule g5 g3 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg7) (by decide) (by decide)

def g17 : Edges 4 := [(1,0), (1,2), (1,3)]

def g18 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg17 : Universal (edge g17) 6 :=
  LeafCertificates.relabel g17 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg18 : Universal (edge g18) 7 :=
  LeafCertificates.relabel g18 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g5p1 : Rule (edge g5) :=
  labelled_rule g5 g17 g18 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 7 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 3 := [(0,1), (0,2)]

def g20 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4)]

theorem boundg19 : Universal (edge g19) 4 :=
  LeafCertificates.relabel g19 g16 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg16) (by decide)

def g21 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg21 : Universal (edge g21) 4 :=
  LeafCertificates.relabel g21 g15 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @boundg15) (by decide)

def g20p4 : Rule (edge g20) :=
  labelled_rule g20 g9 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg21) (by decide) (by decide)

def g20p1 : Rule (edge g20) :=
  labelled_rule g20 g3 g18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg3) (by exact @boundg18) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 9 :=
  by_window ([g20p4, g20p1] : List (Rule (edge g20))).get 9 0 4 (by decide) (by decide)

def g5p2 : Rule (edge g5) :=
  labelled_rule g5 g19 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg19) (by exact @boundg20) (by decide) (by decide)

def g22 : Edges 4 := [(1,0), (2,1), (3,1)]

def g23 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

theorem boundg22 : Universal (edge g22) 5 :=
  LeafCertificates.relabel g22 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g24 : Edges 5 := [(1,0), (2,1), (3,2), (3,4)]

theorem boundg24 : Universal (edge g24) 5 :=
  PortSmall.certified g24 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 0, 3, 4]).get, ([2, 4, 3, 0, 1]).get, ([4, 2, 1, 0, 3]).get] (by decide) (by decide) (by decide)

def g23p4 : Rule (edge g23) :=
  labelled_rule g23 g24 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg24) (by exact @boundg3) (by decide) (by decide)

def g23p2 : Rule (edge g23) :=
  labelled_rule g23 g19 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg19) (by exact @boundg14) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 8 :=
  by_window ([g23p4, g23p2] : List (Rule (edge g23))).get 8 4 0 (by decide) (by decide)

def g5p6 : Rule (edge g5) :=
  labelled_rule g5 g22 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 14 :=
  by_window ([g5p3, g5p1, g5p2, g5p6] : List (Rule (edge g5))).get 14 0 7 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg4 : Universal (edge g4) 15 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g25 : Edges 15 := [(0,7), (2,1), (3,2), (3,4), (3,5), (8,7), (8,9), (10,9), (11,6), (12,11), (13,12), (14,12)]

def g26 : Edges 5 := [(0,1), (2,1), (2,3), (4,3)]

def g27 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PortBatch.g603 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg603) (by decide)

def g28 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

def g29 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg28 : Universal (edge g28) 7 :=
  LeafCertificates.relabel g28 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg29 : Universal (edge g29) 6 :=
  LeafCertificates.relabel g29 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg27 : Universal (edge g27) 11 :=
  combine_pieces g27 g28 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 6 (by exact @boundg28) (by exact @boundg29) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  combine_pieces g25 g26 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g25 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg25) (by exact @boundg3) (by decide) (by decide)

theorem targetg0at28 : Universal (edge g0) 28 :=
  ScoreSeed.by_scores ([g0p0, g0p1] : List (Rule (edge g0))).get 28 12 14 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) targetg0at28mid (by decide))

theorem fixed68s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g96) 7 0 false) 28 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg0at28) (by decide)

def cell68s0 : ShortWindow.Cell := ⟨68,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g95) 8 true (edge ForkSavingsGroup3.g96) 7
    ForkSavingsGroup3.site068Labels ForkSavingsGroup3.site068Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed68s0)⟩

def g30 : Edges 16 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (14,13), (15,13)]

def g31 : Edges 15 := [(0,1), (2,1), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (12,11), (13,12), (14,12)]

def g32 : Edges 12 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7), (8,3), (9,8), (10,9), (11,9)]

def g33 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,3), (8,7), (9,8), (10,8)]

def g34 : Edges 8 := [(0,1), (2,1), (3,1), (4,3), (5,4), (6,5), (7,5)]

def g35 : Edges 3 := [(1,0), (1,2)]

def g36 : Edges 7 := [(3,2), (4,3), (5,4), (6,4)]

theorem boundg36 : Universal (edge g36) 7 :=
  LeafCertificates.relabel g36 PendantCorners06.g63 ([2, 3, 4, 1, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg63) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g36 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg36) (by exact @boundg3) (by decide) (by decide)

def g37 : Edges 3 := [(0,1), (2,1)]

theorem boundg37 : Universal (edge g37) 4 :=
  LeafCertificates.relabel g37 g19 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

def g34p3 : Rule (edge g34) :=
  labelled_rule g34 g22 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg22) (by exact @boundg37) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 11 :=
  by_window ([g34p1, g34p3] : List (Rule (edge g34))).get 11 5 0 (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 4 :=
  LeafCertificates.relabel g35 g37 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg37) (by decide)

theorem boundg33 : Universal (edge g33) 12 :=
  combine_pieces g33 g34 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg34) (by exact @boundg35) (by decide) (by decide)

def g32p4 : Rule (edge g32) :=
  labelled_rule g32 g3 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg33) (by decide) (by decide)

def g38 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg38 : Universal (edge g38) 4 :=
  LeafCertificates.relabel g38 g6 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg6) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g38 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg38) (by exact @boundg20) (by decide) (by decide)

def g39 : Edges 7 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

def g39p0 : Rule (edge g39) :=
  labelled_rule g39 g38 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg38) (by exact @boundg14) (by decide) (by decide)

def g40 : Edges 6 := [(0,1), (2,1), (3,0), (4,5)]

theorem boundg40 : Universal (edge g40) 6 :=
  LeafCertificates.relabel g40 PortPilot.g82 ([0, 1, 2, 3, 5, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g39p4 : Rule (edge g39) :=
  labelled_rule g39 g40 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg40) (by exact @boundg3) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 8 :=
  by_window ([g39p0, g39p4] : List (Rule (edge g39))).get 8 4 0 (by decide) (by decide)

def g32p3 : Rule (edge g32) :=
  labelled_rule g32 g22 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg22) (by exact @boundg39) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 16 :=
  by_window ([g32p4, g32p0, g32p3] : List (Rule (edge g32))).get 16 0 8 (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 16 :=
  combine_pieces g31 g32 g16 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg32) (by exact @boundg16) (by decide) (by decide)

def g30p3 : Rule (edge g30) :=
  labelled_rule g30 g3 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg3) (by exact @boundg31) (by decide) (by decide)

def g41 : Edges 4 := [(0,1), (2,1), (3,1)]

def g42 : Edges 11 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (8,7), (9,8), (10,8)]

theorem boundg41 : Universal (edge g41) 6 :=
  LeafCertificates.relabel g41 g17 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

def g43 : Edges 10 := [(0,1), (2,1), (3,0), (3,4), (6,2), (7,6), (8,7), (9,7)]

def g44 : Edges 9 := [(0,1), (2,1), (3,0), (3,4), (5,2), (6,5), (7,6), (8,6)]

def g45 : Edges 6 := [(0,1), (2,1), (3,0), (3,4), (5,2)]

def g46 : Edges 2 := [(0,1)]

theorem boundg46 : Universal (edge g46) 2 :=
  LeafCertificates.relabel g46 g14 ([1, 0]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g46 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inr (.inl 2)]).get
    2 3 (by exact @boundg46) (by exact @boundg13) (by decide) (by decide)

def g47 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg47 : Universal (edge g47) 4 :=
  LeafCertificates.relabel g47 g21 ([2, 3, 0, 1]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g2 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg47) (by decide) (by decide)

def g48 : Edges 5 := [(0,1), (2,1), (4,2)]

theorem boundg48 : Universal (edge g48) 5 :=
  LeafCertificates.relabel g48 PortBatch.g518 ([2, 1, 0, 4, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g45p3 : Rule (edge g45) :=
  labelled_rule g45 g3 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg48) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 6 :=
  by_window ([g45p0, g45p2, g45p3] : List (Rule (edge g45))).get 6 0 3 (by decide) (by decide)

def g44p6 : Rule (edge g44) :=
  labelled_rule g44 g9 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg45) (by decide) (by decide)

def g49 : Edges 8 := [(0,1), (2,1), (3,0), (3,4), (5,2), (6,5), (7,6)]

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g46 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg46) (by exact @boundg12) (by decide) (by decide)

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g13 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg13) (by exact @boundg47) (by decide) (by decide)

def g50 : Edges 7 := [(0,1), (2,1), (4,2), (5,4), (6,5)]

def g51 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,4)]

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g13 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg13) (by exact @boundg46) (by decide) (by decide)

def g52 : Edges 4 := [(0,1), (2,1), (3,2)]

theorem boundg52 : Universal (edge g52) 4 :=
  LeafCertificates.relabel g52 g47 ([3, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg47) (by decide)

def g51p4 : Rule (edge g51) :=
  labelled_rule g51 g2 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg52) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 7 :=
  by_window ([g51p2, g51p4] : List (Rule (edge g51))).get 7 1 2 (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 7 :=
  combine_pieces g50 g51 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg51) (by exact @boundg2) (by decide) (by decide)

def g49p3 : Rule (edge g49) :=
  labelled_rule g49 g3 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg50) (by decide) (by decide)

def g49p6 : Rule (edge g49) :=
  labelled_rule g49 g2 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 6 (by exact @boundg2) (by exact @boundg45) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 8 :=
  by_window ([g49p0, g49p2, g49p3, g49p6] : List (Rule (edge g49))).get 8 0 4 (by decide) (by decide)

def g44p7 : Rule (edge g44) :=
  labelled_rule g44 g3 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg49) (by decide) (by decide)

def g53 : Edges 5 := [(0,1), (2,1), (3,0), (3,4)]

theorem boundg53 : Universal (edge g53) 5 :=
  PortSmall.certified g53 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 2, 3]).get, ([0, 2, 1, 3, 4]).get, ([2, 3, 0, 1, 4]).get, ([2, 0, 3, 1, 4]).get, ([0, 3, 2, 4, 1]).get, ([1, 2, 0, 3, 4]).get, ([1, 3, 2, 0, 4]).get] (by decide) (by decide) (by decide)

def g44p5 : Rule (edge g44) :=
  labelled_rule g44 g16 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg16) (by exact @boundg53) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 10 :=
  by_window ([g44p6, g44p7, g44p5] : List (Rule (edge g44))).get 10 0 5 (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 10 :=
  combine_pieces g43 g44 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg44) (by exact @boundg2) (by decide) (by decide)

def g42p5 : Rule (edge g42) :=
  labelled_rule g42 g3 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg43) (by decide) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g38 g18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg38) (by exact @boundg18) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 14 :=
  by_window ([g42p5, g42p0] : List (Rule (edge g42))).get 14 0 7 (by decide) (by decide)

def g30p2 : Rule (edge g30) :=
  labelled_rule g30 g41 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    6 14 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

theorem targetg30at28 : Universal (edge g30) 28 :=
  by_window ([g30p3, g30p2] : List (Rule (edge g30))).get 28 0 14 (by decide) (by decide)

theorem fixed71s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g111) 7 0 false) 28 :=
  SingleCatalog.placed _ g30 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg30at28) (by decide)

def cell71s0 : ShortWindow.Cell := ⟨71,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g110) 8 true (edge ForkSavingsGroup3.g111) 7
    ForkSavingsGroup3.site071Labels ForkSavingsGroup3.site071Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed71s0)⟩

def g54 : Edges 16 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (14,13), (15,13)]

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g38 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 14 (by exact @boundg38) (by exact @boundg5) (by decide) (by decide)

def g55 : Edges 15 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,7), (12,11), (13,12), (14,12)]

def g56 : Edges 12 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,7), (9,8), (10,9), (11,9)]

def g57 : Edges 11 := [(0,1), (2,1), (3,2), (6,1), (7,6), (8,7), (9,8), (10,8)]

def g58 : Edges 9 := [(0,1), (2,1), (3,2), (4,1), (5,4), (6,5), (7,6), (8,6)]

def g59 : Edges 8 := [(2,1), (4,3), (5,4), (6,5), (7,5)]

def g60 : Edges 3 := [(2,1)]

theorem boundg60 : Universal (edge g60) 3 :=
  LeafCertificates.relabel g60 PortBatch.g117 ([1, 2, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg59 : Universal (edge g59) 8 :=
  combine_pieces g59 g29 g60 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg29) (by exact @boundg60) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g59 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg59) (by exact @boundg3) (by decide) (by decide)

def g58p4 : Rule (edge g58) :=
  labelled_rule g58 g22 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg22) (by exact @boundg52) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 12 :=
  by_window ([g58p1, g58p4] : List (Rule (edge g58))).get 12 5 0 (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 12 :=
  combine_pieces g57 g58 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg58) (by exact @boundg9) (by decide) (by decide)

def g56p4 : Rule (edge g56) :=
  labelled_rule g56 g3 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg57) (by decide) (by decide)

def g61 : Edges 7 := [(0,1), (2,1), (3,2), (4,3), (5,4), (6,4)]

theorem boundg61 : Universal (edge g61) 9 :=
  LeafCertificates.relabel g61 g20 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

def g56p2 : Rule (edge g56) :=
  labelled_rule g56 g17 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 9 (by exact @boundg17) (by exact @boundg61) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 18 :=
  by_window ([g56p4, g56p2] : List (Rule (edge g56))).get 18 0 9 (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 18 :=
  combine_pieces g55 g56 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @boundg56) (by exact @boundg35) (by decide) (by decide)

def g54p8 : Rule (edge g54) :=
  labelled_rule g54 g3 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg55) (by decide) (by decide)

theorem targetg54at28 : Universal (edge g54) 28 :=
  by_window ([g54p0, g54p8] : List (Rule (edge g54))).get 28 0 14 (by decide) (by decide)

theorem fixed72s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g1) 7 0 false) 28 :=
  SingleCatalog.placed _ g54 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg54at28) (by decide)

def cell72s0 : ShortWindow.Cell := ⟨72,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g0) 8 true (edge ForkSavingsGroup4.g1) 7
    ForkSavingsGroup4.site072Labels ForkSavingsGroup4.site072Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed72s0)⟩

def g62 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8), (12,11), (13,12), (14,13), (15,13)]

def g63 : Edges 16 := [(1,0), (1,2), (1,7), (2,3), (4,3), (5,3), (6,3), (7,8), (8,9), (8,10), (11,0), (11,12), (12,13), (13,14), (13,15)]

def targetg62at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg62at28mid : PortOrder.Middle (edge g63) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g63) targetg62at28grade 28 12 15 {8}
    [(7,8,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,true,0), (12,11,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g63) (edge g2) targetg62at28grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g64 : Edges 15 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7), (11,10), (12,11), (13,12), (14,12)]

def g65 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

def g66 : Edges 9 := [(1,0), (5,0), (6,5), (7,6), (8,6)]

def g67 : Edges 6 := [(1,0), (2,0), (3,2), (4,3), (5,3)]

def g68 : Edges 3 := []

def g69 : Edges 5 := [(1,0), (2,0), (3,2), (4,3)]

theorem boundg69 : Universal (edge g69) 5 :=
  LeafCertificates.relabel g69 g24 ([3, 4, 2, 1, 0]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

def g67p4 : Rule (edge g67) :=
  labelled_rule g67 g3 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg69) (by decide) (by decide)

def g67p3 : Rule (edge g67) :=
  labelled_rule g67 g9 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg16) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 8 :=
  by_window ([g67p4, g67p3] : List (Rule (edge g67))).get 8 0 4 (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 3 :=
  LeafCertificates.relabel g68 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg66 : Universal (edge g66) 9 :=
  combine_pieces g66 g67 g68 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg67) (by exact @boundg68) (by decide) (by decide)

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g3 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg66) (by decide) (by decide)

def g70 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg70 : Universal (edge g70) 6 :=
  LeafCertificates.relabel g70 g41 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg41) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g70 g29 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 6 (by exact @boundg70) (by exact @boundg29) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 15 :=
  by_window ([g65p2, g65p1] : List (Rule (edge g65))).get 15 0 6 (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 16 :=
  combine_pieces g64 g65 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 6 (by exact @boundg65) (by exact @boundg29) (by decide) (by decide)

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g3 g64 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg3) (by exact @boundg64) (by decide) (by decide)

def g71 : Edges 15 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (8,7), (9,7), (11,10), (12,11), (13,12), (14,12)]

def g72 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g73 : Edges 10 := [(0,5), (2,1), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg72 : Universal (edge g72) 8 :=
  LeafCertificates.relabel g72 PortBatch.g84 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g74 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

theorem boundg74 : Universal (edge g74) 8 :=
  LeafCertificates.relabel g74 g67 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg67) (by decide)

theorem boundg73 : Universal (edge g73) 11 :=
  combine_pieces g73 g74 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg74) (by exact @boundg22) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 16 :=
  combine_pieces g71 g72 g73 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg72) (by exact @boundg73) (by decide) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g71 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg71) (by exact @boundg3) (by decide) (by decide)

theorem targetg62at28 : Universal (edge g62) 28 :=
  ScoreSeed.by_scores ([g62p0, g62p1] : List (Rule (edge g62))).get 28 12 15 (by decide) (PortOrder.turn_middle (D:=edge g62) (E:=edge g63) (by decide) targetg62at28mid (by decide))

theorem fixed76s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g47) 11 0 false) 28 :=
  SingleCatalog.placed _ g62 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg62at28) (by decide)

def cell76s0 : ShortWindow.Cell := ⟨76,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g46) 12 true (edge ForkSavingsGroup4.g47) 11
    ForkSavingsGroup4.site076Labels ForkSavingsGroup4.site076Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed76s0)⟩

def g75 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (14,13), (15,13)]

def g76 : Edges 4 := []

def g77 : Edges 11 := [(0,1), (0,4), (0,5), (0,6), (7,0), (8,7), (9,8), (10,8)]

theorem boundg76 : Universal (edge g76) 4 :=
  LeafCertificates.relabel g76 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g78 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,5), (7,6), (8,6)]

def g78p0 : Rule (edge g78) :=
  labelled_rule g78 g22 g76 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg22) (by exact @boundg76) (by decide) (by decide)

def g79 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (5,0)]

theorem boundg79 : Universal (edge g79) 9 :=
  LeafCertificates.relabel g79 PortBatch.g290 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

def g78p6 : Rule (edge g78) :=
  labelled_rule g78 g9 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg79) (by decide) (by decide)

def g80 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg80 : Universal (edge g80) 8 :=
  LeafCertificates.relabel g80 g72 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg72) (by decide)

def g78p5 : Rule (edge g78) :=
  labelled_rule g78 g16 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg16) (by exact @boundg80) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 13 :=
  by_window ([g78p0, g78p6, g78p5] : List (Rule (edge g78))).get 13 2 4 (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 13 :=
  combine_pieces g77 g78 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg78) (by exact @boundg9) (by decide) (by decide)

def g75p2 : Rule (edge g75) :=
  labelled_rule g75 g76 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 13 (by exact @boundg76) (by exact @boundg77) (by decide) (by decide)

def g81 : Edges 15 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (11,0), (12,11), (13,12), (14,12)]

def g82 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

def g83 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

theorem boundg83 : Universal (edge g83) 11 :=
  LeafCertificates.relabel g83 PendantCases.g671 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

theorem boundg82 : Universal (edge g82) 11 :=
  combine_pieces g82 g83 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg83) (by exact @boundg68) (by decide) (by decide)

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g22 g82 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg22) (by exact @boundg82) (by decide) (by decide)

def g84 : Edges 12 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (11,0)]

noncomputable def middle0grade : Fin 12 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g84) 17 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g84) middle0grade 17 4 8 {0}
    [(1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g84) (edge g2) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g2 g82 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg2) (by exact @boundg82) (by decide) (by decide)

def g85 : Edges 11 := [(0,7), (0,8), (0,9), (1,2), (1,3), (4,1), (5,1), (6,1), (10,0)]

def g86 : Edges 6 := [(0,1), (0,2), (3,0), (4,0), (5,0)]

def g87 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

theorem boundg86 : Universal (edge g86) 9 :=
  LeafCertificates.relabel g86 PortBatch.g379 ([1, 4, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg87 : Universal (edge g87) 7 :=
  LeafCertificates.relabel g87 PortPilot.g3 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg85 : Universal (edge g85) 13 :=
  combine_pieces g85 g86 g87 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg86) (by exact @boundg87) (by decide) (by decide)

def g84p1 : Rule (edge g84) :=
  labelled_rule g84 g85 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg85) (by exact @boundg3) (by decide) (by decide)

def g88 : Edges 8 := [(0,1), (0,4), (0,5), (0,6), (7,0)]

theorem boundg88 : Universal (edge g88) 9 :=
  LeafCertificates.relabel g88 PendantCases.g68 ([1, 2, 6, 7, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @PendantCases.boundg68) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g68 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 9 (by exact @boundg68) (by exact @boundg88) (by decide) (by decide)

def g89 : Edges 11 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (10,0)]

theorem boundg89 : Universal (edge g89) 16 :=
  LeafCertificates.relabel g89 PendantCases.g445 ([6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PendantCases.boundg445) (by decide)

def g84p5 : Rule (edge g84) :=
  labelled_rule g84 g3 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg89) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 17 :=
  ScoreSeed.by_scores ([g84p0, g84p1, g84p2, g84p5] : List (Rule (edge g84))).get 17 4 8 (by decide) middle0

def g81p12 : Rule (edge g81) :=
  labelled_rule g81 g9 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1]).get
    2 17 (by exact @boundg9) (by exact @boundg84) (by decide) (by decide)

def g90 : Edges 14 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (10,0), (11,10), (12,11), (13,11)]

def g91 : Edges 9 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

theorem boundg91 : Universal (edge g91) 9 :=
  LeafCertificates.relabel g91 PendantCases.g400 ([5, 4, 6, 7, 0, 8, 1, 2, 3]).get true (by decide) (by decide) (by exact @PendantCases.boundg400) (by decide)

def g90p0 : Rule (edge g90) :=
  labelled_rule g90 g22 g91 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 9 (by exact @boundg22) (by exact @boundg91) (by decide) (by decide)

def g90p2 : Rule (edge g90) :=
  labelled_rule g90 g9 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @boundg9) (by exact @boundg77) (by decide) (by decide)

def g92 : Edges 13 := [(0,1), (0,6), (0,7), (0,8), (2,1), (2,3), (2,4), (5,2), (9,0), (10,9), (11,10), (12,10)]

def g93 : Edges 8 := [(1,0), (1,2), (1,3), (4,1)]

theorem boundg93 : Universal (edge g93) 8 :=
  LeafCertificates.relabel g93 PendantCases.g449 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg449) (by decide)

def g92p0 : Rule (edge g92) :=
  labelled_rule g92 g22 g93 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg22) (by exact @boundg93) (by decide) (by decide)

def g92p2 : Rule (edge g92) :=
  labelled_rule g92 g2 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg2) (by exact @boundg77) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 18 :=
  by_window ([g92p0, g92p2] : List (Rule (edge g92))).get 18 1 8 (by decide) (by decide)

def g90p5 : Rule (edge g90) :=
  labelled_rule g90 g3 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg3) (by exact @boundg92) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 20 :=
  by_window ([g90p0, g90p2, g90p5] : List (Rule (edge g90))).get 20 0 9 (by decide) (by decide)

def g81p5 : Rule (edge g81) :=
  labelled_rule g81 g3 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg3) (by exact @boundg90) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 22 :=
  by_window ([g81p0, g81p12, g81p5] : List (Rule (edge g81))).get 22 0 11 (by decide) (by decide)

def g75p5 : Rule (edge g75) :=
  labelled_rule g75 g3 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg3) (by exact @boundg81) (by decide) (by decide)

theorem proofr77s0 : Universal (edge g75) 28 :=
  by_window ([g75p2, g75p5] : List (Rule (edge g75))).get 28 0 13 (by decide) (by decide)

theorem fixed77s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g56) 0 0 false) 28 :=
  SingleCatalog.placed _ g75 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr77s0) (by decide)

def cell77s0 : ShortWindow.Cell := ⟨77,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g55) 9 true (edge ForkSavingsGroup4.g56) 0
    ForkSavingsGroup4.site077Labels ForkSavingsGroup4.site077Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed77s0)⟩

def g94 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (13,14), (13,15)]

def g95 : Edges 11 := [(0,1), (0,4), (0,5), (0,6), (7,0), (8,7), (8,9), (8,10)]

def g96 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,5), (6,7), (6,8)]

def g97 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (5,0)]

theorem boundg97 : Universal (edge g97) 9 :=
  LeafCertificates.relabel g97 g88 ([0, 1, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @boundg88) (by decide)

def g96p6 : Rule (edge g96) :=
  labelled_rule g96 g3 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg3) (by exact @boundg97) (by decide) (by decide)

def g96p0 : Rule (edge g96) :=
  labelled_rule g96 g17 g76 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg17) (by exact @boundg76) (by decide) (by decide)

def g96p5 : Rule (edge g96) :=
  labelled_rule g96 g19 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg19) (by exact @boundg80) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 14 :=
  by_window ([g96p6, g96p0, g96p5] : List (Rule (edge g96))).get 14 0 4 (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 14 :=
  combine_pieces g95 g96 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg96) (by exact @boundg9) (by decide) (by decide)

def g94p2 : Rule (edge g94) :=
  labelled_rule g94 g76 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 14 (by exact @boundg76) (by exact @boundg95) (by decide) (by decide)

def g98 : Edges 15 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0)]

def g99 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0)]

def g99p2 : Rule (edge g99) :=
  labelled_rule g99 g76 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 9 (by exact @boundg76) (by exact @boundg88) (by decide) (by decide)

def g100 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,1)]

def g101 : Edges 8 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,1)]

theorem boundg101 : Universal (edge g101) 13 :=
  LeafCertificates.relabel g101 PendantCases.g770 ([0, 1, 6, 7, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg770) (by decide)

theorem boundg100 : Universal (edge g100) 13 :=
  combine_pieces g100 g101 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg101) (by exact @boundg68) (by decide) (by decide)

def g99p0 : Rule (edge g99) :=
  labelled_rule g99 g2 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg2) (by exact @boundg100) (by decide) (by decide)

def g99p5 : Rule (edge g99) :=
  labelled_rule g99 g3 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg84) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 18 :=
  by_window ([g99p2, g99p0, g99p5] : List (Rule (edge g99))).get 18 0 9 (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 18 :=
  combine_pieces g98 g99 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg99) (by exact @boundg9) (by decide) (by decide)

def g94p13 : Rule (edge g94) :=
  labelled_rule g94 g3 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg98) (by decide) (by decide)

theorem targetg94at28 : Universal (edge g94) 28 :=
  by_window ([g94p2, g94p13] : List (Rule (edge g94))).get 28 0 14 (by decide) (by decide)

theorem fixed77s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g56) 0 0 true) 28 :=
  SingleCatalog.placed _ g94 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg94at28) (by decide)

def cell77s1 : ShortWindow.Cell := ⟨77,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g55) 9 true (edge ForkSavingsGroup4.g56) 0
    ForkSavingsGroup4.site077Labels ForkSavingsGroup4.site077Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed77s1)⟩

def g102 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (14,13), (15,13)]

def g103 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g104 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg104 : Universal (edge g104) 13 :=
  LeafCertificates.relabel g104 PendantCases.g761 ([0, 1, 7, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg761) (by decide)

theorem boundg103 : Universal (edge g103) 13 :=
  combine_pieces g103 g104 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg104) (by exact @boundg68) (by decide) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g22 g103 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg22) (by exact @boundg103) (by decide) (by decide)

def g105 : Edges 15 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (11,0), (12,11), (13,12), (14,12)]

def g106 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

theorem boundg106 : Universal (edge g106) 11 :=
  LeafCertificates.relabel g106 PendantCases.g749 ([5, 0, 6, 1, 2, 3, 4, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg749) (by decide)

def g105p0 : Rule (edge g105) :=
  labelled_rule g105 g22 g106 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg22) (by exact @boundg106) (by decide) (by decide)

def g107 : Edges 12 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (11,0)]

noncomputable def middle1grade : Fin 12 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g107) 17 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g107) middle1grade 17 4 8 {0}
    [(1,0,true,0), (8,0,true,0), (2,1,false,0), (3,2,true,0), (9,0,true,0), (10,0,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g107) (edge g2) middle1grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g2 g106 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg2) (by exact @boundg106) (by decide) (by decide)

def g108 : Edges 11 := [(0,7), (0,8), (0,9), (1,2), (3,1), (4,1), (5,1), (6,1), (10,0)]

def g109 : Edges 6 := [(0,1), (2,0), (3,0), (4,0), (5,0)]

theorem boundg109 : Universal (edge g109) 9 :=
  LeafCertificates.relabel g109 g79 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg79) (by decide)

theorem boundg108 : Universal (edge g108) 13 :=
  combine_pieces g108 g109 g87 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg109) (by exact @boundg87) (by decide) (by decide)

def g107p1 : Rule (edge g107) :=
  labelled_rule g107 g108 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg108) (by exact @boundg3) (by decide) (by decide)

def g110 : Edges 7 := [(0,1), (0,3), (0,4), (0,5), (6,0)]

theorem boundg110 : Universal (edge g110) 9 :=
  LeafCertificates.relabel g110 PortBatch.g504 ([1, 0, 6, 3, 4, 5, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

def g107p2 : Rule (edge g107) :=
  labelled_rule g107 g76 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg76) (by exact @boundg110) (by decide) (by decide)

def g111 : Edges 11 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (10,0)]

theorem boundg111 : Universal (edge g111) 16 :=
  LeafCertificates.relabel g111 PendantCases.g399 ([1, 0, 6, 10, 7, 8, 9, 3, 4, 5, 2]).get false (by decide) (by decide) (by exact @PendantCases.boundg399) (by decide)

def g107p4 : Rule (edge g107) :=
  labelled_rule g107 g3 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg111) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 17 :=
  ScoreSeed.by_scores ([g107p0, g107p1, g107p2, g107p4] : List (Rule (edge g107))).get 17 4 8 (by decide) middle1

def g105p12 : Rule (edge g105) :=
  labelled_rule g105 g9 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1]).get
    2 17 (by exact @boundg9) (by exact @boundg107) (by decide) (by decide)

def g112 : Edges 14 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (10,0), (11,10), (12,11), (13,11)]

def g113 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg113 : Universal (edge g113) 9 :=
  LeafCertificates.relabel g113 g91 ([4, 1, 5, 0, 2, 3, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg91) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g22 g113 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 9 (by exact @boundg22) (by exact @boundg113) (by decide) (by decide)

def g114 : Edges 10 := [(0,1), (0,3), (0,4), (0,5), (6,0), (7,6), (8,7), (9,7)]

theorem boundg114 : Universal (edge g114) 13 :=
  combine_pieces g114 g78 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

def g112p2 : Rule (edge g112) :=
  labelled_rule g112 g68 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 13 (by exact @boundg68) (by exact @boundg114) (by decide) (by decide)

def g115 : Edges 13 := [(0,1), (0,6), (0,7), (0,8), (2,1), (2,3), (4,2), (5,2), (9,0), (10,9), (11,10), (12,10)]

def g116 : Edges 8 := [(1,0), (1,2), (3,1), (4,1)]

theorem boundg116 : Universal (edge g116) 8 :=
  LeafCertificates.relabel g116 PortBatch.g360 ([1, 0, 2, 6, 7, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg360) (by decide)

def g115p0 : Rule (edge g115) :=
  labelled_rule g115 g22 g116 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg22) (by exact @boundg116) (by decide) (by decide)

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g9 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 13 (by exact @boundg9) (by exact @boundg114) (by decide) (by decide)

def g117 : Edges 12 := [(0,1), (0,6), (0,7), (0,8), (2,1), (2,3), (4,2), (5,2), (9,0), (10,9), (11,10)]

def g117p0 : Rule (edge g117) :=
  labelled_rule g117 g13 g116 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    3 8 (by exact @boundg13) (by exact @boundg116) (by decide) (by decide)

def g118 : Edges 9 := [(0,1), (0,3), (0,4), (0,5), (6,0), (7,6), (8,7)]

def g119 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,5), (7,6)]

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g13 g76 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg13) (by exact @boundg76) (by decide) (by decide)

def g119p5 : Rule (edge g119) :=
  labelled_rule g119 g14 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg14) (by exact @boundg80) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 11 :=
  by_window ([g119p0, g119p5] : List (Rule (edge g119))).get 11 2 4 (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 11 :=
  combine_pieces g118 g119 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg119) (by exact @boundg2) (by decide) (by decide)

def g117p2 : Rule (edge g117) :=
  labelled_rule g117 g9 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 11 (by exact @boundg9) (by exact @boundg118) (by decide) (by decide)

def g120 : Edges 11 := [(0,1), (0,5), (0,6), (0,7), (2,1), (2,3), (4,2), (8,0), (9,8), (10,9)]

def g121 : Edges 7 := [(1,0), (1,2), (3,1)]

theorem boundg121 : Universal (edge g121) 7 :=
  LeafCertificates.relabel g121 PortBatch.g319 ([5, 0, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg319) (by decide)

def g120p0 : Rule (edge g120) :=
  labelled_rule g120 g13 g121 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    3 7 (by exact @boundg13) (by exact @boundg121) (by decide) (by decide)

def g120p2 : Rule (edge g120) :=
  labelled_rule g120 g2 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @boundg2) (by exact @boundg118) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 15 :=
  by_window ([g120p0, g120p2] : List (Rule (edge g120))).get 15 1 7 (by decide) (by decide)

def g117p4 : Rule (edge g117) :=
  labelled_rule g117 g3 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg3) (by exact @boundg120) (by decide) (by decide)

def g122 : Edges 10 := [(0,1), (0,6), (0,7), (0,8), (2,1), (2,3), (4,2), (5,2), (9,0)]

theorem boundg122 : Universal (edge g122) 14 :=
  LeafCertificates.relabel g122 PortBatch.g359 ([3, 2, 0, 1, 8, 9, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg359) (by decide)

def g117p10 : Rule (edge g117) :=
  labelled_rule g117 g2 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0]).get
    1 14 (by exact @boundg2) (by exact @boundg122) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 16 :=
  by_window ([g117p0, g117p2, g117p4, g117p10] : List (Rule (edge g117))).get 16 0 8 (by decide) (by decide)

def g115p11 : Rule (edge g115) :=
  labelled_rule g115 g3 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11)]).get
    0 16 (by exact @boundg3) (by exact @boundg117) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 18 :=
  by_window ([g115p0, g115p2, g115p11] : List (Rule (edge g115))).get 18 0 8 (by decide) (by decide)

def g112p4 : Rule (edge g112) :=
  labelled_rule g112 g3 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg3) (by exact @boundg115) (by decide) (by decide)

def g112p11 : Rule (edge g112) :=
  labelled_rule g112 g9 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1]).get
    2 16 (by exact @boundg9) (by exact @boundg111) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 20 :=
  by_window ([g112p0, g112p2, g112p4, g112p11] : List (Rule (edge g112))).get 20 0 9 (by decide) (by decide)

def g105p4 : Rule (edge g105) :=
  labelled_rule g105 g3 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg3) (by exact @boundg112) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 22 :=
  by_window ([g105p0, g105p12, g105p4] : List (Rule (edge g105))).get 22 0 11 (by decide) (by decide)

def g102p4 : Rule (edge g102) :=
  labelled_rule g102 g3 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg3) (by exact @boundg105) (by decide) (by decide)

theorem proofr78s0 : Universal (edge g102) 28 :=
  by_window ([g102p0, g102p4] : List (Rule (edge g102))).get 28 0 13 (by decide) (by decide)

theorem fixed78s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g65) 0 0 false) 28 :=
  SingleCatalog.placed _ g102 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr78s0) (by decide)

def cell78s0 : ShortWindow.Cell := ⟨78,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g64) 9 true (edge ForkSavingsGroup4.g65) 0
    ForkSavingsGroup4.site078Labels ForkSavingsGroup4.site078Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed78s0)⟩

def g123 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (13,14), (13,15)]

def g124 : Edges 15 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0)]

def g125 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0)]

def g125p0 : Rule (edge g125) :=
  labelled_rule g125 g2 g103 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg2) (by exact @boundg103) (by decide) (by decide)

def g126 : Edges 5 := []

theorem boundg126 : Universal (edge g126) 5 :=
  LeafCertificates.relabel g126 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g125p2 : Rule (edge g125) :=
  labelled_rule g125 g126 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @boundg126) (by exact @boundg110) (by decide) (by decide)

def g125p4 : Rule (edge g125) :=
  labelled_rule g125 g3 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg3) (by exact @boundg107) (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 18 :=
  by_window ([g125p0, g125p2, g125p4] : List (Rule (edge g125))).get 18 0 9 (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 18 :=
  combine_pieces g124 g125 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg125) (by exact @boundg9) (by decide) (by decide)

def g123p13 : Rule (edge g123) :=
  labelled_rule g123 g3 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg124) (by decide) (by decide)

def g123p0 : Rule (edge g123) :=
  labelled_rule g123 g17 g103 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg17) (by exact @boundg103) (by decide) (by decide)

theorem targetg123at28 : Universal (edge g123) 28 :=
  by_window ([g123p13, g123p0] : List (Rule (edge g123))).get 28 0 13 (by decide) (by decide)

theorem fixed78s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g65) 0 0 true) 28 :=
  SingleCatalog.placed _ g123 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg123at28) (by decide)

def cell78s1 : ShortWindow.Cell := ⟨78,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g64) 9 true (edge ForkSavingsGroup4.g65) 0
    ForkSavingsGroup4.site078Labels ForkSavingsGroup4.site078Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed78s1)⟩

def g127 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (14,13), (15,13)]

def g128 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g129 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg129 : Universal (edge g129) 13 :=
  LeafCertificates.relabel g129 PendantCases.g663 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg663) (by decide)

theorem boundg128 : Universal (edge g128) 13 :=
  combine_pieces g128 g129 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg129) (by exact @boundg68) (by decide) (by decide)

def g127p0 : Rule (edge g127) :=
  labelled_rule g127 g22 g128 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg22) (by exact @boundg128) (by decide) (by decide)

def g130 : Edges 15 := [(0,1), (0,8), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (11,0), (12,11), (13,12), (14,12)]

def g131 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg131 : Universal (edge g131) 11 :=
  LeafCertificates.relabel g131 PendantCases.g825 ([6, 0, 1, 2, 3, 4, 5, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg825) (by decide)

def g130p0 : Rule (edge g130) :=
  labelled_rule g130 g22 g131 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg22) (by exact @boundg131) (by decide) (by decide)

def g132 : Edges 12 := [(0,1), (0,8), (0,9), (0,10), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (11,0)]

def g132p0 : Rule (edge g132) :=
  labelled_rule g132 g2 g131 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg2) (by exact @boundg131) (by decide) (by decide)

def g132p2 : Rule (edge g132) :=
  labelled_rule g132 g126 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 9 (by exact @boundg126) (by exact @boundg79) (by decide) (by decide)

def g133 : Edges 11 := [(0,1), (0,7), (0,8), (0,9), (2,1), (3,2), (4,2), (5,2), (6,2), (10,0)]

theorem boundg133 : Universal (edge g133) 17 :=
  LeafCertificates.relabel g133 PendantCases.g184 ([1, 0, 6, 7, 8, 9, 10, 3, 4, 5, 2]).get false (by decide) (by decide) (by exact @PendantCases.boundg184) (by decide)

def g132p3 : Rule (edge g132) :=
  labelled_rule g132 g3 g133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg3) (by exact @boundg133) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 18 :=
  by_window ([g132p0, g132p2, g132p3] : List (Rule (edge g132))).get 18 0 9 (by decide) (by decide)

def g130p12 : Rule (edge g130) :=
  labelled_rule g130 g9 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @boundg9) (by exact @boundg132) (by decide) (by decide)

def g134 : Edges 14 := [(0,1), (0,7), (0,8), (0,9), (2,1), (3,2), (4,2), (5,2), (6,2), (10,0), (11,10), (12,11), (13,11)]

def g135 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg135 : Universal (edge g135) 9 :=
  LeafCertificates.relabel g135 PendantCases.g185 ([0, 4, 5, 6, 7, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg185) (by decide)

def g134p0 : Rule (edge g134) :=
  labelled_rule g134 g22 g135 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 9 (by exact @boundg22) (by exact @boundg135) (by decide) (by decide)

def g134p11 : Rule (edge g134) :=
  labelled_rule g134 g9 g133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1]).get
    2 17 (by exact @boundg9) (by exact @boundg133) (by decide) (by decide)

def g134p2 : Rule (edge g134) :=
  labelled_rule g134 g76 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 13 (by exact @boundg76) (by exact @boundg78) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 21 :=
  by_window ([g134p0, g134p11, g134p2] : List (Rule (edge g134))).get 21 2 9 (by decide) (by decide)

def g130p3 : Rule (edge g130) :=
  labelled_rule g130 g3 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg134) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 23 :=
  by_window ([g130p0, g130p12, g130p3] : List (Rule (edge g130))).get 23 0 11 (by decide) (by decide)

def g127p3 : Rule (edge g127) :=
  labelled_rule g127 g3 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @boundg3) (by exact @boundg130) (by decide) (by decide)

theorem proofr79s0 : Universal (edge g127) 28 :=
  by_window ([g127p0, g127p3] : List (Rule (edge g127))).get 28 0 13 (by decide) (by decide)

theorem fixed79s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g74) 0 0 false) 28 :=
  SingleCatalog.placed _ g127 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr79s0) (by decide)

def cell79s0 : ShortWindow.Cell := ⟨79,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g73) 9 true (edge ForkSavingsGroup4.g74) 0
    ForkSavingsGroup4.site079Labels ForkSavingsGroup4.site079Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed79s0)⟩

def g136 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (13,14), (13,15)]

def g136p0 : Rule (edge g136) :=
  labelled_rule g136 g17 g128 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg17) (by exact @boundg128) (by decide) (by decide)

def g137 : Edges 15 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0)]

def g138 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0)]

def g138p0 : Rule (edge g138) :=
  labelled_rule g138 g2 g128 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg2) (by exact @boundg128) (by decide) (by decide)

def g139 : Edges 6 := []

theorem boundg139 : Universal (edge g139) 6 :=
  LeafCertificates.relabel g139 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

def g138p2 : Rule (edge g138) :=
  labelled_rule g138 g139 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 9 (by exact @boundg139) (by exact @boundg79) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 19 :=
  by_window ([g138p0, g138p2] : List (Rule (edge g138))).get 19 1 9 (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 19 :=
  combine_pieces g137 g138 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg138) (by exact @boundg9) (by decide) (by decide)

def g136p13 : Rule (edge g136) :=
  labelled_rule g136 g3 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg3) (by exact @boundg137) (by decide) (by decide)

theorem targetg136at28 : Universal (edge g136) 28 :=
  by_window ([g136p0, g136p13] : List (Rule (edge g136))).get 28 0 13 (by decide) (by decide)

theorem fixed79s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g74) 0 0 true) 28 :=
  SingleCatalog.placed _ g136 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg136at28) (by decide)

def cell79s1 : ShortWindow.Cell := ⟨79,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g73) 9 true (edge ForkSavingsGroup4.g74) 0
    ForkSavingsGroup4.site079Labels ForkSavingsGroup4.site079Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed79s1)⟩

def cells : List ShortWindow.Cell := [cell68s0, cell71s0, cell72s0, cell76s0, cell77s0, cell77s1, cell78s0, cell78s1, cell79s0, cell79s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group3
