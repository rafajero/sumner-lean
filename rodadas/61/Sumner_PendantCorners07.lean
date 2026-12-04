import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners07
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9), (15,0)]

def g1 : Edges 9 := [(0,1), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,0)]

def g2 : Edges 6 := [(1,0)]

def g3 : Edges 2 := [(1,0)]

theorem boundg3 : Universal (edge g3) 2 :=
  LeafCertificates.relabel g3 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg2 : Universal (edge g2) 6 :=
  LeafCertificates.relabel g2 PortBatch.g508 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def g1p1 : Rule (edge g1) :=
  labelled_rule g1 g3 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1]).get
    2 6 (by exact @boundg3) (by exact @boundg2) (by decide) (by decide)

def g4 : Edges 0 := []

def g5 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0)]

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g6 : Edges 5 := []

theorem boundg6 : Universal (edge g6) 5 :=
  linear g6 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g5p1 : Rule (edge g5) :=
  labelled_rule g5 g3 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg3) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 1 := []

def g8 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]

theorem boundg7 : Universal (edge g7) 1 :=
  LeafCertificates.relabel g7 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g8p0 : Rule (edge g8) :=
  labelled_rule g8 g4 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg6) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 10 :=
  by_window ([g8p0] : List (Rule (edge g8))).get 10 0 5 (by decide) (by decide)

def g5p0 : Rule (edge g5) :=
  labelled_rule g5 g7 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 10 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 12 :=
  by_window ([g5p1, g5p0] : List (Rule (edge g5))).get 12 1 5 (by decide) (by decide)

def g1p3 : Rule (edge g1) :=
  labelled_rule g1 g4 g5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 14 :=
  by_window ([g1p1, g1p3] : List (Rule (edge g1))).get 14 0 6 (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g9 : Edges 15 := [(0,1), (0,7), (1,3), (1,4), (1,5), (1,6), (7,8), (7,10), (7,11), (7,12), (7,13), (9,8), (14,0)]

def g10 : Edges 14 := [(0,1), (0,6), (1,2), (1,3), (1,4), (1,5), (6,7), (6,9), (6,10), (6,11), (6,12), (8,7), (13,0)]

def g11 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0)]

theorem boundg11 : Universal (edge g11) 10 :=
  LeafCertificates.relabel g11 PortBatch.g298 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

def g10p6 : Rule (edge g10) :=
  labelled_rule g10 g11 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 6]).get
    10 6 (by exact @boundg11) (by exact @boundg2) (by decide) (by decide)

def g12 : Edges 13 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (5,8), (5,9), (5,10), (5,11), (7,6), (12,0)]

def g13 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg13 : Universal (edge g13) 8 :=
  LeafCertificates.relabel g13 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g13 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 5]).get
    8 6 (by exact @boundg13) (by exact @boundg2) (by decide) (by decide)

def g14 : Edges 3 := []

theorem boundg14 : Universal (edge g14) 3 :=
  LeafCertificates.relabel g14 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g1 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 3 (by exact @boundg1) (by exact @boundg14) (by decide) (by decide)

def g15 : Edges 12 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,7), (5,8), (5,9), (5,10), (11,0)]

def g16 : Edges 11 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (5,9), (10,0)]

def g17 : Edges 4 := []

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g16p5 : Rule (edge g16) :=
  labelled_rule g16 g13 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5]).get
    8 4 (by exact @boundg13) (by exact @boundg17) (by decide) (by decide)

def g18 : Edges 10 := [(0,1), (0,4), (1,2), (1,3), (4,5), (4,6), (4,7), (4,8), (9,0)]

theorem boundg18 : Universal (edge g18) 14 :=
  LeafCertificates.relabel g18 PortBatch.g381 ([1, 0, 8, 9, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg381) (by decide)

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g18 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg18) (by exact @boundg4) (by decide) (by decide)

def g16p1 : Rule (edge g16) :=
  labelled_rule g16 g11 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg11) (by exact @boundg14) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 17 :=
  by_window ([g16p5, g16p2, g16p1] : List (Rule (edge g16))).get 17 8 0 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 17 :=
  combine_pieces g15 g16 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @boundg16) (by exact @boundg7) (by decide) (by decide)

def g12p6 : Rule (edge g12) :=
  labelled_rule g12 g15 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg15) (by exact @boundg4) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 20 :=
  by_window ([g12p5, g12p1, g12p6] : List (Rule (edge g12))).get 20 8 0 (by decide) (by decide)

def g10p2 : Rule (edge g10) :=
  labelled_rule g10 g12 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg12) (by exact @boundg4) (by decide) (by decide)

def g10p1 : Rule (edge g10) :=
  labelled_rule g10 g1 g17 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg1) (by exact @boundg17) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 24 :=
  by_window ([g10p6, g10p2, g10p1] : List (Rule (edge g10))).get 24 10 0 (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 24 :=
  combine_pieces g9 g10 g7 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 1 (by exact @boundg10) (by exact @boundg7) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g9 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg9) (by exact @boundg4) (by decide) (by decide)

theorem fixed7r0t0e1 : Universal (edge g0) 30 :=
  by_window ([g0p1, g0p2] : List (Rule (edge g0))).get 30 14 0 (by decide) (by decide)

theorem corner7r0t0e1 : Universal (PendantPivot.Growth (edge g0) 0 true 0 0) 30 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed7r0t0e1)

def g19 : Edges 17 := [(0,1), (0,8), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9), (15,0), (16,0)]

def g20 : Edges 10 := [(0,1), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,0), (9,0)]

def g21 : Edges 3 := [(1,0), (2,0)]

theorem boundg21 : Universal (edge g21) 4 :=
  LeafCertificates.relabel g21 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g20p1 : Rule (edge g20) :=
  labelled_rule g20 g21 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2]).get
    4 6 (by exact @boundg21) (by exact @boundg2) (by decide) (by decide)

def g22 : Edges 2 := []

def g23 : Edges 7 := [(0,1), (0,3), (0,4), (0,5), (0,6), (2,1)]

theorem boundg22 : Universal (edge g22) 2 :=
  LeafCertificates.relabel g22 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g23p0 : Rule (edge g23) :=
  labelled_rule g23 g4 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 12 :=
  by_window ([g23p0] : List (Rule (edge g23))).get 12 0 6 (by decide) (by decide)

def g20p0 : Rule (edge g20) :=
  labelled_rule g20 g22 g23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 12 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 16 :=
  by_window ([g20p1, g20p0] : List (Rule (edge g20))).get 16 2 6 (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g20 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg20) (by exact @boundg2) (by decide) (by decide)

def g24 : Edges 16 := [(0,1), (0,7), (1,3), (1,4), (1,5), (1,6), (7,8), (7,10), (7,11), (7,12), (7,13), (9,8), (14,0), (15,0)]

def g25 : Edges 15 := [(0,1), (0,6), (1,2), (1,3), (1,4), (1,5), (6,7), (6,9), (6,10), (6,11), (6,12), (8,7), (13,0), (14,0)]

def g26 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0), (7,0)]

theorem boundg26 : Universal (edge g26) 12 :=
  LeafCertificates.relabel g26 PortBatch.g837 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

def g25p6 : Rule (edge g25) :=
  labelled_rule g25 g26 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 6, .inl 7]).get
    12 6 (by exact @boundg26) (by exact @boundg2) (by decide) (by decide)

def g27 : Edges 14 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (5,8), (5,9), (5,10), (5,11), (7,6), (12,0), (13,0)]

def g28 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,0)]

theorem boundg28 : Universal (edge g28) 10 :=
  LeafCertificates.relabel g28 PortBatch.g843 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

def g27p5 : Rule (edge g27) :=
  labelled_rule g27 g28 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 5, .inl 6]).get
    10 6 (by exact @boundg28) (by exact @boundg2) (by decide) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g20 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 3 (by exact @boundg20) (by exact @boundg14) (by decide) (by decide)

def g29 : Edges 13 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,7), (5,8), (5,9), (5,10), (11,0), (12,0)]

def g30 : Edges 12 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (5,9), (10,0), (11,0)]

def g31 : Edges 12 := [(0,10), (0,11), (1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

noncomputable def middle0grade : Fin 12 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g31) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) middle0grade 19 8 9 {0}
    [(10,0,true,0), (1,0,false,0), (5,0,false,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g7) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g32 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (4,8)]

def g33 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g34 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg34 : Universal (edge g34) 6 :=
  LeafCertificates.relabel g34 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg32 : Universal (edge g32) 11 :=
  combine_pieces g32 g33 g34 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg33) (by exact @boundg34) (by decide) (by decide)

def g30p0 : Rule (edge g30) :=
  labelled_rule g30 g22 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 11 (by exact @boundg22) (by exact @boundg32) (by decide) (by decide)

def g30p5 : Rule (edge g30) :=
  labelled_rule g30 g28 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6]).get
    10 4 (by exact @boundg28) (by exact @boundg17) (by decide) (by decide)

def g35 : Edges 11 := [(0,1), (0,4), (1,2), (1,3), (4,5), (4,6), (4,7), (4,8), (9,0), (10,0)]

def g36 : Edges 6 := [(0,1), (1,2), (1,3), (4,0), (5,0)]

theorem boundg36 : Universal (edge g36) 8 :=
  LeafCertificates.relabel g36 PortBatch.g847 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

def g35p4 : Rule (edge g35) :=
  labelled_rule g35 g36 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5]).get
    8 4 (by exact @boundg36) (by exact @boundg17) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g26 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg26) (by exact @boundg22) (by decide) (by decide)

def g37 : Edges 10 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (3,7), (8,0), (9,0)]

theorem boundg37 : Universal (edge g37) 14 :=
  LeafCertificates.relabel g37 PortBatch.g886 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg886) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g37 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg37) (by exact @boundg4) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 16 :=
  by_window ([g35p4, g35p1, g35p2] : List (Rule (edge g35))).get 16 8 0 (by decide) (by decide)

def g30p2 : Rule (edge g30) :=
  labelled_rule g30 g35 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg35) (by exact @boundg4) (by decide) (by decide)

def g30p10 : Rule (edge g30) :=
  labelled_rule g30 g4 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 17 (by exact @boundg4) (by exact @boundg16) (by decide) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g26 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg26) (by exact @boundg14) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 19 :=
  ScoreSeed.by_scores ([g30p0, g30p5, g30p2, g30p10, g30p1] : List (Rule (edge g30))).get 19 9 10 (by decide) (PortOrder.turn_middle (D:=edge g30) (E:=edge g31) (by decide) middle0 (by decide))

theorem boundg29 : Universal (edge g29) 19 :=
  combine_pieces g29 g30 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 1 (by exact @boundg30) (by exact @boundg7) (by decide) (by decide)

def g27p6 : Rule (edge g27) :=
  labelled_rule g27 g29 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg29) (by exact @boundg4) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 22 :=
  by_window ([g27p5, g27p1, g27p6] : List (Rule (edge g27))).get 22 10 0 (by decide) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g27 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg27) (by exact @boundg4) (by decide) (by decide)

def g25p1 : Rule (edge g25) :=
  labelled_rule g25 g20 g17 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg20) (by exact @boundg17) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 26 :=
  by_window ([g25p6, g25p2, g25p1] : List (Rule (edge g25))).get 26 12 0 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 26 :=
  combine_pieces g24 g25 g7 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 1 (by exact @boundg25) (by exact @boundg7) (by decide) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g24 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg24) (by exact @boundg4) (by decide) (by decide)

theorem fixed7r1t0e1 : Universal (edge g19) 32 :=
  by_window ([g19p1, g19p2] : List (Rule (edge g19))).get 32 16 0 (by decide) (by decide)

theorem corner7r1t0e1 : Universal (PendantPivot.Growth (edge g0) 0 true 1 0) 32 :=
  ForestBudget.transport (E:=edge g19) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed7r1t0e1)

def g38 : Edges 18 := [(0,1), (0,8), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9), (15,0), (16,0), (17,0)]

def g39 : Edges 17 := [(0,1), (0,8), (0,16), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9), (15,0)]

def g40 : Edges 10 := [(0,1), (0,9), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,0)]

def g41 : Edges 3 := [(0,2), (1,0)]

theorem boundg41 : Universal (edge g41) 3 :=
  LeafCertificates.relabel g41 PortPilot.g22 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g41 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2]).get
    3 6 (by exact @boundg41) (by exact @boundg2) (by decide) (by decide)

def g42 : Edges 8 := [(0,1), (0,3), (0,4), (0,5), (0,6), (2,1)]

theorem boundg42 : Universal (edge g42) 12 :=
  combine_pieces g42 g23 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    12 1 (by exact @boundg23) (by exact @boundg7) (by decide) (by decide)

def g40p0 : Rule (edge g40) :=
  labelled_rule g40 g7 g42 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 12 (by exact @boundg7) (by exact @boundg42) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 15 :=
  by_window ([g40p1, g40p0] : List (Rule (edge g40))).get 15 1 6 (by decide) (by decide)

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g40 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @boundg40) (by exact @boundg2) (by decide) (by decide)

def g43 : Edges 16 := [(0,1), (0,7), (0,15), (1,3), (1,4), (1,5), (1,6), (7,8), (7,10), (7,11), (7,12), (7,13), (9,8), (14,0)]

def g44 : Edges 15 := [(0,1), (0,6), (0,14), (1,2), (1,3), (1,4), (1,5), (6,7), (6,9), (6,10), (6,11), (6,12), (8,7), (13,0)]

def g45 : Edges 8 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,0)]

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g41 g17 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 4 (by exact @boundg41) (by exact @boundg17) (by decide) (by decide)

def g46 : Edges 6 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg46 : Universal (edge g46) 8 :=
  LeafCertificates.relabel g46 PortBatch.g618 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g7 g46 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 8 (by exact @boundg7) (by exact @boundg46) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 11 :=
  by_window ([g45p1, g45p0] : List (Rule (edge g45))).get 11 1 4 (by decide) (by decide)

def g44p6 : Rule (edge g44) :=
  labelled_rule g44 g45 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 6, .inl 7]).get
    11 6 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g47 : Edges 14 := [(0,1), (0,5), (0,13), (1,2), (1,3), (1,4), (5,6), (5,8), (5,9), (5,10), (5,11), (7,6), (12,0)]

def g48 : Edges 7 := [(0,1), (0,6), (1,2), (1,3), (1,4), (5,0)]

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g41 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    3 3 (by exact @boundg41) (by exact @boundg14) (by decide) (by decide)

def g49 : Edges 5 := [(0,1), (0,2), (0,3)]

theorem boundg49 : Universal (edge g49) 6 :=
  LeafCertificates.relabel g49 PortBatch.g446 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g7 g49 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 6 (by exact @boundg7) (by exact @boundg49) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 9 :=
  by_window ([g48p1, g48p0] : List (Rule (edge g48))).get 9 1 3 (by decide) (by decide)

def g47p5 : Rule (edge g47) :=
  labelled_rule g47 g48 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 5, .inl 6]).get
    9 6 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g40 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 3 (by exact @boundg40) (by exact @boundg14) (by decide) (by decide)

def g50 : Edges 13 := [(0,1), (0,5), (0,12), (1,2), (1,3), (1,4), (5,7), (5,8), (5,9), (5,10), (11,0)]

def g51 : Edges 12 := [(0,1), (0,5), (0,11), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (5,9), (10,0)]

def g51p5 : Rule (edge g51) :=
  labelled_rule g51 g48 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6]).get
    9 4 (by exact @boundg48) (by exact @boundg17) (by decide) (by decide)

def g52 : Edges 11 := [(0,1), (0,4), (0,10), (1,2), (1,3), (4,5), (4,6), (4,7), (4,8), (9,0)]

def g53 : Edges 6 := [(0,1), (0,5), (1,2), (1,3), (4,0)]

theorem boundg53 : Universal (edge g53) 7 :=
  LeafCertificates.relabel g53 PortBatch.g333 ([1, 0, 4, 5, 3, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg333) (by decide)

def g52p4 : Rule (edge g52) :=
  labelled_rule g52 g53 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5]).get
    7 4 (by exact @boundg53) (by exact @boundg17) (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g45 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg45) (by exact @boundg22) (by decide) (by decide)

def g54 : Edges 10 := [(0,1), (0,3), (0,9), (1,2), (3,4), (3,5), (3,6), (3,7), (8,0)]

def g55 : Edges 8 := [(0,1), (2,3), (2,4), (2,5), (2,6)]

theorem boundg55 : Universal (edge g55) 8 :=
  LeafCertificates.relabel g55 PortBatch.g528 ([0, 1, 3, 2, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg528) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g7 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg7) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 5 := [(0,1), (0,4), (1,2), (3,0)]

theorem boundg56 : Universal (edge g56) 5 :=
  LeafCertificates.relabel g56 PortPilot.g20 ([1, 0, 4, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g56 g17 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4]).get
    5 4 (by exact @boundg56) (by exact @boundg17) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 13 :=
  by_window ([g54p0, g54p3] : List (Rule (edge g54))).get 13 1 4 (by decide) (by decide)

def g52p2 : Rule (edge g52) :=
  labelled_rule g52 g54 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg54) (by exact @boundg4) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 15 :=
  by_window ([g52p4, g52p1, g52p2] : List (Rule (edge g52))).get 15 7 0 (by decide) (by decide)

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g52 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg52) (by exact @boundg4) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g45 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg45) (by exact @boundg14) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 18 :=
  by_window ([g51p5, g51p2, g51p1] : List (Rule (edge g51))).get 18 9 0 (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 18 :=
  combine_pieces g50 g51 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @boundg51) (by exact @boundg7) (by decide) (by decide)

def g47p6 : Rule (edge g47) :=
  labelled_rule g47 g50 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg50) (by exact @boundg4) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 21 :=
  by_window ([g47p5, g47p1, g47p6] : List (Rule (edge g47))).get 21 9 0 (by decide) (by decide)

def g44p2 : Rule (edge g44) :=
  labelled_rule g44 g47 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg47) (by exact @boundg4) (by decide) (by decide)

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g40 g17 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg40) (by exact @boundg17) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 25 :=
  by_window ([g44p6, g44p2, g44p1] : List (Rule (edge g44))).get 25 11 0 (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 25 :=
  combine_pieces g43 g44 g7 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    25 1 (by exact @boundg44) (by exact @boundg7) (by decide) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g43 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg43) (by exact @boundg4) (by decide) (by decide)

theorem fixed7r0t1e0 : Universal (edge g39) 31 :=
  by_window ([g39p1, g39p2] : List (Rule (edge g39))).get 31 15 0 (by decide) (by decide)

theorem corner7r0t1e0 : Universal (PendantPivot.Growth (edge g0) 0 true 0 1) 31 :=
  ForestBudget.transport (E:=edge g39) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed7r0t1e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners07
