import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners08
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g1 : Edges 15 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (9,5), (11,10), (12,10), (13,10), (14,10)]

def g2 : Edges 0 := []

def g3 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g4 : Edges 10 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (9,5)]

theorem boundg3 : Universal (edge g3) 8 :=
  LeafCertificates.relabel g3 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g5 : Edges 5 := [(0,3), (0,4), (1,0), (2,0)]

theorem boundg5 : Universal (edge g5) 7 :=
  LeafCertificates.relabel g5 PortBatch.g90 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  combine_pieces g4 g3 g5 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg3) (by exact @boundg5) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 17 :=
  combine_pieces g1 g3 g4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g6 : Edges 4 := []

def g7 : Edges 11 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g8 : Edges 1 := []

theorem boundg8 : Universal (edge g8) 1 :=
  LeafCertificates.relabel g8 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g7) 16 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g7) middle0grade 16 4 8 {1}
    [(0,1,true,0), (4,1,true,0), (5,1,true,0), (6,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (2,1,false,0), (3,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g7) (edge g8) middle0grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g9 : Edges 2 := []

def g10 : Edges 8 := [(3,0), (4,3), (5,3), (6,3), (7,3)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g11 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg11 : Universal (edge g11) 9 :=
  LeafCertificates.relabel g11 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg10 : Universal (edge g10) 9 :=
  combine_pieces g10 g11 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg11) (by exact @boundg9) (by decide) (by decide)

def g7p1 : Rule (edge g7) :=
  labelled_rule g7 g9 g10 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g7p0 : Rule (edge g7) :=
  labelled_rule g7 g4 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

def g12 : Edges 10 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g8 g10 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @boundg8) (by exact @boundg10) (by decide) (by decide)

def g13 : Edges 5 := [(1,0), (1,3), (1,4), (2,1)]

theorem boundg13 : Universal (edge g13) 7 :=
  LeafCertificates.relabel g13 PortPilot.g3 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g6 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg6) (by exact @boundg13) (by decide) (by decide)

def g14 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g2 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg2) (by exact @boundg10) (by decide) (by decide)

def g15 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg15 : Universal (edge g15) 6 :=
  LeafCertificates.relabel g15 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g14p4 : Rule (edge g14) :=
  labelled_rule g14 g6 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg6) (by exact @boundg15) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 13 :=
  by_window ([g14p1, g14p4] : List (Rule (edge g14))).get 13 0 6 (by decide) (by decide)

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g2 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg2) (by exact @boundg14) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 14 :=
  by_window ([g12p1, g12p5, g12p2] : List (Rule (edge g12))).get 14 0 7 (by decide) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g2 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg2) (by exact @boundg12) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 16 :=
  ScoreSeed.by_scores ([g7p1, g7p0, g7p2] : List (Rule (edge g7))).get 16 4 8 (by decide) middle0

def g0p6 : Rule (edge g0) :=
  labelled_rule g0 g6 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g16 : Edges 15 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,5), (9,5), (10,0), (11,10), (12,10), (13,10), (14,10)]

def g17 : Edges 15 := [(0,1), (0,5), (0,10), (1,2), (3,1), (4,1), (5,6), (5,7), (5,8), (5,9), (10,11), (10,12), (10,13), (10,14)]

noncomputable def middle1grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g17) 25 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g17) middle1grade 25 11 14 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (1,0,true,0), (10,0,true,0), (3,1,false,0), (4,1,false,0), (11,10,true,0), (12,10,true,0), (13,10,true,0), (14,10,true,0), (9,5,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g17) (edge g8) middle1grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g18 : Edges 14 := [(0,2), (0,3), (1,0), (5,4), (6,4), (7,4), (8,4), (10,9), (11,9), (12,9), (13,9)]

def g19 : Edges 9 := [(0,2), (0,3), (1,0), (5,4), (6,4), (7,4), (8,4)]

theorem boundg19 : Universal (edge g19) 10 :=
  LeafCertificates.relabel g19 PortBatch.g865 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg865) (by decide)

theorem boundg18 : Universal (edge g18) 15 :=
  combine_pieces g18 g3 g19 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 10 (by exact @boundg3) (by exact @boundg19) (by decide) (by decide)

def g16p0 : Rule (edge g16) :=
  labelled_rule g16 g18 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

def g16p5 : Rule (edge g16) :=
  labelled_rule g16 g6 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @boundg6) (by exact @boundg12) (by decide) (by decide)

def g20 : Edges 13 := [(3,0), (4,3), (5,3), (6,3), (7,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g21 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g6 g11 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 9 (by exact @boundg6) (by exact @boundg11) (by decide) (by decide)

def g22 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g23 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg23 : Universal (edge g23) 7 :=
  LeafCertificates.relabel g23 g13 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @boundg13) (by decide)

def g22p5 : Rule (edge g22) :=
  labelled_rule g22 g6 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg6) (by exact @boundg23) (by decide) (by decide)

def g24 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4)]

theorem boundg24 : Universal (edge g24) 13 :=
  LeafCertificates.relabel g24 PortBatch.g890 ([1, 0, 7, 8, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg890) (by decide)

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g2 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg2) (by exact @boundg24) (by decide) (by decide)

def g25 : Edges 3 := []

theorem boundg25 : Universal (edge g25) 3 :=
  LeafCertificates.relabel g25 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g25 g11 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 9 (by exact @boundg25) (by exact @boundg11) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 16 :=
  by_window ([g22p5, g22p2, g22p1] : List (Rule (edge g22))).get 16 0 7 (by decide) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g2 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg2) (by exact @boundg22) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 20 :=
  by_window ([g21p1, g21p2] : List (Rule (edge g21))).get 20 0 9 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 20 :=
  combine_pieces g20 g21 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 2 (by exact @boundg21) (by exact @boundg9) (by decide) (by decide)

def g16p1 : Rule (edge g16) :=
  labelled_rule g16 g8 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 20 (by exact @boundg8) (by exact @boundg20) (by decide) (by decide)

def g26 : Edges 14 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,4), (7,4), (8,4), (9,0), (10,9), (11,9), (12,9), (13,9)]

def g27 : Edges 14 := [(0,1), (0,4), (0,9), (2,1), (3,1), (4,5), (4,6), (4,7), (4,8), (9,10), (9,11), (9,12), (9,13)]

noncomputable def middle2grade : Fin 14 → ℕ := ([0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g27) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g27) middle2grade 24 11 13 {4}
    [(0,4,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (8,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g27) (edge g8) middle2grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g28 : Edges 13 := [(0,1), (0,2), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,8), (12,8)]

def g29 : Edges 8 := [(0,1), (0,2), (4,3), (5,3), (6,3), (7,3)]

theorem boundg29 : Universal (edge g29) 9 :=
  LeafCertificates.relabel g29 PortBatch.g614 ([6, 5, 7, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg614) (by decide)

theorem boundg28 : Universal (edge g28) 14 :=
  combine_pieces g28 g3 g29 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg3) (by exact @boundg29) (by decide) (by decide)

def g26p0 : Rule (edge g26) :=
  labelled_rule g26 g28 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg28) (by exact @boundg2) (by decide) (by decide)

def g26p4 : Rule (edge g26) :=
  labelled_rule g26 g6 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 13 (by exact @boundg6) (by exact @boundg14) (by decide) (by decide)

def g26p1 : Rule (edge g26) :=
  labelled_rule g26 g2 g20 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg2) (by exact @boundg20) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 24 :=
  ScoreSeed.by_scores ([g26p0, g26p4, g26p1] : List (Rule (edge g26))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge g26) (E:=edge g27) (by decide) middle2 (by decide))

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g2 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 24 (by exact @boundg2) (by exact @boundg26) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 25 :=
  ScoreSeed.by_scores ([g16p0, g16p5, g16p1, g16p2] : List (Rule (edge g16))).get 25 10 13 (by decide) (PortOrder.turn_middle (D:=edge g16) (E:=edge g17) (by decide) middle1 (by decide))

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g2 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg2) (by exact @boundg16) (by decide) (by decide)

def g30 : Edges 10 := [(1,0), (2,0), (3,0), (4,0), (6,5), (7,5), (8,5), (9,5)]

theorem boundg30 : Universal (edge g30) 13 :=
  combine_pieces g30 g3 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg3) (by exact @boundg3) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 2 10 0) (PortOrder.four 2 2 13 0) (PortOrder.four 12 14 13 0)
    (PortOrder.forests g9 g9 g30 g2) (PortOrder.four_bounds g9 g9 g30 g2 (by exact @boundg9) (by exact @boundg9) (by exact @boundg30) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g9 g30 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 2 10 0) (PortOrder.four 2 2 13 0) (PortOrder.four 14 12 13 0)
    (PortOrder.forests g9 g9 g30 g2) (PortOrder.four_bounds g9 g9 g30 g2 (by exact @boundg9) (by exact @boundg9) (by exact @boundg30) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g9 g30 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed8r0t0e0 : Universal (edge g0) 29 :=
  PortOrder.by_crossing ([g0p0, g0p6, g0p2] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 29 14 (by decide) (by decide) (by decide)

theorem corner8r0t0e0 : Universal (PendantPivot.Growth (edge g0) 1 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed8r0t0e0)

def g31 : Edges 17 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,0), (12,11), (13,11), (14,11), (15,11), (16,1)]

def g32 : Edges 17 := [(0,1), (0,6), (0,11), (1,2), (1,3), (1,16), (4,1), (5,1), (6,7), (6,8), (6,9), (6,10), (11,12), (11,13), (11,14), (11,15)]

noncomputable def middle3grade : Fin 17 → ℕ := ([0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g32) 31 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g32) middle3grade 31 12 18 {1}
    [(0,1,false,0), (4,1,false,0), (5,1,false,0), (6,0,true,0), (11,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,11,true,0), (2,1,true,0), (3,1,true,0), (16,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g32) (edge g8) middle3grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g33 : Edges 16 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (9,5), (11,10), (12,10), (13,10), (14,10), (15,0)]

def g34 : Edges 6 := [(0,3), (0,4), (1,0), (2,0), (5,0)]

theorem boundg34 : Universal (edge g34) 9 :=
  LeafCertificates.relabel g34 PortBatch.g379 ([1, 0, 2, 4, 5, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg33 : Universal (edge g33) 19 :=
  combine_pieces g33 g34 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5]).get
    9 13 (by exact @boundg34) (by exact @boundg30) (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g33 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg33) (by exact @boundg2) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g25 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 2]).get
    3 20 (by exact @boundg25) (by exact @boundg20) (by decide) (by decide)

def g35 : Edges 16 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,5), (9,5), (10,0), (11,10), (12,10), (13,10), (14,10), (15,1)]

noncomputable def middle4grade : Fin 16 → ℕ := ([0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g35) 28 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g35) middle4grade 28 11 15 {1}
    [(0,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (10,0,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,10,false,0), (2,1,false,0), (15,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g35) (edge g8) middle4grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g36 : Edges 15 := [(0,2), (0,3), (1,0), (5,4), (6,4), (7,4), (8,4), (10,9), (11,9), (12,9), (13,9), (14,0)]

theorem boundg36 : Universal (edge g36) 17 :=
  LeafCertificates.relabel g36 g1 ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2]).get false (by decide) (by decide) (by exact @boundg1) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g36 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg36) (by exact @boundg2) (by decide) (by decide)

def g37 : Edges 11 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,5), (9,5), (10,1)]

theorem boundg37 : Universal (edge g37) 16 :=
  LeafCertificates.relabel g37 g7 ([0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 3]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

def g35p5 : Rule (edge g35) :=
  labelled_rule g35 g6 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @boundg6) (by exact @boundg37) (by decide) (by decide)

def g38 : Edges 15 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,4), (7,4), (8,4), (9,0), (10,9), (11,9), (12,9), (13,9), (14,1)]

theorem boundg38 : Universal (edge g38) 25 :=
  LeafCertificates.relabel g38 g16 ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2]).get false (by decide) (by decide) (by exact @boundg16) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g2 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg2) (by exact @boundg38) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g9 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 1]).get
    2 20 (by exact @boundg9) (by exact @boundg20) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 28 :=
  ScoreSeed.by_scores ([g35p0, g35p5, g35p2, g35p1] : List (Rule (edge g35))).get 28 11 15 (by decide) middle4

def g31p2 : Rule (edge g31) :=
  labelled_rule g31 g2 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @boundg2) (by exact @boundg35) (by decide) (by decide)

def g39 : Edges 12 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1)]

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g25 g10 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 2]).get
    3 9 (by exact @boundg25) (by exact @boundg10) (by decide) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g2 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg2) (by exact @boundg37) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 19 :=
  by_window ([g39p1, g39p2] : List (Rule (edge g39))).get 19 0 9 (by decide) (by decide)

def g31p6 : Rule (edge g31) :=
  labelled_rule g31 g6 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 19 (by exact @boundg6) (by exact @boundg39) (by decide) (by decide)

theorem fixed8r1t0e0 : Universal (edge g31) 31 :=
  ScoreSeed.by_scores ([g31p0, g31p1, g31p2, g31p6] : List (Rule (edge g31))).get 31 12 18 (by decide) (PortOrder.turn_middle (D:=edge g31) (E:=edge g32) (by decide) middle3 (by decide))

theorem corner8r1t0e0 : Universal (PendantPivot.Growth (edge g0) 1 true 1 0) 31 :=
  ForestBudget.transport (E:=edge g31) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed8r1t0e0)

def g40 : Edges 18 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,0), (12,11), (13,11), (14,11), (15,11), (16,1), (17,1)]

def g41 : Edges 18 := [(0,1), (0,6), (0,11), (1,2), (1,3), (1,16), (1,17), (4,1), (5,1), (6,7), (6,8), (6,9), (6,10), (11,12), (11,13), (11,14), (11,15)]

noncomputable def middle5grade : Fin 18 → ℕ := ([0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g41) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g41) middle5grade 33 13 19 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (16,1,true,0), (6,0,true,0), (11,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,11,true,0), (17,1,true,0), (4,1,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g41) (edge g8) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g42 : Edges 17 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (9,5), (11,10), (12,10), (13,10), (14,10), (15,0), (16,0)]

def g43 : Edges 7 := [(0,3), (0,4), (1,0), (2,0), (5,0), (6,0)]

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g6 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3]).get
    4 2 (by exact @boundg6) (by exact @boundg9) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 11 :=
  by_window ([g43p0] : List (Rule (edge g43))).get 11 4 2 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 20 :=
  combine_pieces g42 g43 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 13 (by exact @boundg43) (by exact @boundg30) (by decide) (by decide)

def g40p0 : Rule (edge g40) :=
  labelled_rule g40 g42 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g6 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 2, .inl 3]).get
    4 20 (by exact @boundg6) (by exact @boundg20) (by decide) (by decide)

def g44 : Edges 17 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,0), (11,10), (12,10), (13,10), (14,10), (15,1), (16,1)]

noncomputable def middle6grade : Fin 17 → ℕ := ([0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g44) 29 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g44) middle6grade 29 11 15 {1}
    [(0,1,true,0), (4,1,true,0), (5,1,true,0), (2,1,false,0), (3,1,false,0), (6,0,false,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,10,false,0), (15,1,false,0), (16,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g44) (edge g8) middle6grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g45 : Edges 16 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (10,9), (11,9), (12,9), (13,9), (14,0), (15,0)]

def g46 : Edges 9 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,4)]

def g47 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg47 : Universal (edge g47) 6 :=
  LeafCertificates.relabel g47 g15 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg15) (by decide)

theorem boundg46 : Universal (edge g46) 11 :=
  combine_pieces g46 g3 g47 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg3) (by exact @boundg47) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 18 :=
  combine_pieces g45 g43 g46 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 5, .inl 6]).get
    11 11 (by exact @boundg43) (by exact @boundg46) (by decide) (by decide)

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g45 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g48 : Edges 12 := [(3,0), (4,3), (5,3), (6,3), (7,0), (8,7), (9,7), (10,7), (11,7)]

theorem boundg48 : Universal (edge g48) 16 :=
  combine_pieces g48 g22 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @boundg22) (by exact @boundg9) (by decide) (by decide)

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g6 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 2, .inl 3]).get
    4 16 (by exact @boundg6) (by exact @boundg48) (by decide) (by decide)

def g49 : Edges 16 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,0), (11,10), (12,10), (13,10), (14,1), (15,1)]

noncomputable def middle7grade : Fin 16 → ℕ := ([0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g49) 26 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) middle7grade 26 9 13 {1}
    [(0,1,true,0), (4,1,true,0), (5,1,true,0), (2,1,false,0), (3,1,false,0), (6,0,false,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,1,false,0), (15,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g8) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 15 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (10,9), (11,9), (12,9), (13,0), (14,0)]

def g51 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4)]

theorem boundg51 : Universal (edge g51) 10 :=
  LeafCertificates.relabel g51 PortBatch.g541 ([1, 0, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

theorem boundg50 : Universal (edge g50) 17 :=
  combine_pieces g50 g43 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 5, .inl 6]).get
    11 10 (by exact @boundg43) (by exact @boundg51) (by decide) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g50 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg50) (by exact @boundg2) (by decide) (by decide)

def g52 : Edges 11 := [(3,0), (4,3), (5,3), (6,3), (7,0), (8,7), (9,7), (10,7)]

def g53 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

def g53p1 : Rule (edge g53) :=
  labelled_rule g53 g25 g23 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg25) (by exact @boundg23) (by decide) (by decide)

def g54 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4)]

theorem boundg54 : Universal (edge g54) 11 :=
  LeafCertificates.relabel g54 PortBatch.g775 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

def g53p2 : Rule (edge g53) :=
  labelled_rule g53 g2 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg2) (by exact @boundg54) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 14 :=
  by_window ([g53p1, g53p2] : List (Rule (edge g53))).get 14 0 7 (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 14 :=
  combine_pieces g52 g53 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg53) (by exact @boundg9) (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g6 g52 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 2, .inl 3]).get
    4 14 (by exact @boundg6) (by exact @boundg52) (by decide) (by decide)

def g55 : Edges 15 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,0), (10,9), (11,9), (12,9), (13,1), (14,1)]

def g56 : Edges 10 := [(3,0), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6)]

theorem boundg56 : Universal (edge g56) 11 :=
  combine_pieces g56 g54 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg54) (by exact @boundg9) (by decide) (by decide)

def g55p1 : Rule (edge g55) :=
  labelled_rule g55 g6 g56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 2, .inl 3]).get
    4 11 (by exact @boundg6) (by exact @boundg56) (by decide) (by decide)

def g57 : Edges 14 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,0), (9,8), (10,8), (11,8), (12,1), (13,1)]

noncomputable def middle8grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g57) 21 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g57) middle8grade 21 7 10 {1}
    [(0,1,true,0), (3,1,true,0), (4,1,true,0), (2,1,false,0), (5,0,false,0), (8,0,false,0), (6,5,false,0), (7,5,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,1,false,0), (13,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g57) (edge g8) middle8grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g58 : Edges 13 := [(0,2), (0,3), (1,0), (5,4), (6,4), (8,7), (9,7), (10,7), (11,0), (12,0)]

def g59 : Edges 6 := [(0,2), (0,3), (1,0), (4,0), (5,0)]

def g60 : Edges 7 := [(1,0), (2,0), (4,3), (5,3), (6,3)]

theorem boundg59 : Universal (edge g59) 9 :=
  LeafCertificates.relabel g59 g34 ([0, 1, 3, 4, 2, 5]).get false (by decide) (by decide) (by exact @boundg34) (by decide)

theorem boundg60 : Universal (edge g60) 8 :=
  LeafCertificates.relabel g60 PortBatch.g655 ([4, 5, 6, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg58 : Universal (edge g58) 14 :=
  combine_pieces g58 g59 g60 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5]).get
    9 8 (by exact @boundg59) (by exact @boundg60) (by decide) (by decide)

def g57p0 : Rule (edge g57) :=
  labelled_rule g57 g58 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg58) (by exact @boundg2) (by decide) (by decide)

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g25 g56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 1, .inl 2]).get
    3 11 (by exact @boundg25) (by exact @boundg56) (by decide) (by decide)

def g61 : Edges 13 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,0), (9,8), (10,8), (11,1), (12,1)]

noncomputable def middle9grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g61) 19 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g61) middle9grade 19 6 9 {1}
    [(0,1,true,0), (3,1,true,0), (4,1,true,0), (2,1,false,0), (5,0,false,0), (8,0,false,0), (6,5,false,0), (7,5,false,0), (9,8,false,0), (10,8,false,0), (11,1,false,0), (12,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g61) (edge g8) middle9grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g62 : Edges 12 := [(0,2), (0,3), (1,0), (5,4), (6,4), (8,7), (9,7), (10,0), (11,0)]

def g63 : Edges 6 := [(1,0), (2,0), (4,3), (5,3)]

theorem boundg63 : Universal (edge g63) 7 :=
  LeafCertificates.relabel g63 PortBatch.g870 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg870) (by decide)

theorem boundg62 : Universal (edge g62) 13 :=
  combine_pieces g62 g59 g63 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 4, .inl 5]).get
    9 7 (by exact @boundg59) (by exact @boundg63) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g62 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg62) (by exact @boundg2) (by decide) (by decide)

def g64 : Edges 9 := [(3,0), (4,3), (5,3), (6,0), (7,6), (8,6)]

def g65 : Edges 7 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4)]

theorem boundg65 : Universal (edge g65) 10 :=
  LeafCertificates.relabel g65 PortBatch.g867 ([1, 0, 5, 6, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg867) (by decide)

theorem boundg64 : Universal (edge g64) 10 :=
  combine_pieces g64 g65 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg65) (by exact @boundg9) (by decide) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g25 g64 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 1, .inl 2]).get
    3 10 (by exact @boundg25) (by exact @boundg64) (by decide) (by decide)

def g66 : Edges 12 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,0), (8,7), (9,7), (10,1), (11,1)]

def g67 : Edges 8 := [(3,0), (4,3), (5,0), (6,5), (7,5)]

def g68 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (5,3)]

theorem boundg68 : Universal (edge g68) 7 :=
  LeafCertificates.relabel g68 PortBatch.g254 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg254) (by decide)

theorem boundg67 : Universal (edge g67) 8 :=
  combine_pieces g67 g68 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg68) (by exact @boundg9) (by decide) (by decide)

def g66p1 : Rule (edge g66) :=
  labelled_rule g66 g25 g67 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1, .inl 2]).get
    3 8 (by exact @boundg25) (by exact @boundg67) (by decide) (by decide)

def g69 : Edges 11 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,0), (7,6), (8,6), (9,1), (10,1)]

noncomputable def middle10grade : Fin 11 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g69) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g69) middle10grade 15 5 7 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,0,false,0), (6,0,false,0), (5,4,false,0), (7,6,false,0), (8,6,false,0), (9,1,false,0), (10,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g69) (edge g8) middle10grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g70 : Edges 10 := [(0,1), (0,2), (4,3), (6,5), (7,5), (8,0), (9,0)]

def g71 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def g72 : Edges 5 := [(1,0), (3,2), (4,2)]

theorem boundg71 : Universal (edge g71) 7 :=
  LeafCertificates.relabel g71 g5 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg72 : Universal (edge g72) 5 :=
  LeafCertificates.relabel g72 PortPilot.g35 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

theorem boundg70 : Universal (edge g70) 10 :=
  combine_pieces g70 g71 g72 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4]).get
    7 5 (by exact @boundg71) (by exact @boundg72) (by decide) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g70 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g9 g67 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg67) (by decide) (by decide)

def g73 : Edges 10 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,0), (7,6), (8,1), (9,1)]

noncomputable def middle11grade : Fin 10 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g73) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g73) middle11grade 13 4 6 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,0,false,0), (6,0,false,0), (5,4,false,0), (7,6,false,0), (8,1,false,0), (9,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g73) (edge g8) middle11grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g74 : Edges 9 := [(0,1), (0,2), (4,3), (6,5), (7,0), (8,0)]

def g75 : Edges 4 := [(1,0), (3,2)]

theorem boundg75 : Universal (edge g75) 4 :=
  LeafCertificates.relabel g75 PortPilot.g25 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg25) (by decide)

theorem boundg74 : Universal (edge g74) 9 :=
  combine_pieces g74 g71 g75 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4]).get
    7 4 (by exact @boundg71) (by exact @boundg75) (by decide) (by decide)

def g73p0 : Rule (edge g73) :=
  labelled_rule g73 g74 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg74) (by exact @boundg2) (by decide) (by decide)

def g76 : Edges 7 := [(3,0), (4,3), (5,0), (6,5)]

theorem boundg76 : Universal (edge g76) 7 :=
  LeafCertificates.relabel g76 PortBatch.g109 ([0, 4, 5, 1, 2, 3, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg109) (by decide)

def g73p1 : Rule (edge g73) :=
  labelled_rule g73 g9 g76 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg76) (by decide) (by decide)

def g77 : Edges 8 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,1), (7,1)]

theorem boundg77 : Universal (edge g77) 11 :=
  LeafCertificates.relabel g77 PortBatch.g408 ([1, 2, 3, 4, 0, 7, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg408) (by decide)

def g73p4 : Rule (edge g73) :=
  labelled_rule g73 g8 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @boundg8) (by exact @boundg77) (by decide) (by decide)

def g78 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (5,0), (6,5), (7,1), (8,1)]

def g79 : Edges 6 := [(3,0), (4,0), (5,4)]

theorem boundg79 : Universal (edge g79) 6 :=
  LeafCertificates.relabel g79 PortBatch.g111 ([0, 3, 4, 1, 2, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g78p1 : Rule (edge g78) :=
  labelled_rule g78 g9 g79 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg79) (by decide) (by decide)

def g78p4 : Rule (edge g78) :=
  labelled_rule g78 g2 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg2) (by exact @boundg77) (by decide) (by decide)

def g80 : Edges 7 := [(1,0), (1,2), (1,3), (4,0), (5,1), (6,1)]

def g81 : Edges 4 := [(3,0)]

theorem boundg81 : Universal (edge g81) 4 :=
  LeafCertificates.relabel g81 PortPilot.g63 ([3, 1, 2, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g80p1 : Rule (edge g80) :=
  labelled_rule g80 g9 g81 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg81) (by decide) (by decide)

def g82 : Edges 6 := [(1,0), (1,2), (1,3), (4,0), (5,1)]

theorem boundg82 : Universal (edge g82) 8 :=
  LeafCertificates.relabel g82 PortBatch.g394 ([1, 2, 3, 4, 0, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg394) (by decide)

def g80p5 : Rule (edge g80) :=
  labelled_rule g80 g2 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 8 (by exact @boundg2) (by exact @boundg82) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 10 :=
  by_window ([g80p1, g80p5] : List (Rule (edge g80))).get 10 0 4 (by decide) (by decide)

def g78p5 : Rule (edge g78) :=
  labelled_rule g78 g8 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 10 (by exact @boundg8) (by exact @boundg80) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 12 :=
  by_window ([g78p1, g78p4, g78p5] : List (Rule (edge g78))).get 12 0 6 (by decide) (by decide)

def g73p5 : Rule (edge g73) :=
  labelled_rule g73 g2 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg2) (by exact @boundg78) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 13 :=
  ScoreSeed.by_scores ([g73p0, g73p1, g73p4, g73p5] : List (Rule (edge g73))).get 13 4 6 (by decide) middle11

def g69p7 : Rule (edge g69) :=
  labelled_rule g69 g2 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg2) (by exact @boundg73) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 15 :=
  ScoreSeed.by_scores ([g69p0, g69p1, g69p7] : List (Rule (edge g69))).get 15 5 7 (by decide) middle10

def g66p2 : Rule (edge g66) :=
  labelled_rule g66 g2 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg2) (by exact @boundg69) (by decide) (by decide)

def g83 : Edges 9 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,1), (8,1)]

def g84 : Edges 5 := [(3,0), (4,3)]

theorem boundg84 : Universal (edge g84) 5 :=
  LeafCertificates.relabel g84 PortBatch.g393 ([1, 2, 3, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g83p1 : Rule (edge g83) :=
  labelled_rule g83 g25 g84 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2]).get
    3 5 (by exact @boundg25) (by exact @boundg84) (by decide) (by decide)

def g83p2 : Rule (edge g83) :=
  labelled_rule g83 g2 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg2) (by exact @boundg77) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 14 :=
  by_window ([g83p1, g83p2] : List (Rule (edge g83))).get 14 0 5 (by decide) (by decide)

def g66p7 : Rule (edge g66) :=
  labelled_rule g66 g9 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 14 (by exact @boundg9) (by exact @boundg83) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 17 :=
  by_window ([g66p1, g66p2, g66p7] : List (Rule (edge g66))).get 17 0 8 (by decide) (by decide)

def g61p6 : Rule (edge g61) :=
  labelled_rule g61 g2 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg2) (by exact @boundg66) (by decide) (by decide)

def g85 : Edges 10 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,1), (9,1)]

def g86 : Edges 6 := [(3,0), (4,3), (5,3)]

theorem boundg86 : Universal (edge g86) 6 :=
  LeafCertificates.relabel g86 PortBatch.g389 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g25 g86 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2]).get
    3 6 (by exact @boundg25) (by exact @boundg86) (by decide) (by decide)

def g87 : Edges 7 := [(1,0), (1,3), (1,4), (2,1), (5,1), (6,1)]

def g87p1 : Rule (edge g87) :=
  labelled_rule g87 g25 g25 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    3 3 (by exact @boundg25) (by exact @boundg25) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 11 :=
  by_window ([g87p1] : List (Rule (edge g87))).get 11 3 3 (by decide) (by decide)

def g85p5 : Rule (edge g85) :=
  labelled_rule g85 g9 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6)]).get
    2 11 (by exact @boundg9) (by exact @boundg87) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 15 :=
  by_window ([g85p1, g85p5] : List (Rule (edge g85))).get 15 2 6 (by decide) (by decide)

def g61p5 : Rule (edge g61) :=
  labelled_rule g61 g9 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 15 (by exact @boundg9) (by exact @boundg85) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 19 :=
  ScoreSeed.by_scores ([g61p0, g61p1, g61p6, g61p5] : List (Rule (edge g61))).get 19 6 9 (by decide) middle9

def g57p9 : Rule (edge g57) :=
  labelled_rule g57 g2 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg2) (by exact @boundg61) (by decide) (by decide)

def g88 : Edges 11 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,5), (9,1), (10,1)]

def g89 : Edges 7 := [(3,0), (4,3), (5,3), (6,3)]

theorem boundg89 : Universal (edge g89) 7 :=
  combine_pieces g89 g23 g9 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @boundg23) (by exact @boundg9) (by decide) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g25 g89 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 1, .inl 2]).get
    3 7 (by exact @boundg25) (by exact @boundg89) (by decide) (by decide)

def g90 : Edges 10 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,4), (7,4), (8,1), (9,1)]

def g90p1 : Rule (edge g90) :=
  labelled_rule g90 g9 g89 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg9) (by exact @boundg89) (by decide) (by decide)

def g91 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,4), (7,1), (8,1)]

theorem boundg91 : Universal (edge g91) 13 :=
  LeafCertificates.relabel g91 PortBatch.g388 ([1, 2, 3, 4, 0, 7, 8, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg388) (by decide)

def g90p5 : Rule (edge g90) :=
  labelled_rule g90 g2 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg2) (by exact @boundg91) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 15 :=
  by_window ([g90p1, g90p5] : List (Rule (edge g90))).get 15 0 7 (by decide) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g2 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg2) (by exact @boundg90) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 18 :=
  by_window ([g88p1, g88p2] : List (Rule (edge g88))).get 18 0 7 (by decide) (by decide)

def g57p5 : Rule (edge g57) :=
  labelled_rule g57 g9 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 18 (by exact @boundg9) (by exact @boundg88) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 21 :=
  ScoreSeed.by_scores ([g57p0, g57p1, g57p9, g57p5] : List (Rule (edge g57))).get 21 7 10 (by decide) middle8

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g2 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg2) (by exact @boundg57) (by decide) (by decide)

def g92 : Edges 12 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,1), (11,1)]

def g92p1 : Rule (edge g92) :=
  labelled_rule g92 g6 g89 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 2, .inl 3]).get
    4 7 (by exact @boundg6) (by exact @boundg89) (by decide) (by decide)

def g93 : Edges 8 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,1), (7,1)]

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g6 g25 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg6) (by exact @boundg25) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 13 :=
  by_window ([g93p1] : List (Rule (edge g93))).get 13 4 3 (by decide) (by decide)

def g92p6 : Rule (edge g92) :=
  labelled_rule g92 g25 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 13 (by exact @boundg25) (by exact @boundg93) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 19 :=
  by_window ([g92p1, g92p6] : List (Rule (edge g92))).get 19 3 7 (by decide) (by decide)

def g55p6 : Rule (edge g55) :=
  labelled_rule g55 g9 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 19 (by exact @boundg9) (by exact @boundg92) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 23 :=
  by_window ([g55p1, g55p2, g55p6] : List (Rule (edge g55))).get 23 0 11 (by decide) (by decide)

def g49p7 : Rule (edge g49) :=
  labelled_rule g49 g2 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @boundg2) (by exact @boundg55) (by decide) (by decide)

def g49p6 : Rule (edge g49) :=
  labelled_rule g49 g25 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 19 (by exact @boundg25) (by exact @boundg92) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 26 :=
  ScoreSeed.by_scores ([g49p0, g49p1, g49p7, g49p6] : List (Rule (edge g49))).get 26 9 13 (by decide) middle7

def g44p11 : Rule (edge g44) :=
  labelled_rule g44 g2 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @boundg2) (by exact @boundg49) (by decide) (by decide)

def g94 : Edges 13 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,1)]

def g94p1 : Rule (edge g94) :=
  labelled_rule g94 g6 g10 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 2, .inl 3]).get
    4 9 (by exact @boundg6) (by exact @boundg10) (by decide) (by decide)

def g95 : Edges 12 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,5), (9,5), (10,1), (11,1)]

theorem boundg95 : Universal (edge g95) 19 :=
  LeafCertificates.relabel g95 g39 ([0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 3, 11]).get false (by decide) (by decide) (by exact @boundg39) (by decide)

def g94p2 : Rule (edge g94) :=
  labelled_rule g94 g2 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 19 (by exact @boundg2) (by exact @boundg95) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 23 :=
  by_window ([g94p1, g94p2] : List (Rule (edge g94))).get 23 0 9 (by decide) (by decide)

def g44p6 : Rule (edge g44) :=
  labelled_rule g44 g25 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 23 (by exact @boundg25) (by exact @boundg94) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 29 :=
  ScoreSeed.by_scores ([g44p0, g44p1, g44p11, g44p6] : List (Rule (edge g44))).get 29 11 15 (by decide) middle6

def g40p7 : Rule (edge g40) :=
  labelled_rule g40 g2 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 29 (by exact @boundg2) (by exact @boundg44) (by decide) (by decide)

theorem fixed8r2t0e0 : Universal (edge g40) 33 :=
  ScoreSeed.by_scores ([g40p0, g40p1, g40p7] : List (Rule (edge g40))).get 33 13 19 (by decide) (PortOrder.turn_middle (D:=edge g40) (E:=edge g41) (by decide) middle5 (by decide))

theorem corner8r2t0e0 : Universal (PendantPivot.Growth (edge g0) 1 true 2 0) 33 :=
  ForestBudget.transport (E:=edge g40) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get),by decide⟩ (by decide) (by exact @fixed8r2t0e0)

def g96 : Edges 17 := [(1,0), (1,4), (1,5), (1,16), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g97 : Edges 16 := [(0,3), (0,4), (0,15), (1,0), (2,0), (6,5), (7,5), (8,5), (9,5), (11,10), (12,10), (13,10), (14,10)]

def g98 : Edges 6 := [(0,3), (0,4), (0,5), (1,0), (2,0)]

theorem boundg98 : Universal (edge g98) 9 :=
  LeafCertificates.relabel g98 g59 ([0, 2, 3, 1, 4, 5]).get true (by decide) (by decide) (by exact @boundg59) (by decide)

theorem boundg97 : Universal (edge g97) 19 :=
  combine_pieces g97 g98 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5]).get
    9 13 (by exact @boundg98) (by exact @boundg30) (by decide) (by decide)

def g96p0 : Rule (edge g96) :=
  labelled_rule g96 g97 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg97) (by exact @boundg2) (by decide) (by decide)

def g99 : Edges 14 := [(3,0), (4,3), (5,3), (6,3), (7,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

theorem boundg99 : Universal (edge g99) 20 :=
  combine_pieces g99 g21 g25 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2]).get
    20 3 (by exact @boundg21) (by exact @boundg25) (by decide) (by decide)

def g96p1 : Rule (edge g96) :=
  labelled_rule g96 g9 g99 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    2 20 (by exact @boundg9) (by exact @boundg99) (by decide) (by decide)

def g100 : Edges 16 := [(1,0), (1,3), (1,4), (1,15), (2,1), (5,0), (6,5), (7,5), (8,5), (9,5), (10,0), (11,10), (12,10), (13,10), (14,10)]

noncomputable def middle12grade : Fin 16 → ℕ := ([0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g100) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g100) middle12grade 28 11 16 {1}
    [(0,1,true,0), (3,1,true,0), (5,0,false,0), (10,0,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,10,false,0), (4,1,true,0), (15,1,true,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g100) (edge g8) middle12grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g101 : Edges 15 := [(0,2), (0,3), (0,14), (1,0), (5,4), (6,4), (7,4), (8,4), (10,9), (11,9), (12,9), (13,9)]

def g102 : Edges 10 := [(0,2), (0,3), (0,9), (1,0), (5,4), (6,4), (7,4), (8,4)]

theorem boundg102 : Universal (edge g102) 12 :=
  LeafCertificates.relabel g102 PortBatch.g878 ([1, 0, 2, 3, 5, 6, 7, 8, 9, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg878) (by decide)

theorem boundg101 : Universal (edge g101) 17 :=
  combine_pieces g101 g3 g102 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg3) (by exact @boundg102) (by decide) (by decide)

def g100p0 : Rule (edge g100) :=
  labelled_rule g100 g101 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg101) (by exact @boundg2) (by decide) (by decide)

def g100p1 : Rule (edge g100) :=
  labelled_rule g100 g8 g99 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 20 (by exact @boundg8) (by exact @boundg99) (by decide) (by decide)

def g103 : Edges 11 := [(1,0), (1,3), (1,4), (1,10), (2,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

noncomputable def middle13grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g103) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g103) middle13grade 17 5 8 {1}
    [(0,1,true,0), (3,1,true,0), (4,1,true,0), (10,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g103) (edge g8) middle13grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g104 : Edges 9 := [(3,0), (4,3), (5,3), (6,3), (7,3)]

theorem boundg104 : Universal (edge g104) 9 :=
  combine_pieces g104 g11 g25 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    9 3 (by exact @boundg11) (by exact @boundg25) (by decide) (by decide)

def g103p1 : Rule (edge g103) :=
  labelled_rule g103 g8 g104 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg8) (by exact @boundg104) (by decide) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g102 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg102) (by exact @boundg2) (by decide) (by decide)

def g105 : Edges 10 := [(1,0), (1,2), (1,3), (1,9), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g2 g104 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg2) (by exact @boundg104) (by decide) (by decide)

def g106 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg106 : Universal (edge g106) 8 :=
  LeafCertificates.relabel g106 g3 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

def g105p4 : Rule (edge g105) :=
  labelled_rule g105 g6 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4)]).get
    4 8 (by exact @boundg6) (by exact @boundg106) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 16 :=
  by_window ([g105p1, g105p4] : List (Rule (edge g105))).get 16 0 8 (by decide) (by decide)

def g103p2 : Rule (edge g103) :=
  labelled_rule g103 g2 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg2) (by exact @boundg105) (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 17 :=
  ScoreSeed.by_scores ([g103p1, g103p0, g103p2] : List (Rule (edge g103))).get 17 5 8 (by decide) middle13

def g100p5 : Rule (edge g100) :=
  labelled_rule g100 g6 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 17 (by exact @boundg6) (by exact @boundg103) (by decide) (by decide)

def g107 : Edges 15 := [(1,0), (1,2), (1,3), (1,14), (4,0), (5,4), (6,4), (7,4), (8,4), (9,0), (10,9), (11,9), (12,9), (13,9)]

def g108 : Edges 15 := [(0,1), (0,4), (0,9), (2,1), (3,1), (4,5), (4,6), (4,7), (4,8), (9,10), (9,11), (9,12), (9,13), (14,1)]

noncomputable def middle14grade : Fin 15 → ℕ := ([0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g108) 26 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g108) middle14grade 26 10 15 {4}
    [(0,4,false,0), (5,4,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (14,1,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (6,4,true,0), (7,4,true,0), (8,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g108) (edge g8) middle14grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g109 : Edges 14 := [(0,1), (0,2), (0,13), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,8), (12,8)]

def g110 : Edges 9 := [(0,1), (0,2), (0,8), (4,3), (5,3), (6,3), (7,3)]

def g111 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg111 : Universal (edge g111) 6 :=
  LeafCertificates.relabel g111 g47 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg47) (by decide)

theorem boundg110 : Universal (edge g110) 11 :=
  combine_pieces g110 g3 g111 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 6 (by exact @boundg3) (by exact @boundg111) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 16 :=
  combine_pieces g109 g3 g110 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 11 (by exact @boundg3) (by exact @boundg110) (by decide) (by decide)

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g109 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg109) (by exact @boundg2) (by decide) (by decide)

def g107p1 : Rule (edge g107) :=
  labelled_rule g107 g2 g99 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg2) (by exact @boundg99) (by decide) (by decide)

def g107p4 : Rule (edge g107) :=
  labelled_rule g107 g6 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 16 (by exact @boundg6) (by exact @boundg105) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 26 :=
  ScoreSeed.by_scores ([g107p0, g107p1, g107p4] : List (Rule (edge g107))).get 26 10 15 (by decide) (PortOrder.turn_middle (D:=edge g107) (E:=edge g108) (by decide) middle14 (by decide))

def g100p2 : Rule (edge g100) :=
  labelled_rule g100 g2 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 26 (by exact @boundg2) (by exact @boundg107) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 28 :=
  ScoreSeed.by_scores ([g100p0, g100p1, g100p5, g100p2] : List (Rule (edge g100))).get 28 11 16 (by decide) middle12

def g96p2 : Rule (edge g96) :=
  labelled_rule g96 g2 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @boundg2) (by exact @boundg100) (by decide) (by decide)

def g112 : Edges 12 := [(1,0), (1,4), (1,5), (1,11), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g112p1 : Rule (edge g112) :=
  labelled_rule g112 g9 g104 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 9 (by exact @boundg9) (by exact @boundg104) (by decide) (by decide)

def g112p2 : Rule (edge g112) :=
  labelled_rule g112 g2 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg2) (by exact @boundg103) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 19 :=
  by_window ([g112p1, g112p2] : List (Rule (edge g112))).get 19 0 9 (by decide) (by decide)

def g96p6 : Rule (edge g96) :=
  labelled_rule g96 g6 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 19 (by exact @boundg6) (by exact @boundg112) (by decide) (by decide)

noncomputable def a2roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 3 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g96) :=
  PortOrder.labelled g96 (PortOrder.four 2 3 10 0) (PortOrder.four 2 3 13 0) (PortOrder.four 12 15 13 0)
    (PortOrder.forests g9 g25 g30 g2) (PortOrder.four_bounds g9 g25 g30 g2 (by exact @boundg9) (by exact @boundg25) (by exact @boundg30) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g25 g30 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 3 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g96) :=
  PortOrder.labelled g96 (PortOrder.four 2 3 10 0) (PortOrder.four 2 3 13 0) (PortOrder.four 15 13 13 0)
    (PortOrder.forests g9 g25 g30 g2) (PortOrder.four_bounds g9 g25 g30 g2 (by exact @boundg9) (by exact @boundg25) (by exact @boundg30) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g9 g25 g30 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed8r0t1e0 : Universal (edge g96) 31 :=
  PortOrder.by_crossing ([g96p0, g96p1, g96p2, g96p6] : List (Rule (edge g96))).get ([a2, a3] : List (PortOrder.Rule (edge g96))).get 31 15 (by decide) (by decide) (by decide)

theorem corner8r0t1e0 : Universal (PendantPivot.Growth (edge g0) 1 true 0 1) 31 :=
  ForestBudget.transport (E:=edge g96) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed8r0t1e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners08
