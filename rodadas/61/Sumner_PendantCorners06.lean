import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners06
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13), (15,0)]

def g1 : Edges 1 := []

theorem boundg1 : Universal (edge g1) 1 :=
  LeafCertificates.relabel g1 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g0) 29 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g0) middle0grade 29 12 15 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (7,1,true,0), (14,8,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g0) (edge g1) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g2 : Edges 0 := []

def g3 : Edges 15 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12), (14,0)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g4 : Edges 11 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (4,8), (10,0)]

def g5 : Edges 4 := []

def g6 : Edges 11 := [(0,10), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,4), (9,3)]

noncomputable def middle1grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g6) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g6) middle1grade 16 6 8 {0}
    [(1,0,false,0), (3,0,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (2,1,false,0), (9,3,false,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g6) (edge g1) middle1grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g7 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (3,7), (8,0)]

def g8 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g9 : Edges 4 := [(0,1), (1,2), (3,0)]

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 PortPilot.g12 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem boundg7 : Universal (edge g7) 9 :=
  combine_pieces g7 g8 g9 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 4 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g4p3 : Rule (edge g4) :=
  labelled_rule g4 g7 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg7) (by exact @boundg1) (by decide) (by decide)

def g10 : Edges 10 := [(0,1), (0,3), (1,2), (3,8), (9,0)]

def g11 : Edges 6 := [(0,1), (0,3), (1,2), (3,4), (5,0)]

theorem boundg11 : Universal (edge g11) 7 :=
  LeafCertificates.relabel g11 PortPilot.g23 ([1, 0, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg23) (by decide)

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg10 : Universal (edge g10) 10 :=
  combine_pieces g10 g11 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg11) (by exact @boundg5) (by decide) (by decide)

def g4p4 : Rule (edge g4) :=
  labelled_rule g4 g2 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg2) (by exact @boundg10) (by decide) (by decide)

def g12 : Edges 10 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (3,7), (9,0)]

theorem boundg12 : Universal (edge g12) 15 :=
  LeafCertificates.relabel g12 PortBatch.g510 ([0, 9, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg510) (by decide)

def g4p2 : Rule (edge g4) :=
  labelled_rule g4 g12 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg12) (by exact @boundg2) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 16 :=
  ScoreSeed.by_scores ([g4p3, g4p4, g4p2] : List (Rule (edge g4))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g4) (E:=edge g6) (by decide) middle1 (by decide))

theorem boundg3 : Universal (edge g3) 16 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g2 g3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

def g13 : Edges 14 := [(0,6), (1,2), (1,3), (1,4), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11), (13,0)]

def g14 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,0)]

theorem boundg14 : Universal (edge g14) 14 :=
  LeafCertificates.relabel g14 PortBatch.g128 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg128) (by decide)

theorem boundg13 : Universal (edge g13) 17 :=
  combine_pieces g13 g14 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @boundg14) (by exact @boundg8) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g13 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 1 (by exact @boundg13) (by exact @boundg1) (by decide) (by decide)

def g15 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12), (14,0)]

noncomputable def middle2grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g15) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g15) middle2grade 26 11 13 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (14,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g15) (edge g1) middle2grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g16 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,12), (13,0)]

def g17 : Edges 10 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0)]

theorem boundg17 : Universal (edge g17) 14 :=
  LeafCertificates.relabel g17 PortPilot.g54 ([0, 3, 4, 5, 6, 7, 8, 1, 2, 9]).get false (by decide) (by decide) (by exact @PortPilot.boundg54) (by decide)

theorem boundg16 : Universal (edge g16) 14 :=
  combine_pieces g16 g17 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 4 (by exact @boundg17) (by exact @boundg5) (by decide) (by decide)

def g15p8 : Rule (edge g15) :=
  labelled_rule g15 g2 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg2) (by exact @boundg16) (by decide) (by decide)

def g18 : Edges 13 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10), (12,0)]

def g19 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg19 : Universal (edge g19) 6 :=
  LeafCertificates.relabel g19 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg18 : Universal (edge g18) 15 :=
  combine_pieces g18 g14 g19 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg14) (by exact @boundg19) (by decide) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g18 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg18) (by exact @boundg1) (by decide) (by decide)

def g20 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11), (13,0)]

noncomputable def middle3grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g20) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g20) middle3grade 24 10 12 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g20) (edge g1) middle3grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g21 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,11), (12,0)]

def g22 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0)]

theorem boundg22 : Universal (edge g22) 12 :=
  LeafCertificates.relabel g22 PortPilot.g85 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortPilot.boundg85) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  combine_pieces g21 g22 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8]).get
    12 4 (by exact @boundg22) (by exact @boundg5) (by decide) (by decide)

def g20p7 : Rule (edge g20) :=
  labelled_rule g20 g2 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg2) (by exact @boundg21) (by decide) (by decide)

def g23 : Edges 12 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (5,9), (11,0)]

def g24 : Edges 3 := [(0,1), (0,2)]

theorem boundg24 : Universal (edge g24) 4 :=
  LeafCertificates.relabel g24 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg23 : Universal (edge g23) 14 :=
  combine_pieces g23 g14 g24 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg14) (by exact @boundg24) (by decide) (by decide)

def g20p1 : Rule (edge g20) :=
  labelled_rule g20 g23 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg23) (by exact @boundg1) (by decide) (by decide)

def g25 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10), (12,0)]

noncomputable def middle4grade : Fin 13 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g25) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g25) middle4grade 21 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (12,0,false,0), (11,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g25) (edge g1) middle4grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g26 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,10), (11,0)]

def g27 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0)]

theorem boundg27 : Universal (edge g27) 10 :=
  LeafCertificates.relabel g27 PortPilot.g81 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortPilot.boundg81) (by decide)

theorem boundg26 : Universal (edge g26) 12 :=
  combine_pieces g26 g27 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7]).get
    10 4 (by exact @boundg27) (by exact @boundg5) (by decide) (by decide)

def g25p6 : Rule (edge g25) :=
  labelled_rule g25 g2 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg2) (by exact @boundg26) (by decide) (by decide)

def g28 : Edges 11 := [(0,1), (1,4), (2,1), (2,3), (5,6), (5,7), (5,8), (5,9), (10,0)]

def g29 : Edges 6 := [(0,1), (1,4), (2,1), (2,3), (5,0)]

theorem boundg29 : Universal (edge g29) 7 :=
  LeafCertificates.relabel g29 PortPilot.g28 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg28) (by decide)

theorem boundg28 : Universal (edge g28) 12 :=
  combine_pieces g28 g8 g29 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    8 7 (by exact @boundg8) (by exact @boundg29) (by decide) (by decide)

def g25p5 : Rule (edge g25) :=
  labelled_rule g25 g28 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10]).get
    12 1 (by exact @boundg28) (by exact @boundg1) (by decide) (by decide)

def g30 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (5,9), (11,0)]

noncomputable def middle5grade : Fin 12 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g30) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g30) middle5grade 18 8 10 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (9,5,true,0), (11,0,false,0), (10,4,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g30) (edge g1) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g31 : Edges 10 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (4,8), (9,0)]

def g32 : Edges 5 := [(0,1), (1,3), (2,1), (4,0)]

theorem boundg32 : Universal (edge g32) 5 :=
  LeafCertificates.relabel g32 PortPilot.g20 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

theorem boundg31 : Universal (edge g31) 10 :=
  combine_pieces g31 g8 g32 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    8 5 (by exact @boundg8) (by exact @boundg32) (by decide) (by decide)

def g30p4 : Rule (edge g30) :=
  labelled_rule g30 g31 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg31) (by exact @boundg1) (by decide) (by decide)

def g33 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,9), (10,0)]

def g34 : Edges 7 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0)]

theorem boundg34 : Universal (edge g34) 8 :=
  LeafCertificates.relabel g34 PortPilot.g19 ([1, 2, 3, 4, 0, 6, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg19) (by decide)

theorem boundg33 : Universal (edge g33) 11 :=
  combine_pieces g33 g34 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5, .inl 6]).get
    8 4 (by exact @boundg34) (by exact @boundg5) (by decide) (by decide)

def g30p5 : Rule (edge g30) :=
  labelled_rule g30 g2 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg33) (by decide) (by decide)

def g35 : Edges 11 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (4,8), (10,0)]

noncomputable def middle6grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g35) 17 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g35) middle6grade 17 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (8,4,true,0), (10,0,false,0), (9,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g35) (edge g1) middle6grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g36 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (3,6), (3,7), (8,0)]

def g37 : Edges 4 := [(0,1), (2,1), (3,0)]

theorem boundg37 : Universal (edge g37) 4 :=
  LeafCertificates.relabel g37 PortPilot.g29 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem boundg36 : Universal (edge g36) 9 :=
  combine_pieces g36 g8 g37 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 4 (by exact @boundg8) (by exact @boundg37) (by decide) (by decide)

def g35p3 : Rule (edge g35) :=
  labelled_rule g35 g36 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg36) (by exact @boundg1) (by decide) (by decide)

def g38 : Edges 10 := [(0,1), (0,3), (2,1), (3,8), (9,0)]

def g39 : Edges 6 := [(0,1), (0,3), (2,1), (3,4), (5,0)]

theorem boundg39 : Universal (edge g39) 7 :=
  LeafCertificates.relabel g39 g29 ([1, 2, 3, 0, 5, 4]).get true (by decide) (by decide) (by exact @boundg29) (by decide)

theorem boundg38 : Universal (edge g38) 10 :=
  combine_pieces g38 g39 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg39) (by exact @boundg5) (by decide) (by decide)

def g35p4 : Rule (edge g35) :=
  labelled_rule g35 g2 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg2) (by exact @boundg38) (by decide) (by decide)

def g40 : Edges 10 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (3,7), (9,0)]

theorem boundg40 : Universal (edge g40) 14 :=
  combine_pieces g40 g14 g1 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 1 (by exact @boundg14) (by exact @boundg1) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g40 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg40) (by exact @boundg2) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 17 :=
  ScoreSeed.by_scores ([g35p3, g35p4, g35p1] : List (Rule (edge g35))).get 17 8 9 (by decide) middle6

def g30p3 : Rule (edge g30) :=
  labelled_rule g30 g35 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 0 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 18 :=
  ScoreSeed.by_scores ([g30p4, g30p5, g30p3] : List (Rule (edge g30))).get 18 8 10 (by decide) middle5

def g25p3 : Rule (edge g25) :=
  labelled_rule g25 g30 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg30) (by exact @boundg2) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 21 :=
  ScoreSeed.by_scores ([g25p6, g25p5, g25p3] : List (Rule (edge g25))).get 21 9 11 (by decide) middle4

def g20p3 : Rule (edge g20) :=
  labelled_rule g20 g25 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg25) (by exact @boundg2) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 24 :=
  ScoreSeed.by_scores ([g20p7, g20p1, g20p3] : List (Rule (edge g20))).get 24 10 12 (by decide) middle3

def g15p3 : Rule (edge g15) :=
  labelled_rule g15 g20 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 0 (by exact @boundg20) (by exact @boundg2) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 26 :=
  ScoreSeed.by_scores ([g15p8, g15p1, g15p3] : List (Rule (edge g15))).get 26 11 13 (by decide) middle2

def g0p3 : Rule (edge g0) :=
  labelled_rule g0 g15 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 0 (by exact @boundg15) (by exact @boundg2) (by decide) (by decide)

theorem fixed6r0t0e0 : Universal (edge g0) 29 :=
  ScoreSeed.by_scores ([g0p2, g0p1, g0p3] : List (Rule (edge g0))).get 29 12 15 (by decide) middle0

theorem corner6r0t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed6r0t0e0)

def g41 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13), (15,0), (16,0)]

noncomputable def middle7grade : Fin 17 → ℕ := ([0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g41) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g41) middle7grade 31 13 17 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (15,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (16,0,false,0), (14,8,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g41) (edge g1) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g42 : Edges 16 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12), (14,0), (15,0)]

def g43 : Edges 12 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (4,8), (10,0), (11,0)]

def g44 : Edges 12 := [(0,10), (0,11), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,4), (9,3)]

noncomputable def middle8grade : Fin 12 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g44) 18 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g44) middle8grade 18 7 10 {0}
    [(1,0,false,0), (3,0,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (2,1,false,0), (9,3,false,0), (10,0,true,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g44) (edge g1) middle8grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g45 : Edges 11 := [(0,1), (0,3), (1,2), (3,8), (9,0), (10,0)]

def g46 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,0), (6,0)]

def g47 : Edges 2 := []

def g48 : Edges 4 := [(0,1), (2,3)]

theorem boundg47 : Universal (edge g47) 2 :=
  LeafCertificates.relabel g47 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg48 : Universal (edge g48) 4 :=
  LeafCertificates.relabel g48 PortPilot.g25 ([2, 1, 3, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg25) (by decide)

def g46p0 : Rule (edge g46) :=
  labelled_rule g46 g47 g48 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg47) (by exact @boundg48) (by decide) (by decide)

def g46p5 : Rule (edge g46) :=
  labelled_rule g46 g2 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 7 (by exact @boundg2) (by exact @boundg11) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 9 :=
  by_window ([g46p0, g46p5] : List (Rule (edge g46))).get 9 0 4 (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 11 :=
  combine_pieces g45 g46 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg46) (by exact @boundg5) (by decide) (by decide)

def g43p4 : Rule (edge g43) :=
  labelled_rule g43 g2 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg45) (by decide) (by decide)

def g49 : Edges 10 := [(0,1), (1,2), (3,4), (3,5), (3,6), (3,7), (8,0), (9,0)]

theorem boundg49 : Universal (edge g49) 11 :=
  LeafCertificates.relabel g49 PortBatch.g863 ([1, 0, 4, 5, 6, 7, 8, 9, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg863) (by decide)

def g43p3 : Rule (edge g43) :=
  labelled_rule g43 g49 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    11 1 (by exact @boundg49) (by exact @boundg1) (by decide) (by decide)

def g50 : Edges 11 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (3,7), (9,0), (10,0)]

noncomputable def middle9grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g50) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g50) middle9grade 17 7 9 {0}
    [(2,0,true,0), (9,0,false,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (10,0,false,0), (8,2,true,0), (1,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g50) (edge g1) middle9grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g51 : Edges 10 := [(0,1), (0,2), (2,7), (8,0), (9,0)]

def g52 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (5,0)]

theorem boundg52 : Universal (edge g52) 7 :=
  LeafCertificates.relabel g52 PortBatch.g116 ([1, 2, 0, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem boundg51 : Universal (edge g51) 10 :=
  combine_pieces g51 g52 g5 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg52) (by exact @boundg5) (by decide) (by decide)

def g50p3 : Rule (edge g50) :=
  labelled_rule g50 g2 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg2) (by exact @boundg51) (by decide) (by decide)

def g53 : Edges 9 := [(0,1), (2,3), (2,4), (2,5), (2,6), (7,0), (8,0)]

theorem boundg53 : Universal (edge g53) 10 :=
  LeafCertificates.relabel g53 PortBatch.g865 ([1, 0, 4, 5, 6, 7, 8, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg865) (by decide)

def g50p2 : Rule (edge g50) :=
  labelled_rule g50 g53 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    10 1 (by exact @boundg53) (by exact @boundg1) (by decide) (by decide)

def g54 : Edges 10 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,0), (9,0)]

noncomputable def middle10grade : Fin 10 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g54) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g54) middle10grade 16 7 8 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (8,0,false,0), (9,0,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g54) (edge g1) middle10grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g55 : Edges 9 := [(0,1), (1,6), (7,0), (8,0)]

def g56 : Edges 5 := [(0,1), (1,2), (3,0), (4,0)]

theorem boundg56 : Universal (edge g56) 6 :=
  LeafCertificates.relabel g56 PortBatch.g245 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg55 : Universal (edge g55) 9 :=
  combine_pieces g55 g56 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg56) (by exact @boundg5) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g2 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg2) (by exact @boundg55) (by decide) (by decide)

def g57 : Edges 8 := [(1,2), (1,3), (1,4), (1,5), (6,0), (7,0)]

theorem boundg57 : Universal (edge g57) 9 :=
  LeafCertificates.relabel g57 PortBatch.g614 ([6, 1, 0, 2, 3, 4, 5, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg614) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g57 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    9 1 (by exact @boundg57) (by exact @boundg1) (by decide) (by decide)

def g58 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0), (8,0)]

noncomputable def middle11grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g58) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g58) middle11grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,false,0), (8,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g58) (edge g1) middle11grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g59 : Edges 8 := [(0,1), (1,5), (6,0), (7,0)]

def g60 : Edges 3 := []

theorem boundg60 : Universal (edge g60) 3 :=
  LeafCertificates.relabel g60 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg59 : Universal (edge g59) 8 :=
  combine_pieces g59 g56 g60 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg56) (by exact @boundg60) (by decide) (by decide)

def g58p2 : Rule (edge g58) :=
  labelled_rule g58 g2 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg59) (by decide) (by decide)

def g61 : Edges 7 := [(1,2), (1,3), (1,4), (5,0), (6,0)]

theorem boundg61 : Universal (edge g61) 8 :=
  LeafCertificates.relabel g61 PortBatch.g652 ([4, 1, 0, 2, 3, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g61 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg61) (by exact @boundg1) (by decide) (by decide)

def g62 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0), (7,0)]

noncomputable def middle12grade : Fin 8 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g62) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g62) middle12grade 12 5 6 {0}
    [(1,0,true,0), (6,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (7,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g62) (edge g1) middle12grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g63 : Edges 7 := [(0,1), (1,4), (5,0), (6,0)]

theorem boundg63 : Universal (edge g63) 7 :=
  combine_pieces g63 g56 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    6 2 (by exact @boundg56) (by exact @boundg47) (by decide) (by decide)

def g62p2 : Rule (edge g62) :=
  labelled_rule g62 g2 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 6 := [(1,2), (1,3), (4,0), (5,0)]

def g65 : Edges 3 := [(1,0), (2,0)]

theorem boundg65 : Universal (edge g65) 4 :=
  LeafCertificates.relabel g65 g24 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

theorem boundg64 : Universal (edge g64) 7 :=
  combine_pieces g64 g65 g24 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 4 (by exact @boundg65) (by exact @boundg24) (by decide) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g64 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    7 1 (by exact @boundg64) (by exact @boundg1) (by decide) (by decide)

def g66 : Edges 7 := [(0,1), (1,4), (2,1), (2,3), (5,0), (6,0)]

def g67 : Edges 4 := [(0,3), (1,0), (1,2)]

theorem boundg67 : Universal (edge g67) 4 :=
  LeafCertificates.relabel g67 g37 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg37) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g47 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg47) (by exact @boundg67) (by decide) (by decide)

def g68 : Edges 6 := [(0,1), (1,3), (4,0), (5,0)]

theorem boundg68 : Universal (edge g68) 6 :=
  LeafCertificates.relabel g68 PortBatch.g306 ([1, 0, 5, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g66p2 : Rule (edge g66) :=
  labelled_rule g66 g2 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg68) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 8 :=
  by_window ([g66p0, g66p2] : List (Rule (edge g66))).get 8 0 4 (by decide) (by decide)

def g62p3 : Rule (edge g62) :=
  labelled_rule g62 g66 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg66) (by exact @boundg2) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 12 :=
  ScoreSeed.by_scores ([g62p2, g62p1, g62p3] : List (Rule (edge g62))).get 12 5 6 (by decide) middle12

def g58p3 : Rule (edge g58) :=
  labelled_rule g58 g62 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg62) (by exact @boundg2) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 14 :=
  ScoreSeed.by_scores ([g58p2, g58p1, g58p3] : List (Rule (edge g58))).get 14 6 7 (by decide) middle11

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g58 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg58) (by exact @boundg2) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 16 :=
  ScoreSeed.by_scores ([g54p2, g54p1, g54p3] : List (Rule (edge g54))).get 16 7 8 (by decide) middle10

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g54 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 0 (by exact @boundg54) (by exact @boundg2) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 17 :=
  ScoreSeed.by_scores ([g50p3, g50p2, g50p1] : List (Rule (edge g50))).get 17 7 9 (by decide) middle9

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g50 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 0 (by exact @boundg50) (by exact @boundg2) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 18 :=
  ScoreSeed.by_scores ([g43p4, g43p3, g43p2] : List (Rule (edge g43))).get 18 7 10 (by decide) (PortOrder.turn_middle (D:=edge g43) (E:=edge g44) (by decide) middle8 (by decide))

theorem boundg42 : Universal (edge g42) 18 :=
  combine_pieces g42 g43 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @boundg43) (by exact @boundg5) (by decide) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g2 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg2) (by exact @boundg42) (by decide) (by decide)

def g69 : Edges 15 := [(0,6), (1,2), (1,3), (1,4), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11), (13,0), (14,0)]

theorem boundg69 : Universal (edge g69) 18 :=
  combine_pieces g69 g54 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 8 (by exact @boundg54) (by exact @boundg8) (by decide) (by decide)

def g41p1 : Rule (edge g41) :=
  labelled_rule g41 g69 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 1 (by exact @boundg69) (by exact @boundg1) (by decide) (by decide)

def g70 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12), (14,0), (15,0)]

def g71 : Edges 16 := [(0,14), (0,15), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8), (13,7)]

noncomputable def middle13grade : Fin 16 → ℕ := ([13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g71) 27 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g71) middle13grade 27 11 15 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (6,1,false,0), (13,7,false,0), (14,0,true,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g71) (edge g1) middle13grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g72 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,12), (13,0), (14,0)]

def g73 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0), (10,0)]

def g74 : Edges 11 := [(0,9), (0,10), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (8,7)]

noncomputable def middle14grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g74) 16 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g74) middle14grade 16 6 9 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,false,0), (6,1,false,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g74) (edge g1) middle14grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g75 : Edges 10 := [(0,1), (0,6), (1,5), (6,7), (8,0), (9,0)]

theorem boundg75 : Universal (edge g75) 10 :=
  combine_pieces g75 g46 g60 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg46) (by exact @boundg60) (by decide) (by decide)

def g73p2 : Rule (edge g73) :=
  labelled_rule g73 g2 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg2) (by exact @boundg75) (by decide) (by decide)

def g76 : Edges 9 := [(0,5), (1,2), (1,3), (1,4), (5,6), (7,0), (8,0)]

theorem boundg76 : Universal (edge g76) 10 :=
  LeafCertificates.relabel g76 PortBatch.g341 ([0, 3, 4, 5, 6, 1, 2, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

def g73p1 : Rule (edge g73) :=
  labelled_rule g73 g76 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg76) (by exact @boundg1) (by decide) (by decide)

def g77 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0), (9,0)]

def g78 : Edges 7 := [(0,4), (1,0), (1,2), (1,3), (5,6)]

theorem boundg78 : Universal (edge g78) 7 :=
  LeafCertificates.relabel g78 PortPilot.g86 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g47 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg47) (by exact @boundg78) (by decide) (by decide)

def g79 : Edges 9 := [(0,1), (0,5), (1,4), (5,6), (7,0), (8,0)]

theorem boundg79 : Universal (edge g79) 9 :=
  combine_pieces g79 g46 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg46) (by exact @boundg47) (by decide) (by decide)

def g77p2 : Rule (edge g77) :=
  labelled_rule g77 g2 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg2) (by exact @boundg79) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 14 :=
  by_window ([g77p0, g77p2] : List (Rule (edge g77))).get 14 0 7 (by decide) (by decide)

def g73p3 : Rule (edge g73) :=
  labelled_rule g73 g77 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg77) (by exact @boundg2) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 16 :=
  ScoreSeed.by_scores ([g73p2, g73p1, g73p3] : List (Rule (edge g73))).get 16 6 9 (by decide) (PortOrder.turn_middle (D:=edge g73) (E:=edge g74) (by decide) middle14 (by decide))

theorem boundg72 : Universal (edge g72) 16 :=
  combine_pieces g72 g73 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg73) (by exact @boundg5) (by decide) (by decide)

def g70p8 : Rule (edge g70) :=
  labelled_rule g70 g2 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg2) (by exact @boundg72) (by decide) (by decide)

def g80 : Edges 14 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10), (12,0), (13,0)]

theorem boundg80 : Universal (edge g80) 16 :=
  combine_pieces g80 g54 g19 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg54) (by exact @boundg19) (by decide) (by decide)

def g70p1 : Rule (edge g70) :=
  labelled_rule g70 g80 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg80) (by exact @boundg1) (by decide) (by decide)

def g81 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11), (13,0), (14,0)]

noncomputable def middle15grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g81) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g81) middle15grade 26 10 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (13,0,false,0), (14,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g81) (edge g1) middle15grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g82 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,11), (12,0), (13,0)]

theorem boundg82 : Universal (edge g82) 14 :=
  combine_pieces g82 g77 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg77) (by exact @boundg5) (by decide) (by decide)

def g81p7 : Rule (edge g81) :=
  labelled_rule g81 g2 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg2) (by exact @boundg82) (by decide) (by decide)

def g83 : Edges 13 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (5,9), (11,0), (12,0)]

theorem boundg83 : Universal (edge g83) 16 :=
  combine_pieces g83 g54 g24 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg54) (by exact @boundg24) (by decide) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g83 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 1 (by exact @boundg83) (by exact @boundg1) (by decide) (by decide)

def g84 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10), (12,0), (13,0)]

noncomputable def middle16grade : Fin 14 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g84) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g84) middle16grade 22 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (12,0,false,0), (11,5,true,0), (13,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g84) (edge g1) middle16grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g85 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,10), (11,0), (12,0)]

def g86 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0), (8,0)]

def g87 : Edges 6 := [(0,3), (1,0), (1,2), (4,5)]

theorem boundg87 : Universal (edge g87) 6 :=
  LeafCertificates.relabel g87 PortPilot.g82 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g86p0 : Rule (edge g86) :=
  labelled_rule g86 g47 g87 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg47) (by exact @boundg87) (by decide) (by decide)

def g88 : Edges 8 := [(0,1), (0,4), (1,3), (4,5), (6,0), (7,0)]

theorem boundg88 : Universal (edge g88) 9 :=
  combine_pieces g88 g46 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg46) (by exact @boundg1) (by decide) (by decide)

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g2 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg2) (by exact @boundg88) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 12 :=
  by_window ([g86p0, g86p2] : List (Rule (edge g86))).get 12 0 6 (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 13 :=
  combine_pieces g85 g86 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg86) (by exact @boundg5) (by decide) (by decide)

def g84p6 : Rule (edge g84) :=
  labelled_rule g84 g2 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg2) (by exact @boundg85) (by decide) (by decide)

def g89 : Edges 12 := [(0,1), (1,4), (2,1), (2,3), (5,6), (5,7), (5,8), (5,9), (10,0), (11,0)]

theorem boundg89 : Universal (edge g89) 13 :=
  combine_pieces g89 g8 g66 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg8) (by exact @boundg66) (by decide) (by decide)

def g84p5 : Rule (edge g84) :=
  labelled_rule g84 g89 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11]).get
    13 1 (by exact @boundg89) (by exact @boundg1) (by decide) (by decide)

def g90 : Edges 11 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (5,9)]

def g91 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5)]

theorem boundg91 : Universal (edge g91) 12 :=
  LeafCertificates.relabel g91 PortBatch.g507 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg507) (by decide)

theorem boundg90 : Universal (edge g90) 12 :=
  combine_pieces g90 g91 g67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg91) (by exact @boundg67) (by decide) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g47 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 12 (by exact @boundg47) (by exact @boundg90) (by decide) (by decide)

def g92 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (5,9), (11,0), (12,0)]

def g93 : Edges 13 := [(0,11), (0,12), (1,0), (1,2), (3,1), (4,0), (4,5), (6,5), (7,5), (8,5), (9,5), (10,4)]

noncomputable def middle17grade : Fin 13 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g93) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g93) middle17grade 20 8 11 {0}
    [(1,0,false,0), (4,0,false,0), (2,1,true,0), (5,4,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (3,1,false,0), (10,4,false,0), (11,0,true,0), (12,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g93) (edge g1) middle17grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g94 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (4,9), (10,0), (11,0)]

def g95 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0), (7,0)]

def g96 : Edges 5 := [(0,2), (1,0), (3,4)]

theorem boundg96 : Universal (edge g96) 5 :=
  LeafCertificates.relabel g96 PortPilot.g21 ([1, 3, 2, 4, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g95p0 : Rule (edge g95) :=
  labelled_rule g95 g47 g96 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg47) (by exact @boundg96) (by decide) (by decide)

def g95p6 : Rule (edge g95) :=
  labelled_rule g95 g2 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 8 (by exact @boundg2) (by exact @boundg34) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 10 :=
  by_window ([g95p0, g95p6] : List (Rule (edge g95))).get 10 0 5 (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 12 :=
  combine_pieces g94 g95 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg95) (by exact @boundg5) (by decide) (by decide)

def g92p5 : Rule (edge g92) :=
  labelled_rule g92 g2 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg2) (by exact @boundg94) (by decide) (by decide)

def g97 : Edges 11 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (4,8), (9,0), (10,0)]

def g98 : Edges 6 := [(0,1), (1,3), (2,1), (4,0), (5,0)]

theorem boundg98 : Universal (edge g98) 7 :=
  LeafCertificates.relabel g98 PortBatch.g333 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg333) (by decide)

theorem boundg97 : Universal (edge g97) 12 :=
  combine_pieces g97 g8 g98 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    8 7 (by exact @boundg8) (by exact @boundg98) (by decide) (by decide)

def g92p4 : Rule (edge g92) :=
  labelled_rule g92 g97 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg97) (by exact @boundg1) (by decide) (by decide)

def g99 : Edges 12 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (4,8), (10,0), (11,0)]

def g100 : Edges 12 := [(0,10), (0,11), (1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,4), (8,4), (9,3)]

noncomputable def middle18grade : Fin 12 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g100) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g100) middle18grade 18 7 9 {0}
    [(1,0,false,0), (3,0,false,0), (2,1,true,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (10,0,true,0), (9,3,false,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g100) (edge g1) middle18grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g101 : Edges 10 := [(0,1), (2,1), (3,4), (3,5), (3,6), (3,7), (8,0), (9,0)]

def g102 : Edges 5 := [(0,1), (2,1), (3,0), (4,0)]

theorem boundg102 : Universal (edge g102) 5 :=
  LeafCertificates.relabel g102 PortBatch.g358 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg101 : Universal (edge g101) 10 :=
  combine_pieces g101 g8 g102 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    8 5 (by exact @boundg8) (by exact @boundg102) (by decide) (by decide)

def g99p3 : Rule (edge g99) :=
  labelled_rule g99 g101 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg101) (by exact @boundg1) (by decide) (by decide)

def g103 : Edges 11 := [(0,1), (0,3), (2,1), (3,8), (9,0), (10,0)]

def g104 : Edges 7 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0)]

def g105 : Edges 4 := [(1,0), (2,3)]

theorem boundg105 : Universal (edge g105) 4 :=
  LeafCertificates.relabel g105 g48 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g47 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg47) (by exact @boundg105) (by decide) (by decide)

def g104p2 : Rule (edge g104) :=
  labelled_rule g104 g2 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg2) (by exact @boundg52) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 9 :=
  by_window ([g104p0, g104p2] : List (Rule (edge g104))).get 9 0 4 (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 11 :=
  combine_pieces g103 g104 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg104) (by exact @boundg5) (by decide) (by decide)

def g99p4 : Rule (edge g99) :=
  labelled_rule g99 g2 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg103) (by decide) (by decide)

def g106 : Edges 11 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (3,7), (9,0), (10,0)]

theorem boundg106 : Universal (edge g106) 16 :=
  combine_pieces g106 g54 g1 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @boundg54) (by exact @boundg1) (by decide) (by decide)

def g99p1 : Rule (edge g99) :=
  labelled_rule g99 g106 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg106) (by exact @boundg2) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 18 :=
  ScoreSeed.by_scores ([g99p3, g99p4, g99p1] : List (Rule (edge g99))).get 18 8 10 (by decide) (PortOrder.turn_middle (D:=edge g99) (E:=edge g100) (by decide) middle18 (by decide))

def g92p3 : Rule (edge g92) :=
  labelled_rule g92 g99 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg99) (by exact @boundg2) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 20 :=
  ScoreSeed.by_scores ([g92p5, g92p4, g92p3] : List (Rule (edge g92))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g92) (E:=edge g93) (by decide) middle17 (by decide))

def g84p3 : Rule (edge g84) :=
  labelled_rule g84 g92 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg92) (by exact @boundg2) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 22 :=
  ScoreSeed.by_scores ([g84p6, g84p5, g84p0, g84p3] : List (Rule (edge g84))).get 22 9 11 (by decide) middle16

def g81p3 : Rule (edge g81) :=
  labelled_rule g81 g84 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg84) (by exact @boundg2) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 26 :=
  ScoreSeed.by_scores ([g81p7, g81p1, g81p3] : List (Rule (edge g81))).get 26 10 13 (by decide) middle15

def g70p3 : Rule (edge g70) :=
  labelled_rule g70 g81 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 0 (by exact @boundg81) (by exact @boundg2) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 27 :=
  ScoreSeed.by_scores ([g70p8, g70p1, g70p3] : List (Rule (edge g70))).get 27 11 15 (by decide) (PortOrder.turn_middle (D:=edge g70) (E:=edge g71) (by decide) middle13 (by decide))

def g41p3 : Rule (edge g41) :=
  labelled_rule g41 g70 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    27 0 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

theorem fixed6r1t0e0 : Universal (edge g41) 31 :=
  ScoreSeed.by_scores ([g41p2, g41p1, g41p3] : List (Rule (edge g41))).get 31 13 17 (by decide) middle7

theorem corner6r1t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 1 0) 31 :=
  ForestBudget.transport (E:=edge g41) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed6r1t0e0)

def g107 : Edges 18 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13), (15,0), (16,0), (17,0)]

noncomputable def middle19grade : Fin 18 → ℕ := ([0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g107) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g107) middle19grade 33 14 18 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (15,0,false,0), (16,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (17,0,false,0), (14,8,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g107) (edge g1) middle19grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g108 : Edges 16 := [(0,6), (1,2), (1,3), (1,4), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11), (13,0), (14,0), (15,0)]

def g109 : Edges 11 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,0), (9,0), (10,0)]

noncomputable def middle20grade : Fin 11 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g109) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g109) middle20grade 18 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (9,0,false,0), (10,0,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g109) (edge g1) middle20grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g110 : Edges 10 := [(0,1), (1,6), (7,0), (8,0), (9,0)]

def g111 : Edges 6 := [(0,1), (1,2), (3,0), (4,0), (5,0)]

theorem boundg111 : Universal (edge g111) 8 :=
  LeafCertificates.relabel g111 PortBatch.g119 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg110 : Universal (edge g110) 10 :=
  combine_pieces g110 g111 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg111) (by exact @boundg5) (by decide) (by decide)

def g109p2 : Rule (edge g109) :=
  labelled_rule g109 g2 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg2) (by exact @boundg110) (by decide) (by decide)

def g112 : Edges 9 := [(1,2), (1,3), (1,4), (1,5), (6,0), (7,0), (8,0)]

def g113 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg113 : Universal (edge g113) 6 :=
  LeafCertificates.relabel g113 g19 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

theorem boundg112 : Universal (edge g112) 11 :=
  combine_pieces g112 g8 g113 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg8) (by exact @boundg113) (by decide) (by decide)

def g109p1 : Rule (edge g109) :=
  labelled_rule g109 g112 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @boundg112) (by exact @boundg1) (by decide) (by decide)

def g114 : Edges 10 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0), (8,0), (9,0)]

noncomputable def middle21grade : Fin 10 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g114) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g114) middle21grade 16 6 8 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,0,false,0), (9,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g114) (edge g1) middle21grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g115 : Edges 9 := [(0,1), (1,5), (6,0), (7,0), (8,0)]

theorem boundg115 : Universal (edge g115) 9 :=
  combine_pieces g115 g111 g60 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg111) (by exact @boundg60) (by decide) (by decide)

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g2 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg2) (by exact @boundg115) (by decide) (by decide)

def g116 : Edges 8 := [(1,2), (1,3), (1,4), (5,0), (6,0), (7,0)]

theorem boundg116 : Universal (edge g116) 10 :=
  combine_pieces g116 g113 g19 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg113) (by exact @boundg19) (by decide) (by decide)

def g114p1 : Rule (edge g114) :=
  labelled_rule g114 g116 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg116) (by exact @boundg1) (by decide) (by decide)

def g117 : Edges 9 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0), (7,0), (8,0)]

noncomputable def middle22grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g117) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g117) middle22grade 13 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,false,0), (3,2,true,0), (4,2,true,0), (7,0,false,0), (8,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g117) (edge g1) middle22grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g118 : Edges 8 := [(0,1), (1,4), (5,0), (6,0), (7,0)]

theorem boundg118 : Universal (edge g118) 8 :=
  combine_pieces g118 g111 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg111) (by exact @boundg47) (by decide) (by decide)

def g117p2 : Rule (edge g117) :=
  labelled_rule g117 g2 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg118) (by decide) (by decide)

def g119 : Edges 7 := [(1,2), (1,3), (4,0), (5,0), (6,0)]

theorem boundg119 : Universal (edge g119) 8 :=
  LeafCertificates.relabel g119 g61 ([1, 0, 5, 6, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg61) (by decide)

def g117p1 : Rule (edge g117) :=
  labelled_rule g117 g119 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg119) (by exact @boundg1) (by decide) (by decide)

def g120 : Edges 5 := [(0,4), (1,0), (1,2), (1,3)]

theorem boundg120 : Universal (edge g120) 7 :=
  LeafCertificates.relabel g120 PortPilot.g64 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g117p0 : Rule (edge g117) :=
  labelled_rule g117 g60 g120 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    3 7 (by exact @boundg60) (by exact @boundg120) (by decide) (by decide)

def g121 : Edges 8 := [(0,1), (1,4), (2,1), (2,3), (5,0), (6,0), (7,0)]

def g121p0 : Rule (edge g121) :=
  labelled_rule g121 g60 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg60) (by exact @boundg67) (by decide) (by decide)

def g122 : Edges 6 := [(1,2), (3,0), (4,0), (5,0)]

theorem boundg122 : Universal (edge g122) 6 :=
  LeafCertificates.relabel g122 PortPilot.g39 ([1, 0, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g121p1 : Rule (edge g121) :=
  labelled_rule g121 g122 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg122) (by exact @boundg1) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 10 :=
  by_window ([g121p0, g121p1] : List (Rule (edge g121))).get 10 3 1 (by decide) (by decide)

def g117p3 : Rule (edge g117) :=
  labelled_rule g117 g121 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg121) (by exact @boundg2) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 13 :=
  ScoreSeed.by_scores ([g117p2, g117p1, g117p0, g117p3] : List (Rule (edge g117))).get 13 5 6 (by decide) middle22

def g114p3 : Rule (edge g114) :=
  labelled_rule g114 g117 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg117) (by exact @boundg2) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 16 :=
  ScoreSeed.by_scores ([g114p2, g114p1, g114p3] : List (Rule (edge g114))).get 16 6 8 (by decide) middle21

def g109p3 : Rule (edge g109) :=
  labelled_rule g109 g114 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 0 (by exact @boundg114) (by exact @boundg2) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 18 :=
  ScoreSeed.by_scores ([g109p2, g109p1, g109p3] : List (Rule (edge g109))).get 18 7 9 (by decide) middle20

theorem boundg108 : Universal (edge g108) 19 :=
  combine_pieces g108 g109 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 8 (by exact @boundg109) (by exact @boundg8) (by decide) (by decide)

def g107p1 : Rule (edge g107) :=
  labelled_rule g107 g108 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 1 (by exact @boundg108) (by exact @boundg1) (by decide) (by decide)

def g123 : Edges 17 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12), (14,0), (15,0), (16,0)]

def g124 : Edges 13 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (4,8), (10,0), (11,0), (12,0)]

def g125 : Edges 13 := [(0,10), (0,11), (0,12), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,4), (9,3)]

noncomputable def middle23grade : Fin 13 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g125) 20 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g125) middle23grade 20 8 12 {0}
    [(1,0,false,0), (3,0,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0), (2,1,false,0), (9,3,false,0), (10,0,true,0), (11,0,true,0), (12,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g125) (edge g1) middle23grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g126 : Edges 12 := [(0,1), (0,3), (1,2), (3,8), (9,0), (10,0), (11,0)]

def g127 : Edges 8 := [(0,1), (0,3), (1,2), (3,4), (5,0), (6,0), (7,0)]

def g128 : Edges 8 := [(0,5), (0,6), (0,7), (1,0), (2,1), (3,0), (4,3)]

noncomputable def middle24grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g128) 11 2 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g128) middle24grade 11 2 7 {0}
    [(1,0,false,0), (3,0,false,0), (2,1,false,0), (4,3,false,0), (5,0,true,0), (6,0,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g128) (edge g1) middle24grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g127p1 : Rule (edge g127) :=
  labelled_rule g127 g111 g1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg111) (by exact @boundg1) (by decide) (by decide)

def g127p5 : Rule (edge g127) :=
  labelled_rule g127 g2 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg2) (by exact @boundg46) (by decide) (by decide)

def g129 : Edges 7 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0)]

theorem boundg129 : Universal (edge g129) 9 :=
  LeafCertificates.relabel g129 PortBatch.g114 ([1, 2, 0, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

def g127p2 : Rule (edge g127) :=
  labelled_rule g127 g129 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg129) (by exact @boundg2) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 11 :=
  ScoreSeed.by_scores ([g127p1, g127p5, g127p2] : List (Rule (edge g127))).get 11 3 8 (by decide) (PortOrder.turn_middle (D:=edge g127) (E:=edge g128) (by decide) middle24 (by decide))

theorem boundg126 : Universal (edge g126) 12 :=
  combine_pieces g126 g127 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg127) (by exact @boundg5) (by decide) (by decide)

def g124p4 : Rule (edge g124) :=
  labelled_rule g124 g2 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg2) (by exact @boundg126) (by decide) (by decide)

def g130 : Edges 11 := [(0,1), (1,2), (3,4), (3,5), (3,6), (3,7), (8,0), (9,0), (10,0)]

theorem boundg130 : Universal (edge g130) 13 :=
  LeafCertificates.relabel g130 PortBatch.g872 ([1, 0, 5, 6, 7, 8, 9, 10, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg872) (by decide)

def g124p3 : Rule (edge g124) :=
  labelled_rule g124 g130 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9, .inl 10]).get
    13 1 (by exact @boundg130) (by exact @boundg1) (by decide) (by decide)

def g131 : Edges 12 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (3,7), (9,0), (10,0), (11,0)]

noncomputable def middle25grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle25 : PortOrder.Middle (edge g131) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g131) middle25grade 19 7 10 {2}
    [(0,2,false,0), (3,2,false,0), (1,0,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (9,0,false,0), (10,0,false,0), (11,0,false,0), (8,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g131) (edge g1) middle25grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g132 : Edges 11 := [(0,1), (0,2), (2,7), (8,0), (9,0), (10,0)]

theorem boundg132 : Universal (edge g132) 11 :=
  combine_pieces g132 g129 g5 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg129) (by exact @boundg5) (by decide) (by decide)

def g131p3 : Rule (edge g131) :=
  labelled_rule g131 g2 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg132) (by decide) (by decide)

def g133 : Edges 10 := [(0,1), (2,3), (2,4), (2,5), (2,6), (7,0), (8,0), (9,0)]

theorem boundg133 : Universal (edge g133) 12 :=
  LeafCertificates.relabel g133 PortBatch.g878 ([1, 0, 5, 6, 7, 8, 9, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg878) (by decide)

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g133 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @boundg133) (by exact @boundg1) (by decide) (by decide)

def g131p1 : Rule (edge g131) :=
  labelled_rule g131 g109 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 0 (by exact @boundg109) (by exact @boundg2) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 19 :=
  ScoreSeed.by_scores ([g131p3, g131p2, g131p1] : List (Rule (edge g131))).get 19 7 10 (by decide) middle25

def g124p2 : Rule (edge g124) :=
  labelled_rule g124 g131 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 0 (by exact @boundg131) (by exact @boundg2) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 20 :=
  ScoreSeed.by_scores ([g124p4, g124p3, g124p2] : List (Rule (edge g124))).get 20 7 11 (by decide) (PortOrder.turn_middle (D:=edge g124) (E:=edge g125) (by decide) middle23 (by decide))

theorem boundg123 : Universal (edge g123) 20 :=
  combine_pieces g123 g124 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 4 (by exact @boundg124) (by exact @boundg5) (by decide) (by decide)

def g107p2 : Rule (edge g107) :=
  labelled_rule g107 g2 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg2) (by exact @boundg123) (by decide) (by decide)

def g134 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12)]

theorem boundg134 : Universal (edge g134) 19 :=
  combine_pieces g134 g91 g91 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 12 (by exact @boundg91) (by exact @boundg91) (by decide) (by decide)

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g60 g134 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    3 19 (by exact @boundg60) (by exact @boundg134) (by decide) (by decide)

def g135 : Edges 17 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12), (14,0), (15,0), (16,0)]

def g136 : Edges 17 := [(0,14), (0,15), (0,16), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8), (13,7)]

noncomputable def middle26grade : Fin 17 → ℕ := ([14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle26 : PortOrder.Middle (edge g136) 29 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g136) middle26grade 29 12 17 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (6,1,false,0), (13,7,false,0), (14,0,true,0), (15,0,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g136) (edge g1) middle26grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 17 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g137 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,12), (13,0), (14,0), (15,0)]

def g138 : Edges 12 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0), (10,0), (11,0)]

noncomputable def middle27grade : Fin 12 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle27 : PortOrder.Middle (edge g138) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g138) middle27grade 18 6 9 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,0,false,0), (10,0,false,0), (11,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g138) (edge g1) middle27grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g139 : Edges 11 := [(0,1), (0,6), (1,5), (6,7), (8,0), (9,0), (10,0)]

theorem boundg139 : Universal (edge g139) 11 :=
  combine_pieces g139 g127 g60 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg127) (by exact @boundg60) (by decide) (by decide)

def g138p2 : Rule (edge g138) :=
  labelled_rule g138 g2 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg139) (by decide) (by decide)

def g140 : Edges 10 := [(0,5), (1,2), (1,3), (1,4), (5,6), (7,0), (8,0), (9,0)]

theorem boundg140 : Universal (edge g140) 12 :=
  combine_pieces g140 g111 g19 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg111) (by exact @boundg19) (by decide) (by decide)

def g138p1 : Rule (edge g138) :=
  labelled_rule g138 g140 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @boundg140) (by exact @boundg1) (by decide) (by decide)

def g141 : Edges 8 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,7)]

def g142 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (1,4)]

def g143 : Edges 2 := [(0,1)]

def g144 : Edges 5 := [(0,4)]

theorem boundg144 : Universal (edge g144) 5 :=
  LeafCertificates.relabel g144 PortPilot.g4 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg4) (by decide)

def g142p1 : Rule (edge g142) :=
  labelled_rule g142 g2 g144 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg2) (by exact @boundg144) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 10 :=
  by_window ([g142p1] : List (Rule (edge g142))).get 10 0 5 (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 2 :=
  LeafCertificates.relabel g143 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg141 : Universal (edge g141) 10 :=
  combine_pieces g141 g142 g143 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    10 2 (by exact @boundg142) (by exact @boundg143) (by decide) (by decide)

def g138p0 : Rule (edge g138) :=
  labelled_rule g138 g60 g141 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @boundg60) (by exact @boundg141) (by decide) (by decide)

def g145 : Edges 11 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0), (9,0), (10,0)]

def g145p0 : Rule (edge g145) :=
  labelled_rule g145 g60 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    3 7 (by exact @boundg60) (by exact @boundg78) (by decide) (by decide)

def g146 : Edges 10 := [(0,1), (0,5), (1,4), (5,6), (7,0), (8,0), (9,0)]

theorem boundg146 : Universal (edge g146) 11 :=
  combine_pieces g146 g127 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg127) (by exact @boundg47) (by decide) (by decide)

def g145p2 : Rule (edge g145) :=
  labelled_rule g145 g2 g146 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg146) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 14 :=
  by_window ([g145p0, g145p2] : List (Rule (edge g145))).get 14 0 7 (by decide) (by decide)

def g138p3 : Rule (edge g138) :=
  labelled_rule g138 g145 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg145) (by exact @boundg2) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 18 :=
  ScoreSeed.by_scores ([g138p2, g138p1, g138p0, g138p3] : List (Rule (edge g138))).get 18 6 9 (by decide) middle27

theorem boundg137 : Universal (edge g137) 18 :=
  combine_pieces g137 g138 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @boundg138) (by exact @boundg5) (by decide) (by decide)

def g135p8 : Rule (edge g135) :=
  labelled_rule g135 g2 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg2) (by exact @boundg137) (by decide) (by decide)

def g147 : Edges 15 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10), (12,0), (13,0), (14,0)]

theorem boundg147 : Universal (edge g147) 18 :=
  combine_pieces g147 g109 g19 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg109) (by exact @boundg19) (by decide) (by decide)

def g135p1 : Rule (edge g135) :=
  labelled_rule g135 g147 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 1 (by exact @boundg147) (by exact @boundg1) (by decide) (by decide)

def g148 : Edges 13 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11)]

theorem boundg148 : Universal (edge g148) 17 :=
  combine_pieces g148 g91 g142 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 10 (by exact @boundg91) (by exact @boundg142) (by decide) (by decide)

def g135p0 : Rule (edge g135) :=
  labelled_rule g135 g60 g148 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    3 17 (by exact @boundg60) (by exact @boundg148) (by decide) (by decide)

def g149 : Edges 16 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11), (13,0), (14,0), (15,0)]

noncomputable def middle28grade : Fin 16 → ℕ := ([13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle28 : PortOrder.Middle (edge g149) 27 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g149) middle28grade 27 10 13 {0}
    [(1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0), (5,1,true,0), (12,6,true,0), (13,0,false,0), (14,0,false,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g149) (edge g1) middle28grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g150 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,11), (12,0), (13,0), (14,0)]

theorem boundg150 : Universal (edge g150) 15 :=
  combine_pieces g150 g145 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg145) (by exact @boundg5) (by decide) (by decide)

def g149p7 : Rule (edge g149) :=
  labelled_rule g149 g2 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg2) (by exact @boundg150) (by decide) (by decide)

def g151 : Edges 14 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,7), (6,8), (6,9), (6,10), (11,0), (12,0), (13,0)]

theorem boundg151 : Universal (edge g151) 17 :=
  combine_pieces g151 g117 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8]).get
    13 8 (by exact @boundg117) (by exact @boundg8) (by decide) (by decide)

def g149p6 : Rule (edge g149) :=
  labelled_rule g149 g151 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11, .inl 12, .inl 13]).get
    17 1 (by exact @boundg151) (by exact @boundg1) (by decide) (by decide)

def g152 : Edges 12 := [(0,4), (1,0), (1,2), (1,3), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10)]

theorem boundg152 : Universal (edge g152) 14 :=
  combine_pieces g152 g91 g120 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 7 (by exact @boundg91) (by exact @boundg120) (by decide) (by decide)

def g149p0 : Rule (edge g149) :=
  labelled_rule g149 g60 g152 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    3 14 (by exact @boundg60) (by exact @boundg152) (by decide) (by decide)

def g153 : Edges 15 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10), (12,0), (13,0), (14,0)]

def g154 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,10), (11,0), (12,0), (13,0)]

def g155 : Edges 10 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0), (8,0), (9,0)]

def g155p0 : Rule (edge g155) :=
  labelled_rule g155 g60 g87 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg60) (by exact @boundg87) (by decide) (by decide)

def g156 : Edges 9 := [(0,1), (0,4), (1,3), (4,5), (6,0), (7,0), (8,0)]

theorem boundg156 : Universal (edge g156) 11 :=
  combine_pieces g156 g127 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg127) (by exact @boundg1) (by decide) (by decide)

def g155p2 : Rule (edge g155) :=
  labelled_rule g155 g2 g156 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg2) (by exact @boundg156) (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 14 :=
  by_window ([g155p0, g155p2] : List (Rule (edge g155))).get 14 0 6 (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 14 :=
  combine_pieces g154 g155 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg155) (by exact @boundg5) (by decide) (by decide)

def g153p6 : Rule (edge g153) :=
  labelled_rule g153 g2 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg2) (by exact @boundg154) (by decide) (by decide)

def g153p0 : Rule (edge g153) :=
  labelled_rule g153 g60 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    3 12 (by exact @boundg60) (by exact @boundg90) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 24 :=
  by_window ([g153p6, g153p0] : List (Rule (edge g153))).get 24 0 12 (by decide) (by decide)

def g149p3 : Rule (edge g149) :=
  labelled_rule g149 g153 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg153) (by exact @boundg2) (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 27 :=
  ScoreSeed.by_scores ([g149p7, g149p6, g149p0, g149p3] : List (Rule (edge g149))).get 27 10 13 (by decide) middle28

def g135p3 : Rule (edge g135) :=
  labelled_rule g135 g149 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    27 0 (by exact @boundg149) (by exact @boundg2) (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 29 :=
  ScoreSeed.by_scores ([g135p8, g135p1, g135p0, g135p3] : List (Rule (edge g135))).get 29 11 16 (by decide) (PortOrder.turn_middle (D:=edge g135) (E:=edge g136) (by decide) middle26 (by decide))

def g107p3 : Rule (edge g107) :=
  labelled_rule g107 g135 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    29 0 (by exact @boundg135) (by exact @boundg2) (by decide) (by decide)

theorem fixed6r2t0e0 : Universal (edge g107) 33 :=
  ScoreSeed.by_scores ([g107p1, g107p2, g107p0, g107p3] : List (Rule (edge g107))).get 33 14 18 (by decide) middle19

theorem corner6r2t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 2 0) 33 :=
  ForestBudget.transport (E:=edge g107) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get),by decide⟩ (by decide) (by exact @fixed6r2t0e0)

def g157 : Edges 17 := [(0,1), (0,8), (0,16), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13), (15,0)]

noncomputable def middle29grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle29 : PortOrder.Middle (edge g157) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g157) middle29grade 31 13 17 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (8,0,true,0), (16,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (7,1,true,0), (14,8,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g157) (edge g1) middle29grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g158 : Edges 16 := [(0,1), (0,7), (0,15), (1,6), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12), (14,0)]

def g159 : Edges 12 := [(0,1), (0,3), (0,11), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (4,8), (10,0)]

noncomputable def middle30grade : Fin 12 → ℕ := ([0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle30 : PortOrder.Middle (edge g159) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g159) middle30grade 18 8 10 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (11,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (8,4,true,0), (2,1,true,0), (10,0,false,0), (9,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g159) (edge g1) middle30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g160 : Edges 10 := [(0,1), (0,9), (1,2), (3,4), (3,5), (3,6), (3,7), (8,0)]

def g161 : Edges 5 := [(0,1), (0,4), (1,2), (3,0)]

theorem boundg161 : Universal (edge g161) 5 :=
  LeafCertificates.relabel g161 g32 ([1, 0, 4, 3, 2]).get true (by decide) (by decide) (by exact @boundg32) (by decide)

theorem boundg160 : Universal (edge g160) 10 :=
  combine_pieces g160 g8 g161 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    8 5 (by exact @boundg8) (by exact @boundg161) (by decide) (by decide)

def g159p3 : Rule (edge g159) :=
  labelled_rule g159 g160 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg160) (by exact @boundg1) (by decide) (by decide)

def g162 : Edges 11 := [(0,1), (0,3), (0,10), (1,2), (3,8), (9,0)]

def g163 : Edges 7 := [(0,1), (0,3), (0,6), (1,2), (3,4), (5,0)]

noncomputable def middle31grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle31 : PortOrder.Middle (edge g163) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g163) middle31grade 9 4 4 {0}
    [(1,0,true,0), (3,0,true,0), (6,0,true,0), (2,1,true,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g163) (edge g1) middle31grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g164 : Edges 5 := [(0,1), (2,3)]

theorem boundg164 : Universal (edge g164) 5 :=
  LeafCertificates.relabel g164 PortBatch.g925 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg925) (by decide)

def g163p0 : Rule (edge g163) :=
  labelled_rule g163 g1 g164 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg1) (by exact @boundg164) (by decide) (by decide)

def g163p1 : Rule (edge g163) :=
  labelled_rule g163 g161 g1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg161) (by exact @boundg1) (by decide) (by decide)

def g165 : Edges 6 := [(0,1), (0,2), (0,5), (2,3), (4,0)]

theorem boundg165 : Universal (edge g165) 8 :=
  LeafCertificates.relabel g165 PortPilot.g62 ([1, 2, 0, 5, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

def g163p2 : Rule (edge g163) :=
  labelled_rule g163 g165 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg165) (by exact @boundg2) (by decide) (by decide)

def g166 : Edges 6 := [(0,1), (0,3), (0,5), (1,2), (3,4)]

def g167 : Edges 4 := [(0,1), (0,3), (1,2)]

theorem boundg167 : Universal (edge g167) 4 :=
  LeafCertificates.relabel g167 g67 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @boundg67) (by decide)

def g166p1 : Rule (edge g166) :=
  labelled_rule g166 g167 g1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg167) (by exact @boundg1) (by decide) (by decide)

def g168 : Edges 5 := [(0,1), (0,2), (0,4), (2,3)]

theorem boundg168 : Universal (edge g168) 7 :=
  LeafCertificates.relabel g168 g120 ([1, 2, 0, 4, 3]).get false (by decide) (by decide) (by exact @boundg120) (by decide)

def g166p2 : Rule (edge g166) :=
  labelled_rule g166 g168 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    7 0 (by exact @boundg168) (by exact @boundg2) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 8 :=
  by_window ([g166p1, g166p2] : List (Rule (edge g166))).get 8 4 0 (by decide) (by decide)

def g163p5 : Rule (edge g163) :=
  labelled_rule g163 g2 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 8 (by exact @boundg2) (by exact @boundg166) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 9 :=
  ScoreSeed.by_scores ([g163p0, g163p1, g163p2, g163p5] : List (Rule (edge g163))).get 9 4 4 (by decide) middle31

theorem boundg162 : Universal (edge g162) 11 :=
  combine_pieces g162 g163 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg163) (by exact @boundg5) (by decide) (by decide)

def g159p4 : Rule (edge g159) :=
  labelled_rule g159 g2 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg2) (by exact @boundg162) (by decide) (by decide)

def g169 : Edges 11 := [(0,1), (0,2), (0,10), (2,8), (3,2), (3,4), (3,5), (3,6), (3,7), (9,0)]

noncomputable def middle32grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle32 : PortOrder.Middle (edge g169) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g169) middle32grade 17 7 9 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (10,0,true,0), (7,3,true,0), (8,2,true,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g169) (edge g1) middle32grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g170 : Edges 10 := [(0,1), (0,2), (0,9), (2,7), (8,0)]

theorem boundg170 : Universal (edge g170) 10 :=
  combine_pieces g170 g165 g5 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg165) (by exact @boundg5) (by decide) (by decide)

def g169p3 : Rule (edge g169) :=
  labelled_rule g169 g2 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg2) (by exact @boundg170) (by decide) (by decide)

def g171 : Edges 9 := [(0,1), (0,8), (2,3), (2,4), (2,5), (2,6), (7,0)]

def g172 : Edges 4 := [(0,1), (0,3), (2,0)]

theorem boundg172 : Universal (edge g172) 5 :=
  LeafCertificates.relabel g172 PortPilot.g16 ([0, 1, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg171 : Universal (edge g171) 10 :=
  combine_pieces g171 g8 g172 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    8 5 (by exact @boundg8) (by exact @boundg172) (by decide) (by decide)

def g169p2 : Rule (edge g169) :=
  labelled_rule g169 g171 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    10 1 (by exact @boundg171) (by exact @boundg1) (by decide) (by decide)

def g173 : Edges 10 := [(0,1), (0,9), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,0)]

theorem boundg173 : Universal (edge g173) 15 :=
  LeafCertificates.relabel g173 g12 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 1]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

def g169p1 : Rule (edge g169) :=
  labelled_rule g169 g173 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg173) (by exact @boundg2) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 17 :=
  ScoreSeed.by_scores ([g169p3, g169p2, g169p1] : List (Rule (edge g169))).get 17 7 9 (by decide) middle32

def g159p2 : Rule (edge g159) :=
  labelled_rule g159 g169 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 0 (by exact @boundg169) (by exact @boundg2) (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 18 :=
  ScoreSeed.by_scores ([g159p3, g159p4, g159p2] : List (Rule (edge g159))).get 18 8 10 (by decide) middle30

theorem boundg158 : Universal (edge g158) 18 :=
  combine_pieces g158 g159 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @boundg159) (by exact @boundg5) (by decide) (by decide)

def g157p2 : Rule (edge g157) :=
  labelled_rule g157 g2 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg2) (by exact @boundg158) (by decide) (by decide)

def g174 : Edges 15 := [(0,6), (0,14), (1,2), (1,3), (1,4), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11), (13,0)]

theorem boundg174 : Universal (edge g174) 18 :=
  LeafCertificates.relabel g174 PortBatch.g536 ([0, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 7, 13, 14]).get true (by decide) (by decide) (by exact @PortBatch.boundg536) (by decide)

def g157p1 : Rule (edge g157) :=
  labelled_rule g157 g174 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 1 (by exact @boundg174) (by exact @boundg1) (by decide) (by decide)

def g175 : Edges 16 := [(0,1), (0,7), (0,15), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12), (14,0)]

noncomputable def middle33grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle33 : PortOrder.Middle (edge g175) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g175) middle33grade 28 12 15 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (0,7,false,0), (1,0,true,0), (15,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (14,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g175) (edge g1) middle33grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g176 : Edges 15 := [(0,1), (0,7), (0,14), (1,6), (2,1), (2,3), (2,4), (2,5), (7,12), (13,0)]

def g177 : Edges 11 := [(0,1), (0,7), (0,10), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0)]

noncomputable def middle34grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle34 : PortOrder.Middle (edge g177) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g177) middle34grade 16 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (10,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g177) (edge g1) middle34grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g178 : Edges 9 := [(0,5), (0,8), (1,2), (1,3), (1,4), (5,6), (7,0)]

theorem boundg178 : Universal (edge g178) 9 :=
  combine_pieces g178 g19 g161 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg19) (by exact @boundg161) (by decide) (by decide)

def g177p1 : Rule (edge g177) :=
  labelled_rule g177 g178 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg178) (by exact @boundg1) (by decide) (by decide)

def g179 : Edges 10 := [(0,1), (0,6), (0,9), (1,5), (6,7), (8,0)]

theorem boundg179 : Universal (edge g179) 10 :=
  combine_pieces g179 g163 g60 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg163) (by exact @boundg60) (by decide) (by decide)

def g177p2 : Rule (edge g177) :=
  labelled_rule g177 g2 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg2) (by exact @boundg179) (by decide) (by decide)

def g180 : Edges 10 := [(0,1), (0,6), (0,9), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0)]

noncomputable def middle35grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle35 : PortOrder.Middle (edge g180) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g180) middle35grade 14 6 7 {0}
    [(1,0,true,0), (6,0,true,0), (9,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (5,1,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g180) (edge g1) middle35grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g181 : Edges 8 := [(0,4), (1,0), (1,2), (1,3), (5,6)]

def g182 : Edges 3 := [(0,1)]

theorem boundg182 : Universal (edge g182) 3 :=
  LeafCertificates.relabel g182 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg181 : Universal (edge g181) 8 :=
  combine_pieces g181 g120 g182 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    7 3 (by exact @boundg120) (by exact @boundg182) (by decide) (by decide)

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g1 g181 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg1) (by exact @boundg181) (by decide) (by decide)

def g183 : Edges 8 := [(0,4), (0,7), (1,2), (1,3), (4,5), (6,0)]

theorem boundg183 : Universal (edge g183) 8 :=
  combine_pieces g183 g24 g161 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg24) (by exact @boundg161) (by decide) (by decide)

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g183 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg183) (by exact @boundg1) (by decide) (by decide)

def g184 : Edges 9 := [(0,1), (0,5), (0,8), (1,4), (5,6), (7,0)]

theorem boundg184 : Universal (edge g184) 9 :=
  combine_pieces g184 g163 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg163) (by exact @boundg47) (by decide) (by decide)

def g180p2 : Rule (edge g180) :=
  labelled_rule g180 g2 g184 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg2) (by exact @boundg184) (by decide) (by decide)

def g185 : Edges 9 := [(0,1), (0,5), (0,8), (1,4), (2,1), (2,3), (5,6), (7,0)]

noncomputable def middle36grade : Fin 9 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle36 : PortOrder.Middle (edge g185) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g185) middle36grade 12 5 6 {0}
    [(1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,false,0), (3,2,true,0), (6,5,true,0), (4,1,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g185) (edge g1) middle36grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g186 : Edges 7 := [(0,3), (1,0), (1,2), (4,5)]

theorem boundg186 : Universal (edge g186) 7 :=
  combine_pieces g186 g67 g182 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg67) (by exact @boundg182) (by decide) (by decide)

def g185p0 : Rule (edge g185) :=
  labelled_rule g185 g1 g186 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg1) (by exact @boundg186) (by decide) (by decide)

def g187 : Edges 7 := [(0,3), (0,6), (1,2), (3,4), (5,0)]

theorem boundg187 : Universal (edge g187) 7 :=
  LeafCertificates.relabel g187 PortPilot.g67 ([1, 5, 6, 0, 4, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg67) (by decide)

def g185p1 : Rule (edge g185) :=
  labelled_rule g185 g187 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg187) (by exact @boundg1) (by decide) (by decide)

def g188 : Edges 8 := [(0,1), (0,4), (0,7), (1,3), (4,5), (6,0)]

theorem boundg188 : Universal (edge g188) 9 :=
  combine_pieces g188 g163 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg163) (by exact @boundg1) (by decide) (by decide)

def g185p2 : Rule (edge g185) :=
  labelled_rule g185 g2 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg2) (by exact @boundg188) (by decide) (by decide)

def g189 : Edges 8 := [(0,1), (0,4), (0,7), (1,3), (2,1), (4,5), (6,0)]

noncomputable def middle37grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle37 : PortOrder.Middle (edge g189) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g189) middle37grade 10 4 5 {0}
    [(1,0,true,0), (4,0,true,0), (7,0,true,0), (2,1,false,0), (5,4,true,0), (3,1,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g189) (edge g1) middle37grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g190 : Edges 6 := [(0,2), (1,0), (3,4)]

theorem boundg190 : Universal (edge g190) 6 :=
  LeafCertificates.relabel g190 PortBatch.g940 ([0, 5, 4, 2, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg940) (by decide)

def g189p0 : Rule (edge g189) :=
  labelled_rule g189 g1 g190 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg1) (by exact @boundg190) (by decide) (by decide)

def g191 : Edges 6 := [(0,2), (0,5), (2,3), (4,0)]

theorem boundg191 : Universal (edge g191) 6 :=
  LeafCertificates.relabel g191 PortBatch.g231 ([0, 3, 2, 4, 5, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg231) (by decide)

def g189p1 : Rule (edge g189) :=
  labelled_rule g189 g191 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg191) (by exact @boundg1) (by decide) (by decide)

def g189p2 : Rule (edge g189) :=
  labelled_rule g189 g2 g163 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg2) (by exact @boundg163) (by decide) (by decide)

def g192 : Edges 7 := [(0,1), (0,3), (0,6), (2,1), (3,4), (5,0)]

theorem boundg192 : Universal (edge g192) 9 :=
  LeafCertificates.relabel g192 PortBatch.g924 ([0, 3, 4, 1, 2, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg924) (by decide)

def g189p3 : Rule (edge g189) :=
  labelled_rule g189 g192 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg192) (by exact @boundg2) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 10 :=
  ScoreSeed.by_scores ([g189p0, g189p1, g189p2, g189p3] : List (Rule (edge g189))).get 10 4 5 (by decide) middle37

def g185p3 : Rule (edge g185) :=
  labelled_rule g185 g189 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg189) (by exact @boundg2) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 12 :=
  ScoreSeed.by_scores ([g185p0, g185p1, g185p2, g185p3] : List (Rule (edge g185))).get 12 5 6 (by decide) middle36

def g180p3 : Rule (edge g180) :=
  labelled_rule g180 g185 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg185) (by exact @boundg2) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 14 :=
  ScoreSeed.by_scores ([g180p0, g180p1, g180p2, g180p3] : List (Rule (edge g180))).get 14 6 7 (by decide) middle35

def g177p3 : Rule (edge g177) :=
  labelled_rule g177 g180 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg180) (by exact @boundg2) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 16 :=
  ScoreSeed.by_scores ([g177p1, g177p2, g177p3] : List (Rule (edge g177))).get 16 7 9 (by decide) middle34

theorem boundg176 : Universal (edge g176) 16 :=
  combine_pieces g176 g177 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg177) (by exact @boundg5) (by decide) (by decide)

def g175p8 : Rule (edge g175) :=
  labelled_rule g175 g2 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg2) (by exact @boundg176) (by decide) (by decide)

def g193 : Edges 14 := [(0,5), (0,13), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10), (12,0)]

theorem boundg193 : Universal (edge g193) 16 :=
  combine_pieces g193 g173 g19 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @boundg173) (by exact @boundg19) (by decide) (by decide)

def g175p1 : Rule (edge g175) :=
  labelled_rule g175 g193 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg193) (by exact @boundg1) (by decide) (by decide)

def g194 : Edges 15 := [(0,1), (0,6), (0,14), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (7,11), (13,0)]

noncomputable def middle38grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle38 : PortOrder.Middle (edge g194) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g194) middle38grade 26 11 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0), (0,6,false,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (13,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g194) (edge g1) middle38grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g195 : Edges 14 := [(0,1), (0,6), (0,13), (1,5), (2,1), (2,3), (2,4), (6,11), (12,0)]

theorem boundg195 : Universal (edge g195) 14 :=
  combine_pieces g195 g180 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg180) (by exact @boundg5) (by decide) (by decide)

def g194p7 : Rule (edge g194) :=
  labelled_rule g194 g2 g195 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg2) (by exact @boundg195) (by decide) (by decide)

def g196 : Edges 13 := [(0,4), (0,12), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (5,9), (11,0)]

theorem boundg196 : Universal (edge g196) 15 :=
  combine_pieces g196 g173 g24 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg173) (by exact @boundg24) (by decide) (by decide)

def g194p1 : Rule (edge g194) :=
  labelled_rule g194 g196 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg196) (by exact @boundg1) (by decide) (by decide)

def g197 : Edges 14 := [(0,1), (0,5), (0,13), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (6,10), (12,0)]

def g198 : Edges 12 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (5,9)]

def g199 : Edges 5 := [(0,3), (1,0), (1,2)]

theorem boundg199 : Universal (edge g199) 5 :=
  LeafCertificates.relabel g199 PortBatch.g518 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

theorem boundg198 : Universal (edge g198) 12 :=
  combine_pieces g198 g91 g199 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    12 5 (by exact @boundg91) (by exact @boundg199) (by decide) (by decide)

def g197p0 : Rule (edge g197) :=
  labelled_rule g197 g1 g198 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg1) (by exact @boundg198) (by decide) (by decide)

def g200 : Edges 13 := [(0,1), (0,4), (0,12), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (5,9), (11,0)]

theorem boundg200 : Universal (edge g200) 18 :=
  combine_pieces g200 g159 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @boundg159) (by exact @boundg1) (by decide) (by decide)

def g197p2 : Rule (edge g197) :=
  labelled_rule g197 g2 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg2) (by exact @boundg200) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 24 :=
  by_window ([g197p0, g197p2] : List (Rule (edge g197))).get 24 0 12 (by decide) (by decide)

def g194p3 : Rule (edge g194) :=
  labelled_rule g194 g197 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 0 (by exact @boundg197) (by exact @boundg2) (by decide) (by decide)

theorem boundg194 : Universal (edge g194) 26 :=
  ScoreSeed.by_scores ([g194p7, g194p1, g194p3] : List (Rule (edge g194))).get 26 11 13 (by decide) middle38

def g175p3 : Rule (edge g175) :=
  labelled_rule g175 g194 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 0 (by exact @boundg194) (by exact @boundg2) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 28 :=
  ScoreSeed.by_scores ([g175p8, g175p1, g175p3] : List (Rule (edge g175))).get 28 12 15 (by decide) middle33

def g157p3 : Rule (edge g157) :=
  labelled_rule g157 g175 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 0 (by exact @boundg175) (by exact @boundg2) (by decide) (by decide)

theorem fixed6r0t1e0 : Universal (edge g157) 31 :=
  ScoreSeed.by_scores ([g157p2, g157p1, g157p3] : List (Rule (edge g157))).get 31 13 17 (by decide) middle29

theorem corner6r0t1e0 : Universal (PendantPivot.Growth (edge g0) 0 true 0 1) 31 :=
  ForestBudget.transport (E:=edge g157) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed6r0t1e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners06
