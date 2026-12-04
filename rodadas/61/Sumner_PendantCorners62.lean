import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners62
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (6,1), (7,1), (8,9), (8,10), (8,11), (8,12), (13,8), (14,8), (15,0)]

def g1 : Edges 11 := [(0,3), (3,4), (3,5), (3,6), (3,7), (8,3), (9,3), (10,0)]

def g2 : Edges 4 := []

def g3 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (7,1), (8,0)]

def g4 : Edges 2 := []

def g5 : Edges 4 := [(3,0)]

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 PortPilot.g63 ([3, 1, 2, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g3p1 : Rule (edge g3) :=
  labelled_rule g3 g5 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg5) (by exact @boundg2) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 15 :=
  by_window ([g3p1] : List (Rule (edge g3))).get 15 4 4 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 2 :=
  LeafCertificates.relabel g4 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg1 : Universal (edge g1) 15 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 2 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 4 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g6 : Edges 15 := [(0,1), (0,7), (1,2), (1,3), (1,4), (5,1), (6,1), (7,8), (7,9), (7,10), (7,11), (12,7), (13,7), (14,0)]

def g7 : Edges 0 := []

def g8 : Edges 1 := []

theorem boundg8 : Universal (edge g8) 1 :=
  LeafCertificates.relabel g8 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g6) 23 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g6) middle0grade 23 11 15 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (1,0,true,0), (5,1,false,0), (6,1,false,0), (11,7,true,0), (14,0,false,0), (12,7,false,0), (13,7,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g6) (edge g8) middle0grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 15 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g9 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,1), (9,0)]

def g10 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,1), (7,0)]

noncomputable def middle1grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g10) 12 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g10) middle1grade 12 2 8 {1}
    [(0,1,false,0), (5,1,false,0), (6,1,false,0), (7,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g10) (edge g8) middle1grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g11 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,0)]

theorem boundg7 : Universal (edge g7) 0 :=
  LeafCertificates.relabel g7 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg11 : Universal (edge g11) 9 :=
  LeafCertificates.relabel g11 PortBatch.g114 ([0, 1, 3, 4, 5, 2, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

def g10p5 : Rule (edge g10) :=
  labelled_rule g10 g7 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg7) (by exact @boundg11) (by decide) (by decide)

def g12 : Edges 7 := [(0,1), (1,2), (1,3), (4,1), (5,1), (6,0)]

theorem boundg12 : Universal (edge g12) 10 :=
  LeafCertificates.relabel g12 PortBatch.g93 ([0, 1, 4, 5, 2, 3, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg93) (by decide)

def g10p2 : Rule (edge g10) :=
  labelled_rule g10 g12 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 0 (by exact @boundg12) (by exact @boundg7) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 12 :=
  ScoreSeed.by_scores ([g10p5, g10p2] : List (Rule (edge g10))).get 12 2 8 (by decide) middle1

theorem boundg9 : Universal (edge g9) 12 :=
  combine_pieces g9 g10 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    12 2 (by exact @boundg10) (by exact @boundg4) (by decide) (by decide)

def g6p7 : Rule (edge g6) :=
  labelled_rule g6 g9 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    12 4 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g13 : Edges 13 := [(0,1), (0,2), (0,3), (4,0), (5,0), (6,7), (6,8), (6,9), (6,10), (11,6), (12,6)]

def g14 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0)]

def g15 : Edges 6 := [(0,1), (0,2), (0,3), (4,0), (5,0)]

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g4 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 11 :=
  by_window ([g14p0] : List (Rule (edge g14))).get 11 2 4 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 9 :=
  LeafCertificates.relabel g15 PortBatch.g379 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg13 : Universal (edge g13) 16 :=
  combine_pieces g13 g14 g15 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 9 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g6p0 : Rule (edge g6) :=
  labelled_rule g6 g8 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 16 (by exact @boundg8) (by exact @boundg13) (by decide) (by decide)

def g16 : Edges 14 := [(0,1), (0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9), (6,10), (11,6), (12,6), (13,0)]

def g17 : Edges 9 := [(0,1), (1,2), (1,3), (4,1), (5,1), (8,0)]

theorem boundg17 : Universal (edge g17) 10 :=
  combine_pieces g17 g12 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    10 2 (by exact @boundg12) (by exact @boundg4) (by decide) (by decide)

def g16p6 : Rule (edge g16) :=
  labelled_rule g16 g17 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8]).get
    10 4 (by exact @boundg17) (by exact @boundg2) (by decide) (by decide)

def g16p1 : Rule (edge g16) :=
  labelled_rule g16 g1 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg1) (by exact @boundg4) (by decide) (by decide)

def g18 : Edges 13 := [(0,1), (0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9), (10,6), (11,6), (12,0)]

def g19 : Edges 13 := [(0,12), (1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,10), (6,11), (7,6), (8,6), (9,6)]

noncomputable def middle2grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g19) 18 5 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g19) middle2grade 18 5 9 {6}
    [(0,6,true,0), (10,6,true,0), (1,0,false,0), (4,1,true,0), (5,1,true,0), (7,6,false,0), (12,0,true,0), (8,6,false,0), (9,6,false,0), (2,1,false,0), (3,1,false,0), (11,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g19) (edge g8) middle2grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 3 := []

theorem boundg20 : Universal (edge g20) 3 :=
  LeafCertificates.relabel g20 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g18p6 : Rule (edge g18) :=
  labelled_rule g18 g17 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8]).get
    10 3 (by exact @boundg17) (by exact @boundg20) (by decide) (by decide)

def g21 : Edges 11 := [(0,1), (0,2), (3,0), (4,0), (5,6), (5,7), (5,8), (9,5), (10,5)]

def g22 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg22 : Universal (edge g22) 7 :=
  LeafCertificates.relabel g22 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  combine_pieces g21 g15 g22 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 7 (by exact @boundg15) (by exact @boundg22) (by decide) (by decide)

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g8 g21 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg8) (by exact @boundg21) (by decide) (by decide)

def g23 : Edges 12 := [(0,1), (0,5), (1,2), (3,1), (4,1), (5,6), (5,7), (5,8), (9,5), (10,5), (11,0)]

def g24 : Edges 8 := [(0,1), (1,2), (3,1), (4,1), (7,0)]

theorem boundg24 : Universal (edge g24) 8 :=
  LeafCertificates.relabel g24 PortBatch.g496 ([1, 0, 6, 3, 7, 4, 5, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg496) (by decide)

def g23p5 : Rule (edge g23) :=
  labelled_rule g23 g24 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @boundg24) (by exact @boundg20) (by decide) (by decide)

def g25 : Edges 10 := [(0,3), (3,4), (3,5), (3,6), (7,3), (8,3), (9,0)]

theorem boundg25 : Universal (edge g25) 12 :=
  LeafCertificates.relabel g25 g9 ([0, 7, 8, 1, 2, 3, 4, 5, 6, 9]).get false (by decide) (by decide) (by exact @boundg9) (by decide)

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g25 g8 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @boundg25) (by exact @boundg8) (by decide) (by decide)

def g26 : Edges 11 := [(0,1), (0,4), (2,1), (3,1), (4,5), (4,6), (4,7), (8,4), (9,4), (10,0)]

def g27 : Edges 7 := [(0,1), (2,1), (3,1), (6,0)]

theorem boundg27 : Universal (edge g27) 7 :=
  LeafCertificates.relabel g27 PortBatch.g502 ([1, 0, 3, 6, 4, 5, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

def g26p4 : Rule (edge g26) :=
  labelled_rule g26 g27 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6]).get
    7 3 (by exact @boundg27) (by exact @boundg20) (by decide) (by decide)

def g26p1 : Rule (edge g26) :=
  labelled_rule g26 g25 g7 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg25) (by exact @boundg7) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 15 :=
  by_window ([g26p4, g26p1] : List (Rule (edge g26))).get 15 7 0 (by decide) (by decide)

def g23p2 : Rule (edge g23) :=
  labelled_rule g23 g26 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg26) (by exact @boundg7) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 16 :=
  by_window ([g23p5, g23p1, g23p2] : List (Rule (edge g23))).get 16 8 0 (by decide) (by decide)

def g18p2 : Rule (edge g18) :=
  labelled_rule g18 g23 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg23) (by exact @boundg7) (by decide) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g25 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 2 (by exact @boundg25) (by exact @boundg4) (by decide) (by decide)

def g28 : Edges 12 := [(0,1), (0,5), (1,2), (1,3), (4,1), (5,6), (5,7), (5,8), (9,5), (10,5), (11,0)]

def g29 : Edges 8 := [(0,1), (1,2), (1,3), (4,1), (7,0)]

def g30 : Edges 6 := [(0,1), (1,2), (1,3), (4,1), (5,0)]

theorem boundg30 : Universal (edge g30) 7 :=
  LeafCertificates.relabel g30 PortBatch.g116 ([0, 1, 3, 4, 2, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem boundg29 : Universal (edge g29) 8 :=
  combine_pieces g29 g30 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    7 2 (by exact @boundg30) (by exact @boundg4) (by decide) (by decide)

def g28p5 : Rule (edge g28) :=
  labelled_rule g28 g29 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @boundg29) (by exact @boundg20) (by decide) (by decide)

def g31 : Edges 11 := [(0,1), (0,4), (1,2), (3,1), (4,5), (4,6), (4,7), (8,4), (9,4), (10,0)]

noncomputable def middle3grade : Fin 11 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g31) 14 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) middle3grade 14 2 8 {4}
    [(0,4,false,0), (1,0,true,0), (2,1,true,0), (8,4,false,0), (9,4,false,0), (3,1,false,0), (10,0,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g8) middle3grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g32 : Edges 9 := [(0,1), (2,0), (3,4), (3,5), (3,6), (7,3), (8,3)]

theorem boundg32 : Universal (edge g32) 9 :=
  LeafCertificates.relabel g32 PortBatch.g410 ([0, 2, 1, 4, 3, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg410) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g8 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg8) (by exact @boundg32) (by decide) (by decide)

def g33 : Edges 9 := [(0,2), (2,3), (2,4), (2,5), (6,2), (7,2), (8,0)]

theorem boundg33 : Universal (edge g33) 12 :=
  combine_pieces g33 g10 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg10) (by exact @boundg8) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g33 g8 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg33) (by exact @boundg8) (by decide) (by decide)

def g34 : Edges 10 := [(0,1), (0,4), (1,2), (3,1), (4,5), (4,6), (7,4), (8,4), (9,0)]

theorem boundg34 : Universal (edge g34) 13 :=
  LeafCertificates.relabel g34 PortBatch.g97 ([2, 0, 9, 1, 3, 6, 7, 4, 5, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg97) (by decide)

def g31p5 : Rule (edge g31) :=
  labelled_rule g31 g34 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg34) (by exact @boundg7) (by decide) (by decide)

def g35 : Edges 10 := [(0,1), (0,4), (1,2), (3,1), (4,5), (4,6), (4,7), (8,4), (9,0)]

theorem boundg35 : Universal (edge g35) 13 :=
  LeafCertificates.relabel g35 PortBatch.g230 ([2, 0, 9, 1, 3, 5, 6, 7, 4, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg230) (by decide)

def g31p8 : Rule (edge g31) :=
  labelled_rule g31 g7 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg7) (by exact @boundg35) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 14 :=
  ScoreSeed.by_scores ([g31p0, g31p1, g31p5, g31p8] : List (Rule (edge g31))).get 14 2 8 (by decide) middle3

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g31 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg31) (by exact @boundg7) (by decide) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g33 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg33) (by exact @boundg4) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 16 :=
  by_window ([g28p5, g28p2, g28p1] : List (Rule (edge g28))).get 16 8 0 (by decide) (by decide)

def g18p4 : Rule (edge g18) :=
  labelled_rule g18 g7 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg7) (by exact @boundg28) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 18 :=
  ScoreSeed.by_scores ([g18p6, g18p0, g18p2, g18p1, g18p4] : List (Rule (edge g18))).get 18 8 12 (by decide) (PortOrder.turn_middle (D:=edge g18) (E:=edge g19) (by decide) middle2 (by decide))

def g16p7 : Rule (edge g16) :=
  labelled_rule g16 g18 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg18) (by exact @boundg7) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 20 :=
  by_window ([g16p6, g16p1, g16p7] : List (Rule (edge g16))).get 20 10 0 (by decide) (by decide)

def g6p2 : Rule (edge g6) :=
  labelled_rule g6 g16 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg16) (by exact @boundg7) (by decide) (by decide)

def g6p1 : Rule (edge g6) :=
  labelled_rule g6 g1 g20 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg1) (by exact @boundg20) (by decide) (by decide)

def g36 : Edges 14 := [(0,1), (0,6), (1,2), (1,3), (1,4), (5,1), (6,7), (6,8), (6,9), (6,10), (11,6), (12,6), (13,0)]

def g37 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,1), (8,0)]

theorem boundg37 : Universal (edge g37) 9 :=
  combine_pieces g37 g11 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg11) (by exact @boundg4) (by decide) (by decide)

def g36p6 : Rule (edge g36) :=
  labelled_rule g36 g37 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

def g38 : Edges 13 := [(0,1), (0,5), (1,2), (1,3), (4,1), (5,6), (5,7), (5,8), (5,9), (10,5), (11,5), (12,0)]

def g38p5 : Rule (edge g38) :=
  labelled_rule g38 g29 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7]).get
    8 4 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g39 : Edges 10 := [(0,2), (2,3), (2,4), (2,5), (2,6), (7,2), (8,2), (9,0)]

theorem boundg39 : Universal (edge g39) 15 :=
  combine_pieces g39 g3 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 1 (by exact @boundg3) (by exact @boundg8) (by decide) (by decide)

def g38p1 : Rule (edge g38) :=
  labelled_rule g38 g39 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 2 (by exact @boundg39) (by exact @boundg4) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 19 :=
  by_window ([g38p5, g38p1] : List (Rule (edge g38))).get 19 8 2 (by decide) (by decide)

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g38 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg38) (by exact @boundg7) (by decide) (by decide)

def g36p1 : Rule (edge g36) :=
  labelled_rule g36 g39 g20 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 3 (by exact @boundg39) (by exact @boundg20) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 22 :=
  by_window ([g36p6, g36p2, g36p1] : List (Rule (edge g36))).get 22 9 0 (by decide) (by decide)

def g6p5 : Rule (edge g6) :=
  labelled_rule g6 g7 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg7) (by exact @boundg36) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 23 :=
  ScoreSeed.by_scores ([g6p7, g6p0, g6p2, g6p1, g6p5] : List (Rule (edge g6))).get 23 11 15 (by decide) middle0

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g6 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g40 : Edges 15 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (7,10), (7,11), (12,7), (13,7), (14,0)]

def g41 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (9,0)]

def g42 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (7,0)]

noncomputable def middle4grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g42) 11 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g42) middle4grade 11 2 8 {1}
    [(0,1,false,0), (6,1,false,0), (7,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g42) (edge g8) middle4grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g11 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg11) (by exact @boundg7) (by decide) (by decide)

def g43 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (5,0)]

theorem boundg43 : Universal (edge g43) 9 :=
  LeafCertificates.relabel g43 PortBatch.g290 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g8 g43 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 9 (by exact @boundg8) (by exact @boundg43) (by decide) (by decide)

def g44 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0)]

theorem boundg44 : Universal (edge g44) 10 :=
  LeafCertificates.relabel g44 PortBatch.g298 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

def g42p6 : Rule (edge g42) :=
  labelled_rule g42 g7 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 10 (by exact @boundg7) (by exact @boundg44) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 11 :=
  ScoreSeed.by_scores ([g42p2, g42p0, g42p6] : List (Rule (edge g42))).get 11 2 8 (by decide) middle4

theorem boundg41 : Universal (edge g41) 11 :=
  combine_pieces g41 g42 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    11 2 (by exact @boundg42) (by exact @boundg4) (by decide) (by decide)

def g40p7 : Rule (edge g40) :=
  labelled_rule g40 g41 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg41) (by exact @boundg2) (by decide) (by decide)

def g45 : Edges 14 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (7,10), (11,7), (12,7), (13,0)]

noncomputable def middle5grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g45) 21 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g45) middle5grade 21 10 14 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (7,0,true,0), (11,7,false,0), (12,7,false,0), (4,1,true,0), (13,0,false,0), (5,1,true,0), (6,1,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g45) (edge g8) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 14 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g45p7 : Rule (edge g45) :=
  labelled_rule g45 g41 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9]).get
    11 3 (by exact @boundg41) (by exact @boundg20) (by decide) (by decide)

def g46 : Edges 12 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,7), (6,8), (6,9), (10,6), (11,6)]

theorem boundg46 : Universal (edge g46) 15 :=
  combine_pieces g46 g43 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 9 (by exact @boundg43) (by exact @boundg15) (by decide) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g8 g46 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 15 (by exact @boundg8) (by exact @boundg46) (by decide) (by decide)

def g47 : Edges 13 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (10,7), (11,7), (12,0)]

noncomputable def middle6grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g47) 18 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g47) middle6grade 18 8 12 {7}
    [(0,7,false,0), (10,7,false,0), (11,7,false,0), (1,0,true,0), (2,1,true,0), (6,1,false,0), (12,0,false,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g47) (edge g8) middle6grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g47p7 : Rule (edge g47) :=
  labelled_rule g47 g41 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9]).get
    11 2 (by exact @boundg41) (by exact @boundg4) (by decide) (by decide)

def g48 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,7), (6,8), (9,6), (10,6)]

theorem boundg48 : Universal (edge g48) 13 :=
  combine_pieces g48 g43 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg43) (by exact @boundg22) (by decide) (by decide)

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g8 g48 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg8) (by exact @boundg48) (by decide) (by decide)

def g49 : Edges 12 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (9,7), (10,7), (11,0)]

def g50 : Edges 7 := [(0,2), (2,3), (4,2), (5,2), (6,0)]

def g51 : Edges 6 := [(0,1), (1,2), (3,1), (4,1), (5,0)]

theorem boundg51 : Universal (edge g51) 8 :=
  LeafCertificates.relabel g51 PortPilot.g62 ([0, 1, 4, 2, 3, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

theorem boundg50 : Universal (edge g50) 8 :=
  combine_pieces g50 g51 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg51) (by exact @boundg8) (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g50 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg50) (by exact @boundg2) (by decide) (by decide)

def g49p7 : Rule (edge g49) :=
  labelled_rule g49 g41 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg41) (by exact @boundg8) (by decide) (by decide)

def g52 : Edges 11 := [(0,1), (0,6), (1,2), (1,3), (1,4), (5,1), (6,7), (8,6), (9,6), (10,0)]

noncomputable def middle7grade : Fin 11 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g52) 15 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g52) middle7grade 15 7 9 {1}
    [(0,1,false,0), (2,1,true,0), (6,0,true,0), (8,6,false,0), (9,6,false,0), (5,1,false,0), (10,0,false,0), (3,1,true,0), (4,1,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g52) (edge g8) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 9 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52p6 : Rule (edge g52) :=
  labelled_rule g52 g37 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg37) (by exact @boundg8) (by decide) (by decide)

def g53 : Edges 9 := [(0,1), (0,2), (0,3), (4,0), (5,6), (7,5), (8,5)]

theorem boundg53 : Universal (edge g53) 10 :=
  LeafCertificates.relabel g53 PortBatch.g361 ([2, 3, 4, 5, 6, 0, 1, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

def g52p0 : Rule (edge g52) :=
  labelled_rule g52 g8 g53 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg8) (by exact @boundg53) (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g50 g20 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg50) (by exact @boundg20) (by decide) (by decide)

def g54 : Edges 10 := [(0,1), (0,5), (1,2), (1,3), (4,1), (5,6), (7,5), (8,5), (9,0)]

noncomputable def middle8grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g54) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g54) middle8grade 14 6 8 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (7,5,false,0), (8,5,false,0), (4,1,false,0), (9,0,false,0), (3,1,true,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g54) (edge g8) middle8grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g54p5 : Rule (edge g54) :=
  labelled_rule g54 g29 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg29) (by exact @boundg8) (by decide) (by decide)

def g55 : Edges 8 := [(0,1), (0,2), (3,0), (4,5), (6,4), (7,4)]

theorem boundg55 : Universal (edge g55) 9 :=
  LeafCertificates.relabel g55 PortBatch.g443 ([2, 3, 4, 5, 0, 1, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg443) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g8 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg8) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 9 := [(0,1), (0,4), (1,2), (3,1), (4,5), (6,4), (7,4), (8,0)]

theorem boundg56 : Universal (edge g56) 12 :=
  LeafCertificates.relabel g56 PortBatch.g102 ([2, 0, 8, 1, 3, 6, 4, 5, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg102) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g56 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg56) (by exact @boundg7) (by decide) (by decide)

def g57 : Edges 9 := [(0,1), (0,4), (1,2), (1,3), (4,5), (6,4), (7,4), (8,0)]

noncomputable def middle9grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g57) 12 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g57) middle9grade 12 5 7 {1}
    [(0,1,false,0), (4,0,true,0), (6,4,false,0), (7,4,false,0), (2,1,true,0), (8,0,false,0), (3,1,true,0), (5,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g57) (edge g8) middle9grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g58 : Edges 7 := [(0,1), (1,2), (1,3), (6,0)]

def g59 : Edges 5 := [(0,1), (1,2), (1,3), (4,0)]

theorem boundg59 : Universal (edge g59) 6 :=
  LeafCertificates.relabel g59 PortBatch.g245 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg58 : Universal (edge g58) 7 :=
  combine_pieces g58 g59 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    6 2 (by exact @boundg59) (by exact @boundg4) (by decide) (by decide)

def g57p4 : Rule (edge g57) :=
  labelled_rule g57 g58 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg58) (by exact @boundg8) (by decide) (by decide)

def g60 : Edges 7 := [(0,1), (0,2), (3,4), (5,3), (6,3)]

theorem boundg60 : Universal (edge g60) 8 :=
  LeafCertificates.relabel g60 PortBatch.g391 ([0, 5, 6, 1, 4, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

def g57p0 : Rule (edge g57) :=
  labelled_rule g57 g8 g60 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 8 (by exact @boundg8) (by exact @boundg60) (by decide) (by decide)

def g61 : Edges 8 := [(0,1), (0,3), (1,2), (3,4), (5,3), (6,3), (7,0)]

theorem boundg61 : Universal (edge g61) 10 :=
  LeafCertificates.relabel g61 PortPilot.g13 ([1, 0, 7, 2, 5, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortPilot.boundg13) (by decide)

def g57p2 : Rule (edge g57) :=
  labelled_rule g57 g61 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg61) (by exact @boundg7) (by decide) (by decide)

def g62 : Edges 8 := [(0,1), (0,4), (1,2), (1,3), (4,5), (6,4), (7,0)]

def g63 : Edges 5 := [(0,1), (1,2), (3,1), (4,0)]

theorem boundg63 : Universal (edge g63) 5 :=
  LeafCertificates.relabel g63 PortPilot.g20 ([0, 1, 3, 2, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g63 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg63) (by exact @boundg4) (by decide) (by decide)

def g64 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,3), (6,0)]

theorem boundg64 : Universal (edge g64) 8 :=
  LeafCertificates.relabel g64 PortPilot.g19 ([1, 0, 6, 2, 4, 3, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg19) (by decide)

def g62p2 : Rule (edge g62) :=
  labelled_rule g62 g64 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg64) (by exact @boundg7) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 10 :=
  by_window ([g62p1, g62p2] : List (Rule (edge g62))).get 10 5 0 (by decide) (by decide)

def g57p6 : Rule (edge g57) :=
  labelled_rule g57 g7 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg7) (by exact @boundg62) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 12 :=
  ScoreSeed.by_scores ([g57p4, g57p0, g57p2, g57p6] : List (Rule (edge g57))).get 12 5 7 (by decide) middle9

def g54p4 : Rule (edge g54) :=
  labelled_rule g54 g7 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg7) (by exact @boundg57) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 14 :=
  ScoreSeed.by_scores ([g54p5, g54p0, g54p2, g54p4] : List (Rule (edge g54))).get 14 6 8 (by decide) middle8

def g52p2 : Rule (edge g52) :=
  labelled_rule g52 g54 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg54) (by exact @boundg7) (by decide) (by decide)

def g65 : Edges 10 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (7,5), (8,5), (9,0)]

noncomputable def middle10grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g65) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g65) middle10grade 14 6 8 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (7,5,false,0), (8,5,false,0), (3,1,true,0), (9,0,false,0), (4,1,true,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g65) (edge g8) middle10grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g66 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (7,0)]

def g67 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg67 : Universal (edge g67) 8 :=
  LeafCertificates.relabel g67 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg66 : Universal (edge g66) 8 :=
  combine_pieces g66 g67 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    8 2 (by exact @boundg67) (by exact @boundg4) (by decide) (by decide)

def g65p5 : Rule (edge g65) :=
  labelled_rule g65 g66 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg66) (by exact @boundg8) (by decide) (by decide)

def g68 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (6,4), (7,4)]

def g69 : Edges 4 := [(0,1), (0,2), (0,3)]

def g70 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg69 : Universal (edge g69) 6 :=
  LeafCertificates.relabel g69 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg70 : Universal (edge g70) 5 :=
  LeafCertificates.relabel g70 PortPilot.g16 ([0, 3, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg68 : Universal (edge g68) 9 :=
  combine_pieces g68 g69 g70 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 5 (by exact @boundg69) (by exact @boundg70) (by decide) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g8 g68 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg8) (by exact @boundg68) (by decide) (by decide)

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g57 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg57) (by exact @boundg7) (by decide) (by decide)

def g71 : Edges 9 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (7,5), (8,0)]

def g71p1 : Rule (edge g71) :=
  labelled_rule g71 g63 g20 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg63) (by exact @boundg20) (by decide) (by decide)

def g72 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (6,0)]

theorem boundg72 : Universal (edge g72) 8 :=
  LeafCertificates.relabel g72 PortBatch.g304 ([0, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g71p5 : Rule (edge g71) :=
  labelled_rule g71 g72 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg72) (by exact @boundg8) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 11 :=
  by_window ([g71p1, g71p5] : List (Rule (edge g71))).get 11 5 1 (by decide) (by decide)

def g65p7 : Rule (edge g65) :=
  labelled_rule g65 g7 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg7) (by exact @boundg71) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 14 :=
  ScoreSeed.by_scores ([g65p5, g65p0, g65p2, g65p7] : List (Rule (edge g65))).get 14 6 8 (by decide) middle10

def g52p5 : Rule (edge g52) :=
  labelled_rule g52 g7 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg7) (by exact @boundg65) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 15 :=
  ScoreSeed.by_scores ([g52p6, g52p0, g52p1, g52p2, g52p5] : List (Rule (edge g52))).get 15 7 9 (by decide) middle7

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g52 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg52) (by exact @boundg7) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 16 :=
  by_window ([g49p1, g49p7, g49p2] : List (Rule (edge g49))).get 16 8 0 (by decide) (by decide)

def g47p8 : Rule (edge g47) :=
  labelled_rule g47 g49 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg49) (by exact @boundg7) (by decide) (by decide)

def g73 : Edges 8 := [(0,2), (2,3), (2,4), (5,2), (6,2), (7,0)]

theorem boundg73 : Universal (edge g73) 10 :=
  LeafCertificates.relabel g73 PortBatch.g100 ([1, 0, 2, 5, 6, 3, 4, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg100) (by decide)

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g73 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg73) (by exact @boundg2) (by decide) (by decide)

def g74 : Edges 12 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (10,7), (11,0)]

def g75 : Edges 7 := [(0,2), (2,3), (2,4), (5,2), (6,0)]

theorem boundg75 : Universal (edge g75) 7 :=
  LeafCertificates.relabel g75 PortBatch.g470 ([1, 4, 0, 5, 6, 3, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg470) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g75 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @boundg75) (by exact @boundg2) (by decide) (by decide)

def g76 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (8,0)]

theorem boundg76 : Universal (edge g76) 11 :=
  combine_pieces g76 g42 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    11 1 (by exact @boundg42) (by exact @boundg8) (by decide) (by decide)

def g74p7 : Rule (edge g74) :=
  labelled_rule g74 g76 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8]).get
    11 2 (by exact @boundg76) (by exact @boundg4) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 17 :=
  by_window ([g74p1, g74p7] : List (Rule (edge g74))).get 17 7 2 (by decide) (by decide)

def g47p10 : Rule (edge g47) :=
  labelled_rule g47 g7 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg7) (by exact @boundg74) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 18 :=
  ScoreSeed.by_scores ([g47p7, g47p0, g47p8, g47p1, g47p10] : List (Rule (edge g47))).get 18 8 12 (by decide) middle6

def g45p8 : Rule (edge g45) :=
  labelled_rule g45 g47 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg47) (by exact @boundg7) (by decide) (by decide)

def g77 : Edges 13 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (7,10), (11,7), (12,0)]

def g78 : Edges 8 := [(0,2), (2,3), (2,4), (2,5), (6,2), (7,0)]

theorem boundg78 : Universal (edge g78) 9 :=
  LeafCertificates.relabel g78 PortBatch.g232 ([1, 0, 2, 4, 5, 6, 3, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg232) (by decide)

def g77p1 : Rule (edge g77) :=
  labelled_rule g77 g78 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 4 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

def g77p8 : Rule (edge g77) :=
  labelled_rule g77 g74 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg74) (by exact @boundg7) (by decide) (by decide)

def g77p7 : Rule (edge g77) :=
  labelled_rule g77 g76 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8]).get
    11 3 (by exact @boundg76) (by exact @boundg20) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 20 :=
  by_window ([g77p1, g77p8, g77p7] : List (Rule (edge g77))).get 20 9 0 (by decide) (by decide)

def g45p11 : Rule (edge g45) :=
  labelled_rule g45 g7 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg7) (by exact @boundg77) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 21 :=
  ScoreSeed.by_scores ([g45p7, g45p0, g45p8, g45p11] : List (Rule (edge g45))).get 21 10 14 (by decide) middle5

def g40p8 : Rule (edge g40) :=
  labelled_rule g40 g45 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg45) (by exact @boundg7) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 25 :=
  by_window ([g40p7, g40p8] : List (Rule (edge g40))).get 25 11 0 (by decide) (by decide)

def g0p6 : Rule (edge g0) :=
  labelled_rule g0 g7 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg7) (by exact @boundg40) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 2 4) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,true),(0 : Fin 4)⟩, .inr ⟨(true,true),(1 : Fin 4)⟩, .inr ⟨(true,true),(2 : Fin 4)⟩, .inr ⟨(true,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 1 7 2 4) (PortOrder.four 1 11 2 4) (PortOrder.four 1 12 10 14)
    (PortOrder.forests g8 g14 g4 g2) (PortOrder.four_bounds g8 g14 g4 g2 (by exact @boundg8) (by exact @boundg14) (by exact @boundg4) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g14 g4 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed62r0t0e0 : Universal (edge g0) 29 :=
  PortOrder.by_crossing ([g0p1, g0p2, g0p6] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 29 14 (by decide) (by decide) (by decide)

theorem corner62r0t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed62r0t0e0)

def g79 : Edges 17 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (6,1), (7,1), (8,9), (8,10), (8,11), (8,12), (13,8), (14,8), (15,0), (16,0)]

def g80 : Edges 12 := [(0,3), (3,4), (3,5), (3,6), (3,7), (8,3), (9,3), (10,0), (11,0)]

def g81 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (7,1), (8,0), (9,0)]

def g82 : Edges 5 := [(3,0), (4,0)]

def g83 : Edges 3 := [(1,0), (2,0)]

theorem boundg83 : Universal (edge g83) 4 :=
  LeafCertificates.relabel g83 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg82 : Universal (edge g82) 5 :=
  combine_pieces g82 g83 g4 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    4 2 (by exact @boundg83) (by exact @boundg4) (by decide) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g82 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg82) (by exact @boundg2) (by decide) (by decide)

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g4 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 11 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 16 :=
  by_window ([g81p1, g81p0] : List (Rule (edge g81))).get 16 2 4 (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 16 :=
  combine_pieces g80 g81 g4 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @boundg81) (by exact @boundg4) (by decide) (by decide)

def g79p1 : Rule (edge g79) :=
  labelled_rule g79 g80 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg80) (by exact @boundg2) (by decide) (by decide)

def g84 : Edges 16 := [(0,1), (0,7), (1,2), (1,3), (1,4), (5,1), (6,1), (7,8), (7,9), (7,10), (7,11), (12,7), (13,7), (14,0), (15,0)]

noncomputable def middle11grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g84) 25 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g84) middle11grade 25 12 15 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0), (12,7,false,0), (1,0,true,0), (5,1,false,0), (6,1,false,0), (14,0,false,0), (15,0,false,0), (13,7,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g84) (edge g8) middle11grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g85 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,1), (9,0), (10,0)]

def g86 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,1), (7,0), (8,0)]

noncomputable def middle12grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g86) 13 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g86) middle12grade 13 2 8 {1}
    [(0,1,false,0), (5,1,false,0), (6,1,false,0), (7,0,false,0), (8,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g86) (edge g8) middle12grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g86p0 : Rule (edge g86) :=
  labelled_rule g86 g4 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg4) (by exact @boundg15) (by decide) (by decide)

def g87 : Edges 8 := [(0,1), (1,2), (1,3), (4,1), (5,1), (6,0), (7,0)]

def g87p1 : Rule (edge g87) :=
  labelled_rule g87 g82 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg82) (by exact @boundg4) (by decide) (by decide)

def g88 : Edges 7 := [(0,1), (1,2), (3,1), (4,1), (5,0), (6,0)]

noncomputable def middle13grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g88) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g88) middle13grade 9 4 4 {1}
    [(0,1,false,0), (3,1,false,0), (4,1,false,0), (5,0,false,0), (6,0,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g88) (edge g8) middle13grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g82 g8 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg82) (by exact @boundg8) (by decide) (by decide)

def g88p0 : Rule (edge g88) :=
  labelled_rule g88 g4 g70 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg70) (by decide) (by decide)

def g89 : Edges 6 := [(0,1), (1,2), (3,1), (4,0), (5,0)]

theorem boundg89 : Universal (edge g89) 7 :=
  LeafCertificates.relabel g89 PortBatch.g333 ([0, 1, 3, 2, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg333) (by decide)

def g88p3 : Rule (edge g88) :=
  labelled_rule g88 g7 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg7) (by exact @boundg89) (by decide) (by decide)

def g90 : Edges 6 := [(0,1), (2,1), (3,1), (4,0), (5,0)]

theorem boundg90 : Universal (edge g90) 8 :=
  LeafCertificates.relabel g90 PortBatch.g810 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g90 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg90) (by exact @boundg7) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 9 :=
  ScoreSeed.by_scores ([g88p1, g88p0, g88p3, g88p2] : List (Rule (edge g88))).get 9 4 4 (by decide) middle13

def g87p2 : Rule (edge g87) :=
  labelled_rule g87 g88 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg88) (by exact @boundg7) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 11 :=
  by_window ([g87p1, g87p2] : List (Rule (edge g87))).get 11 5 0 (by decide) (by decide)

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g87 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg87) (by exact @boundg7) (by decide) (by decide)

def g91 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,0), (7,0)]

def g92 : Edges 4 := [(2,0), (3,0)]

theorem boundg92 : Universal (edge g92) 4 :=
  LeafCertificates.relabel g92 PortBatch.g550 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g91p1 : Rule (edge g91) :=
  labelled_rule g91 g92 g20 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg92) (by exact @boundg20) (by decide) (by decide)

def g93 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

theorem boundg93 : Universal (edge g93) 7 :=
  LeafCertificates.relabel g93 PortPilot.g3 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g4 g93 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 7 (by exact @boundg4) (by exact @boundg93) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 11 :=
  by_window ([g91p1, g91p0] : List (Rule (edge g91))).get 11 2 3 (by decide) (by decide)

def g86p5 : Rule (edge g86) :=
  labelled_rule g86 g7 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg7) (by exact @boundg91) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 13 :=
  ScoreSeed.by_scores ([g86p0, g86p2, g86p5] : List (Rule (edge g86))).get 13 2 8 (by decide) middle12

theorem boundg85 : Universal (edge g85) 13 :=
  combine_pieces g85 g86 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    13 2 (by exact @boundg86) (by exact @boundg4) (by decide) (by decide)

def g84p7 : Rule (edge g84) :=
  labelled_rule g84 g85 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 4 (by exact @boundg85) (by exact @boundg2) (by decide) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g4 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inl 1]).get
    2 16 (by exact @boundg4) (by exact @boundg13) (by decide) (by decide)

def g94 : Edges 15 := [(0,1), (0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9), (6,10), (11,6), (12,6), (13,0), (14,0)]

def g95 : Edges 10 := [(0,1), (1,2), (1,3), (4,1), (5,1), (8,0), (9,0)]

theorem boundg95 : Universal (edge g95) 11 :=
  combine_pieces g95 g87 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    11 2 (by exact @boundg87) (by exact @boundg4) (by decide) (by decide)

def g94p6 : Rule (edge g94) :=
  labelled_rule g94 g95 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg95) (by exact @boundg2) (by decide) (by decide)

def g94p1 : Rule (edge g94) :=
  labelled_rule g94 g80 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg80) (by exact @boundg4) (by decide) (by decide)

def g96 : Edges 14 := [(0,1), (0,5), (1,2), (3,1), (4,1), (5,6), (5,7), (5,8), (5,9), (10,5), (11,5), (12,0), (13,0)]

def g97 : Edges 9 := [(0,1), (1,2), (3,1), (4,1), (7,0), (8,0)]

theorem boundg97 : Universal (edge g97) 9 :=
  combine_pieces g97 g88 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    9 2 (by exact @boundg88) (by exact @boundg4) (by decide) (by decide)

def g96p5 : Rule (edge g96) :=
  labelled_rule g96 g97 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg97) (by exact @boundg2) (by decide) (by decide)

def g96p1 : Rule (edge g96) :=
  labelled_rule g96 g80 g8 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @boundg80) (by exact @boundg8) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 20 :=
  by_window ([g96p5, g96p1] : List (Rule (edge g96))).get 20 9 1 (by decide) (by decide)

def g94p2 : Rule (edge g94) :=
  labelled_rule g94 g96 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg96) (by exact @boundg7) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 22 :=
  by_window ([g94p6, g94p1, g94p2] : List (Rule (edge g94))).get 22 11 0 (by decide) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g94 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg94) (by exact @boundg7) (by decide) (by decide)

def g98 : Edges 15 := [(0,1), (0,6), (1,2), (1,3), (1,4), (5,1), (6,7), (6,8), (6,9), (6,10), (11,6), (12,6), (13,0), (14,0)]

def g99 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,1), (8,0), (9,0)]

theorem boundg99 : Universal (edge g99) 11 :=
  combine_pieces g99 g91 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    11 2 (by exact @boundg91) (by exact @boundg4) (by decide) (by decide)

def g98p6 : Rule (edge g98) :=
  labelled_rule g98 g99 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg99) (by exact @boundg2) (by decide) (by decide)

def g100 : Edges 14 := [(0,1), (0,5), (1,2), (1,3), (4,1), (5,6), (5,7), (5,8), (5,9), (10,5), (11,5), (12,0), (13,0)]

def g101 : Edges 9 := [(0,1), (1,2), (1,3), (4,1), (7,0), (8,0)]

def g102 : Edges 7 := [(0,1), (1,2), (1,3), (4,1), (5,0), (6,0)]

def g102p1 : Rule (edge g102) :=
  labelled_rule g102 g92 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg92) (by exact @boundg4) (by decide) (by decide)

def g103 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg103 : Universal (edge g103) 5 :=
  LeafCertificates.relabel g103 g70 ([0, 2, 3, 1]).get true (by decide) (by decide) (by exact @boundg70) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g4 g103 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg103) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 9 :=
  by_window ([g102p1, g102p0] : List (Rule (edge g102))).get 9 2 2 (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 9 :=
  combine_pieces g101 g102 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    9 2 (by exact @boundg102) (by exact @boundg4) (by decide) (by decide)

def g100p5 : Rule (edge g100) :=
  labelled_rule g100 g101 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg101) (by exact @boundg2) (by decide) (by decide)

def g104 : Edges 11 := [(0,2), (2,3), (2,4), (2,5), (2,6), (7,2), (8,2), (9,0), (10,0)]

theorem boundg104 : Universal (edge g104) 16 :=
  combine_pieces g104 g81 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @boundg81) (by exact @boundg8) (by decide) (by decide)

def g100p1 : Rule (edge g100) :=
  labelled_rule g100 g104 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg104) (by exact @boundg4) (by decide) (by decide)

def g105 : Edges 13 := [(0,1), (0,5), (1,2), (1,3), (4,1), (5,6), (5,7), (5,8), (9,5), (10,5), (11,0), (12,0)]

def g105p5 : Rule (edge g105) :=
  labelled_rule g105 g101 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 3 (by exact @boundg101) (by exact @boundg20) (by decide) (by decide)

def g106 : Edges 12 := [(0,1), (0,4), (1,2), (3,1), (4,5), (4,6), (4,7), (8,4), (9,4), (10,0), (11,0)]

def g107 : Edges 8 := [(0,1), (1,2), (3,1), (6,0), (7,0)]

theorem boundg107 : Universal (edge g107) 8 :=
  combine_pieces g107 g89 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    7 2 (by exact @boundg89) (by exact @boundg4) (by decide) (by decide)

def g106p4 : Rule (edge g106) :=
  labelled_rule g106 g107 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @boundg107) (by exact @boundg20) (by decide) (by decide)

def g108 : Edges 10 := [(0,2), (2,3), (2,4), (2,5), (6,2), (7,2), (8,0), (9,0)]

theorem boundg108 : Universal (edge g108) 13 :=
  combine_pieces g108 g86 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg86) (by exact @boundg8) (by decide) (by decide)

def g106p1 : Rule (edge g106) :=
  labelled_rule g106 g108 g8 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg108) (by exact @boundg8) (by decide) (by decide)

def g109 : Edges 11 := [(0,1), (0,3), (2,1), (3,4), (3,5), (3,6), (7,3), (8,3), (9,0), (10,0)]

noncomputable def middle14grade : Fin 11 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g109) 15 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g109) middle14grade 15 2 8 {3}
    [(0,3,false,0), (1,0,true,0), (4,3,true,0), (7,3,false,0), (8,3,false,0), (2,1,false,0), (9,0,false,0), (10,0,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g109) (edge g8) middle14grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g110 : Edges 8 := [(1,0), (2,3), (2,4), (2,5), (6,2), (7,2)]

theorem boundg110 : Universal (edge g110) 9 :=
  LeafCertificates.relabel g110 PortBatch.g413 ([1, 0, 3, 2, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg413) (by decide)

def g109p0 : Rule (edge g109) :=
  labelled_rule g109 g4 g110 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg4) (by exact @boundg110) (by decide) (by decide)

def g109p1 : Rule (edge g109) :=
  labelled_rule g109 g108 g7 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg108) (by exact @boundg7) (by decide) (by decide)

def g111 : Edges 10 := [(0,1), (0,3), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0), (9,0)]

def g112 : Edges 7 := [(1,0), (2,3), (2,4), (2,5), (6,2)]

theorem boundg112 : Universal (edge g112) 7 :=
  LeafCertificates.relabel g112 PortPilot.g9 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g111p0 : Rule (edge g111) :=
  labelled_rule g111 g4 g112 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg4) (by exact @boundg112) (by decide) (by decide)

def g113 : Edges 6 := [(0,1), (2,1), (4,0), (5,0)]

def g114 : Edges 5 := [(0,1), (2,1), (3,0), (4,0)]

theorem boundg114 : Universal (edge g114) 5 :=
  LeafCertificates.relabel g114 PortBatch.g358 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg113 : Universal (edge g113) 6 :=
  combine_pieces g113 g114 g8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4]).get
    5 1 (by exact @boundg114) (by exact @boundg8) (by decide) (by decide)

def g111p3 : Rule (edge g111) :=
  labelled_rule g111 g113 g20 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @boundg113) (by exact @boundg20) (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 13 :=
  by_window ([g111p0, g111p3] : List (Rule (edge g111))).get 13 2 3 (by decide) (by decide)

def g109p7 : Rule (edge g109) :=
  labelled_rule g109 g7 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg7) (by exact @boundg111) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 15 :=
  ScoreSeed.by_scores ([g109p0, g109p1, g109p7] : List (Rule (edge g109))).get 15 2 8 (by decide) middle14

def g106p2 : Rule (edge g106) :=
  labelled_rule g106 g109 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg109) (by exact @boundg7) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 16 :=
  by_window ([g106p4, g106p1, g106p2] : List (Rule (edge g106))).get 16 8 0 (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g106 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg106) (by exact @boundg7) (by decide) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g108 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg108) (by exact @boundg4) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 18 :=
  by_window ([g105p5, g105p2, g105p1] : List (Rule (edge g105))).get 18 9 0 (by decide) (by decide)

def g100p6 : Rule (edge g100) :=
  labelled_rule g100 g105 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg105) (by exact @boundg7) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 20 :=
  by_window ([g100p5, g100p1, g100p6] : List (Rule (edge g100))).get 20 9 0 (by decide) (by decide)

def g98p2 : Rule (edge g98) :=
  labelled_rule g98 g100 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg100) (by exact @boundg7) (by decide) (by decide)

def g98p1 : Rule (edge g98) :=
  labelled_rule g98 g104 g20 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg104) (by exact @boundg20) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 23 :=
  by_window ([g98p6, g98p2, g98p1] : List (Rule (edge g98))).get 23 11 0 (by decide) (by decide)

def g84p5 : Rule (edge g84) :=
  labelled_rule g84 g7 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @boundg7) (by exact @boundg98) (by decide) (by decide)

def g84p1 : Rule (edge g84) :=
  labelled_rule g84 g80 g20 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg80) (by exact @boundg20) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 25 :=
  ScoreSeed.by_scores ([g84p7, g84p0, g84p2, g84p5, g84p1] : List (Rule (edge g84))).get 25 12 15 (by decide) middle11

def g79p2 : Rule (edge g79) :=
  labelled_rule g79 g84 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg84) (by exact @boundg7) (by decide) (by decide)

def g115 : Edges 16 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (7,10), (7,11), (12,7), (13,7), (14,0), (15,0)]

def g116 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (9,0), (10,0)]

def g117 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (7,0), (8,0)]

def g117p1 : Rule (edge g117) :=
  labelled_rule g117 g92 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg92) (by exact @boundg2) (by decide) (by decide)

def g117p0 : Rule (edge g117) :=
  labelled_rule g117 g4 g43 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg4) (by exact @boundg43) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 13 :=
  by_window ([g117p1, g117p0] : List (Rule (edge g117))).get 13 2 4 (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 13 :=
  combine_pieces g116 g117 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    13 2 (by exact @boundg117) (by exact @boundg4) (by decide) (by decide)

def g115p7 : Rule (edge g115) :=
  labelled_rule g115 g116 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 4 (by exact @boundg116) (by exact @boundg2) (by decide) (by decide)

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g98 g7 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg98) (by exact @boundg7) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 27 :=
  by_window ([g115p7, g115p2] : List (Rule (edge g115))).get 27 13 0 (by decide) (by decide)

def g79p6 : Rule (edge g79) :=
  labelled_rule g79 g7 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @boundg7) (by exact @boundg115) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 7 2 4) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,true),(0 : Fin 4)⟩, .inr ⟨(true,true),(1 : Fin 4)⟩, .inr ⟨(true,true),(2 : Fin 4)⟩, .inr ⟨(true,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g79) :=
  PortOrder.labelled g79 (PortOrder.four 2 7 2 4) (PortOrder.four 2 11 2 4) (PortOrder.four 2 13 11 15)
    (PortOrder.forests g4 g14 g4 g2) (PortOrder.four_bounds g4 g14 g4 g2 (by exact @boundg4) (by exact @boundg14) (by exact @boundg4) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g14 g4 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed62r1t0e0 : Universal (edge g79) 31 :=
  PortOrder.by_crossing ([g79p1, g79p2, g79p6] : List (Rule (edge g79))).get ([a1] : List (PortOrder.Rule (edge g79))).get 31 15 (by decide) (by decide) (by decide)

theorem corner62r1t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 1 0) 31 :=
  ForestBudget.transport (E:=edge g79) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed62r1t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners62
