import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners61
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,9), (8,10), (8,11), (8,12), (13,8), (14,8), (15,0)]

def g1 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (10,0)]

def g2 : Edges 4 := []

def g3 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,0)]

def g4 : Edges 2 := []

def g5 : Edges 3 := [(2,0)]

def g6 : Edges 5 := []

theorem boundg5 : Universal (edge g5) 3 :=
  LeafCertificates.relabel g5 PortBatch.g117 ([2, 1, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg6 : Universal (edge g6) 5 :=
  linear g6 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g3p1 : Rule (edge g3) :=
  labelled_rule g3 g5 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2]).get
    3 5 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 1 := []

def g8 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,0)]

theorem boundg7 : Universal (edge g7) 1 :=
  LeafCertificates.relabel g7 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g8p0 : Rule (edge g8) :=
  labelled_rule g8 g7 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg7) (by exact @boundg6) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 11 :=
  by_window ([g8p0] : List (Rule (edge g8))).get 11 1 5 (by decide) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g7 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 11 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 14 :=
  by_window ([g3p1, g3p0] : List (Rule (edge g3))).get 14 1 5 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 2 :=
  LeafCertificates.relabel g4 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg1 : Universal (edge g1) 14 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    14 2 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g0p8 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g9 : Edges 15 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (7,10), (7,11), (12,7), (13,7), (14,0)]

def g10 : Edges 0 := []

def g11 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (9,0)]

def g12 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (7,0)]

noncomputable def middle0grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g12) 11 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g12) middle0grade 11 2 8 {1}
    [(0,1,false,0), (6,1,false,0), (7,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g12) (edge g7) middle0grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 8 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g13 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,0)]

theorem boundg13 : Universal (edge g13) 9 :=
  LeafCertificates.relabel g13 PortBatch.g114 ([0, 1, 3, 4, 5, 2, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg10 : Universal (edge g10) 0 :=
  LeafCertificates.relabel g10 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g13 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg13) (by exact @boundg10) (by decide) (by decide)

def g14 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (5,0)]

theorem boundg14 : Universal (edge g14) 9 :=
  LeafCertificates.relabel g14 PortBatch.g290 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g7 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 9 (by exact @boundg7) (by exact @boundg14) (by decide) (by decide)

def g15 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,0)]

theorem boundg15 : Universal (edge g15) 10 :=
  LeafCertificates.relabel g15 PortBatch.g298 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

def g12p6 : Rule (edge g12) :=
  labelled_rule g12 g10 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 10 (by exact @boundg10) (by exact @boundg15) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 11 :=
  ScoreSeed.by_scores ([g12p2, g12p0, g12p6] : List (Rule (edge g12))).get 11 2 8 (by decide) middle0

theorem boundg11 : Universal (edge g11) 11 :=
  combine_pieces g11 g12 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    11 2 (by exact @boundg12) (by exact @boundg4) (by decide) (by decide)

def g9p7 : Rule (edge g9) :=
  labelled_rule g9 g11 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg11) (by exact @boundg2) (by decide) (by decide)

def g16 : Edges 14 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (7,10), (11,7), (12,7), (13,0)]

noncomputable def middle1grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g16) 21 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g16) middle1grade 21 10 14 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (7,0,true,0), (11,7,false,0), (12,7,false,0), (4,1,true,0), (13,0,false,0), (5,1,true,0), (6,1,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g16) (edge g7) middle1grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 14 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g17 : Edges 3 := []

theorem boundg17 : Universal (edge g17) 3 :=
  LeafCertificates.relabel g17 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g16p7 : Rule (edge g16) :=
  labelled_rule g16 g11 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9]).get
    11 3 (by exact @boundg11) (by exact @boundg17) (by decide) (by decide)

def g18 : Edges 12 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,7), (6,8), (6,9), (10,6), (11,6)]

def g19 : Edges 6 := [(0,1), (0,2), (0,3), (4,0), (5,0)]

theorem boundg19 : Universal (edge g19) 9 :=
  LeafCertificates.relabel g19 PortBatch.g379 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg18 : Universal (edge g18) 15 :=
  combine_pieces g18 g14 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 9 (by exact @boundg14) (by exact @boundg19) (by decide) (by decide)

def g16p0 : Rule (edge g16) :=
  labelled_rule g16 g7 g18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 15 (by exact @boundg7) (by exact @boundg18) (by decide) (by decide)

def g20 : Edges 13 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (10,7), (11,7), (12,0)]

noncomputable def middle2grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g20) 18 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g20) middle2grade 18 8 12 {7}
    [(0,7,false,0), (10,7,false,0), (11,7,false,0), (1,0,true,0), (2,1,true,0), (6,1,false,0), (12,0,false,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g20) (edge g7) middle2grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20p7 : Rule (edge g20) :=
  labelled_rule g20 g11 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9]).get
    11 2 (by exact @boundg11) (by exact @boundg4) (by decide) (by decide)

def g21 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,7), (6,8), (9,6), (10,6)]

def g22 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg22 : Universal (edge g22) 7 :=
  LeafCertificates.relabel g22 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  combine_pieces g21 g14 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg14) (by exact @boundg22) (by decide) (by decide)

def g20p0 : Rule (edge g20) :=
  labelled_rule g20 g7 g21 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg7) (by exact @boundg21) (by decide) (by decide)

def g23 : Edges 12 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (9,7), (10,7), (11,0)]

def g24 : Edges 7 := [(0,2), (2,3), (4,2), (5,2), (6,0)]

def g25 : Edges 6 := [(0,1), (1,2), (3,1), (4,1), (5,0)]

theorem boundg25 : Universal (edge g25) 8 :=
  LeafCertificates.relabel g25 PortPilot.g62 ([0, 1, 4, 2, 3, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

theorem boundg24 : Universal (edge g24) 8 :=
  combine_pieces g24 g25 g7 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg25) (by exact @boundg7) (by decide) (by decide)

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g24 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg24) (by exact @boundg2) (by decide) (by decide)

def g23p7 : Rule (edge g23) :=
  labelled_rule g23 g11 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg11) (by exact @boundg7) (by decide) (by decide)

def g26 : Edges 11 := [(0,1), (0,6), (1,2), (1,3), (1,4), (5,1), (6,7), (8,6), (9,6), (10,0)]

noncomputable def middle3grade : Fin 11 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g26) 15 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g26) middle3grade 15 7 9 {1}
    [(0,1,false,0), (2,1,true,0), (6,0,true,0), (8,6,false,0), (9,6,false,0), (5,1,false,0), (10,0,false,0), (3,1,true,0), (4,1,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g26) (edge g7) middle3grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 9 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g27 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,1), (8,0)]

theorem boundg27 : Universal (edge g27) 9 :=
  combine_pieces g27 g13 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg13) (by exact @boundg4) (by decide) (by decide)

def g26p6 : Rule (edge g26) :=
  labelled_rule g26 g27 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @boundg27) (by exact @boundg7) (by decide) (by decide)

def g28 : Edges 9 := [(0,1), (0,2), (0,3), (4,0), (5,6), (7,5), (8,5)]

theorem boundg28 : Universal (edge g28) 10 :=
  LeafCertificates.relabel g28 PortBatch.g361 ([2, 3, 4, 5, 6, 0, 1, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

def g26p0 : Rule (edge g26) :=
  labelled_rule g26 g7 g28 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg7) (by exact @boundg28) (by decide) (by decide)

def g26p1 : Rule (edge g26) :=
  labelled_rule g26 g24 g17 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg24) (by exact @boundg17) (by decide) (by decide)

def g29 : Edges 10 := [(0,1), (0,5), (1,2), (1,3), (4,1), (5,6), (7,5), (8,5), (9,0)]

noncomputable def middle4grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g29) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g29) middle4grade 14 6 8 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (7,5,false,0), (8,5,false,0), (4,1,false,0), (9,0,false,0), (3,1,true,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g29) (edge g7) middle4grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g30 : Edges 8 := [(0,1), (1,2), (1,3), (4,1), (7,0)]

def g31 : Edges 6 := [(0,1), (1,2), (1,3), (4,1), (5,0)]

theorem boundg31 : Universal (edge g31) 7 :=
  LeafCertificates.relabel g31 PortBatch.g116 ([0, 1, 3, 4, 2, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem boundg30 : Universal (edge g30) 8 :=
  combine_pieces g30 g31 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    7 2 (by exact @boundg31) (by exact @boundg4) (by decide) (by decide)

def g29p5 : Rule (edge g29) :=
  labelled_rule g29 g30 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg30) (by exact @boundg7) (by decide) (by decide)

def g32 : Edges 8 := [(0,1), (0,2), (3,0), (4,5), (6,4), (7,4)]

theorem boundg32 : Universal (edge g32) 9 :=
  LeafCertificates.relabel g32 PortBatch.g443 ([2, 3, 4, 5, 0, 1, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg443) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g7 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg7) (by exact @boundg32) (by decide) (by decide)

def g33 : Edges 9 := [(0,1), (0,4), (1,2), (3,1), (4,5), (6,4), (7,4), (8,0)]

theorem boundg33 : Universal (edge g33) 12 :=
  LeafCertificates.relabel g33 PortBatch.g102 ([2, 0, 8, 1, 3, 6, 4, 5, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg102) (by decide)

def g29p2 : Rule (edge g29) :=
  labelled_rule g29 g33 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg33) (by exact @boundg10) (by decide) (by decide)

def g34 : Edges 9 := [(0,1), (0,4), (1,2), (1,3), (4,5), (6,4), (7,4), (8,0)]

noncomputable def middle5grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g34) 12 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g34) middle5grade 12 5 7 {1}
    [(0,1,false,0), (4,0,true,0), (6,4,false,0), (7,4,false,0), (2,1,true,0), (8,0,false,0), (3,1,true,0), (5,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g34) (edge g7) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g35 : Edges 7 := [(0,1), (1,2), (1,3), (6,0)]

def g36 : Edges 5 := [(0,1), (1,2), (1,3), (4,0)]

theorem boundg36 : Universal (edge g36) 6 :=
  LeafCertificates.relabel g36 PortBatch.g245 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg35 : Universal (edge g35) 7 :=
  combine_pieces g35 g36 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    6 2 (by exact @boundg36) (by exact @boundg4) (by decide) (by decide)

def g34p4 : Rule (edge g34) :=
  labelled_rule g34 g35 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg35) (by exact @boundg7) (by decide) (by decide)

def g37 : Edges 7 := [(0,1), (0,2), (3,4), (5,3), (6,3)]

theorem boundg37 : Universal (edge g37) 8 :=
  LeafCertificates.relabel g37 PortBatch.g391 ([0, 5, 6, 1, 4, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g7 g37 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 8 (by exact @boundg7) (by exact @boundg37) (by decide) (by decide)

def g38 : Edges 8 := [(0,1), (0,3), (1,2), (3,4), (5,3), (6,3), (7,0)]

theorem boundg38 : Universal (edge g38) 10 :=
  LeafCertificates.relabel g38 PortPilot.g13 ([1, 0, 7, 2, 5, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortPilot.boundg13) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g38 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg38) (by exact @boundg10) (by decide) (by decide)

def g39 : Edges 8 := [(0,1), (0,4), (1,2), (1,3), (4,5), (6,4), (7,0)]

def g40 : Edges 5 := [(0,1), (1,2), (3,1), (4,0)]

theorem boundg40 : Universal (edge g40) 5 :=
  LeafCertificates.relabel g40 PortPilot.g20 ([0, 1, 3, 2, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g40 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg40) (by exact @boundg4) (by decide) (by decide)

def g41 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,3), (6,0)]

theorem boundg41 : Universal (edge g41) 8 :=
  LeafCertificates.relabel g41 PortPilot.g19 ([1, 0, 6, 2, 4, 3, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg19) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g41 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg41) (by exact @boundg10) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 10 :=
  by_window ([g39p1, g39p2] : List (Rule (edge g39))).get 10 5 0 (by decide) (by decide)

def g34p6 : Rule (edge g34) :=
  labelled_rule g34 g10 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg39) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 12 :=
  ScoreSeed.by_scores ([g34p4, g34p0, g34p2, g34p6] : List (Rule (edge g34))).get 12 5 7 (by decide) middle5

def g29p4 : Rule (edge g29) :=
  labelled_rule g29 g10 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg34) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 14 :=
  ScoreSeed.by_scores ([g29p5, g29p0, g29p2, g29p4] : List (Rule (edge g29))).get 14 6 8 (by decide) middle4

def g26p2 : Rule (edge g26) :=
  labelled_rule g26 g29 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg29) (by exact @boundg10) (by decide) (by decide)

def g42 : Edges 10 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (7,5), (8,5), (9,0)]

noncomputable def middle6grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g42) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g42) middle6grade 14 6 8 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (7,5,false,0), (8,5,false,0), (3,1,true,0), (9,0,false,0), (4,1,true,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g42) (edge g7) middle6grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g43 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (7,0)]

def g44 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg44 : Universal (edge g44) 8 :=
  LeafCertificates.relabel g44 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg43 : Universal (edge g43) 8 :=
  combine_pieces g43 g44 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    8 2 (by exact @boundg44) (by exact @boundg4) (by decide) (by decide)

def g42p5 : Rule (edge g42) :=
  labelled_rule g42 g43 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg43) (by exact @boundg7) (by decide) (by decide)

def g45 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (6,4), (7,4)]

def g46 : Edges 4 := [(0,1), (0,2), (0,3)]

def g47 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg46 : Universal (edge g46) 6 :=
  LeafCertificates.relabel g46 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg47 : Universal (edge g47) 5 :=
  LeafCertificates.relabel g47 PortPilot.g16 ([0, 3, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg45 : Universal (edge g45) 9 :=
  combine_pieces g45 g46 g47 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 5 (by exact @boundg46) (by exact @boundg47) (by decide) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g7 g45 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg7) (by exact @boundg45) (by decide) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g34 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg34) (by exact @boundg10) (by decide) (by decide)

def g48 : Edges 9 := [(0,1), (0,5), (1,2), (1,3), (1,4), (5,6), (7,5), (8,0)]

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g40 g17 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg40) (by exact @boundg17) (by decide) (by decide)

def g49 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (6,0)]

theorem boundg49 : Universal (edge g49) 8 :=
  LeafCertificates.relabel g49 PortBatch.g304 ([0, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g48p5 : Rule (edge g48) :=
  labelled_rule g48 g49 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg49) (by exact @boundg7) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 11 :=
  by_window ([g48p1, g48p5] : List (Rule (edge g48))).get 11 5 1 (by decide) (by decide)

def g42p7 : Rule (edge g42) :=
  labelled_rule g42 g10 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg10) (by exact @boundg48) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 14 :=
  ScoreSeed.by_scores ([g42p5, g42p0, g42p2, g42p7] : List (Rule (edge g42))).get 14 6 8 (by decide) middle6

def g26p5 : Rule (edge g26) :=
  labelled_rule g26 g10 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg42) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 15 :=
  ScoreSeed.by_scores ([g26p6, g26p0, g26p1, g26p2, g26p5] : List (Rule (edge g26))).get 15 7 9 (by decide) middle3

def g23p2 : Rule (edge g23) :=
  labelled_rule g23 g26 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg26) (by exact @boundg10) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 16 :=
  by_window ([g23p1, g23p7, g23p2] : List (Rule (edge g23))).get 16 8 0 (by decide) (by decide)

def g20p8 : Rule (edge g20) :=
  labelled_rule g20 g23 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg23) (by exact @boundg10) (by decide) (by decide)

def g50 : Edges 8 := [(0,2), (2,3), (2,4), (5,2), (6,2), (7,0)]

theorem boundg50 : Universal (edge g50) 10 :=
  LeafCertificates.relabel g50 PortBatch.g100 ([1, 0, 2, 5, 6, 3, 4, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg100) (by decide)

def g20p1 : Rule (edge g20) :=
  labelled_rule g20 g50 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg50) (by exact @boundg2) (by decide) (by decide)

def g51 : Edges 12 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (10,7), (11,0)]

def g52 : Edges 7 := [(0,2), (2,3), (2,4), (5,2), (6,0)]

theorem boundg52 : Universal (edge g52) 7 :=
  LeafCertificates.relabel g52 PortBatch.g470 ([1, 4, 0, 5, 6, 3, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg470) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g52 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @boundg52) (by exact @boundg2) (by decide) (by decide)

def g53 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (8,0)]

theorem boundg53 : Universal (edge g53) 11 :=
  combine_pieces g53 g12 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7]).get
    11 1 (by exact @boundg12) (by exact @boundg7) (by decide) (by decide)

def g51p7 : Rule (edge g51) :=
  labelled_rule g51 g53 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8]).get
    11 2 (by exact @boundg53) (by exact @boundg4) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 17 :=
  by_window ([g51p1, g51p7] : List (Rule (edge g51))).get 17 7 2 (by decide) (by decide)

def g20p10 : Rule (edge g20) :=
  labelled_rule g20 g10 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg51) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 18 :=
  ScoreSeed.by_scores ([g20p7, g20p0, g20p8, g20p1, g20p10] : List (Rule (edge g20))).get 18 8 12 (by decide) middle2

def g16p8 : Rule (edge g16) :=
  labelled_rule g16 g20 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg20) (by exact @boundg10) (by decide) (by decide)

def g54 : Edges 13 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (7,10), (11,7), (12,0)]

def g55 : Edges 8 := [(0,2), (2,3), (2,4), (2,5), (6,2), (7,0)]

theorem boundg55 : Universal (edge g55) 9 :=
  LeafCertificates.relabel g55 PortBatch.g232 ([1, 0, 2, 4, 5, 6, 3, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg232) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g55 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 4 (by exact @boundg55) (by exact @boundg2) (by decide) (by decide)

def g54p8 : Rule (edge g54) :=
  labelled_rule g54 g51 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg51) (by exact @boundg10) (by decide) (by decide)

def g54p7 : Rule (edge g54) :=
  labelled_rule g54 g53 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8]).get
    11 3 (by exact @boundg53) (by exact @boundg17) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 20 :=
  by_window ([g54p1, g54p8, g54p7] : List (Rule (edge g54))).get 20 9 0 (by decide) (by decide)

def g16p11 : Rule (edge g16) :=
  labelled_rule g16 g10 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg10) (by exact @boundg54) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 21 :=
  ScoreSeed.by_scores ([g16p7, g16p0, g16p8, g16p11] : List (Rule (edge g16))).get 21 10 14 (by decide) middle1

def g9p8 : Rule (edge g9) :=
  labelled_rule g9 g16 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg16) (by exact @boundg10) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 25 :=
  by_window ([g9p7, g9p8] : List (Rule (edge g9))).get 25 11 0 (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g9 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    25 0 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem fixed61r0t0e0 : Universal (edge g0) 29 :=
  by_window ([g0p8, g0p2] : List (Rule (edge g0))).get 29 14 0 (by decide) (by decide)

theorem corner61r0t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed61r0t0e0)

def g56 : Edges 17 := [(0,1), (0,8), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,9), (8,10), (8,11), (8,12), (13,8), (14,8), (15,0), (16,0)]

def g57 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (10,0), (11,0)]

def g58 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,0), (9,0)]

def g59 : Edges 4 := [(2,0), (3,0)]

theorem boundg59 : Universal (edge g59) 4 :=
  LeafCertificates.relabel g59 PortBatch.g550 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g59 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @boundg59) (by exact @boundg6) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g4 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 11 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 15 :=
  by_window ([g58p1, g58p0] : List (Rule (edge g58))).get 15 2 5 (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 15 :=
  combine_pieces g57 g58 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9]).get
    15 2 (by exact @boundg58) (by exact @boundg4) (by decide) (by decide)

def g56p8 : Rule (edge g56) :=
  labelled_rule g56 g57 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 4 (by exact @boundg57) (by exact @boundg2) (by decide) (by decide)

def g60 : Edges 16 := [(0,1), (0,7), (1,2), (1,3), (1,4), (1,5), (6,1), (7,8), (7,9), (7,10), (7,11), (12,7), (13,7), (14,0), (15,0)]

def g61 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (9,0), (10,0)]

def g62 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (7,0), (8,0)]

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g59 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg59) (by exact @boundg2) (by decide) (by decide)

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g4 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 13 :=
  by_window ([g62p1, g62p0] : List (Rule (edge g62))).get 13 2 4 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 13 :=
  combine_pieces g61 g62 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    13 2 (by exact @boundg62) (by exact @boundg4) (by decide) (by decide)

def g60p7 : Rule (edge g60) :=
  labelled_rule g60 g61 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 4 (by exact @boundg61) (by exact @boundg2) (by decide) (by decide)

def g63 : Edges 15 := [(0,1), (0,6), (1,2), (1,3), (1,4), (5,1), (6,7), (6,8), (6,9), (6,10), (11,6), (12,6), (13,0), (14,0)]

def g64 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,1), (8,0), (9,0)]

def g65 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,0), (7,0)]

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g59 g17 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg59) (by exact @boundg17) (by decide) (by decide)

def g66 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

theorem boundg66 : Universal (edge g66) 7 :=
  LeafCertificates.relabel g66 PortPilot.g3 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g4 g66 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 7 (by exact @boundg4) (by exact @boundg66) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 11 :=
  by_window ([g65p1, g65p0] : List (Rule (edge g65))).get 11 2 3 (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 11 :=
  combine_pieces g64 g65 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    11 2 (by exact @boundg65) (by exact @boundg4) (by decide) (by decide)

def g63p6 : Rule (edge g63) :=
  labelled_rule g63 g64 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg64) (by exact @boundg2) (by decide) (by decide)

def g67 : Edges 14 := [(0,1), (0,5), (1,2), (1,3), (4,1), (5,6), (5,7), (5,8), (5,9), (10,5), (11,5), (12,0), (13,0)]

def g68 : Edges 9 := [(0,1), (1,2), (1,3), (4,1), (7,0), (8,0)]

def g69 : Edges 7 := [(0,1), (1,2), (1,3), (4,1), (5,0), (6,0)]

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g59 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg59) (by exact @boundg4) (by decide) (by decide)

def g70 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg70 : Universal (edge g70) 5 :=
  LeafCertificates.relabel g70 g47 ([0, 2, 3, 1]).get true (by decide) (by decide) (by exact @boundg47) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g4 g70 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg70) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 9 :=
  by_window ([g69p1, g69p0] : List (Rule (edge g69))).get 9 2 2 (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 9 :=
  combine_pieces g68 g69 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    9 2 (by exact @boundg69) (by exact @boundg4) (by decide) (by decide)

def g67p5 : Rule (edge g67) :=
  labelled_rule g67 g68 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg68) (by exact @boundg2) (by decide) (by decide)

def g71 : Edges 11 := [(0,2), (2,3), (2,4), (2,5), (2,6), (7,2), (8,2), (9,0), (10,0)]

def g72 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (6,1), (7,1), (8,0), (9,0)]

def g73 : Edges 5 := [(3,0), (4,0)]

def g74 : Edges 3 := [(1,0), (2,0)]

theorem boundg74 : Universal (edge g74) 4 :=
  LeafCertificates.relabel g74 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg73 : Universal (edge g73) 5 :=
  combine_pieces g73 g74 g4 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    4 2 (by exact @boundg74) (by exact @boundg4) (by decide) (by decide)

def g72p1 : Rule (edge g72) :=
  labelled_rule g72 g73 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg73) (by exact @boundg2) (by decide) (by decide)

def g75 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,0)]

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g4 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 11 :=
  by_window ([g75p0] : List (Rule (edge g75))).get 11 2 4 (by decide) (by decide)

def g72p0 : Rule (edge g72) :=
  labelled_rule g72 g4 g75 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 11 (by exact @boundg4) (by exact @boundg75) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 16 :=
  by_window ([g72p1, g72p0] : List (Rule (edge g72))).get 16 2 4 (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 16 :=
  combine_pieces g71 g72 g7 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @boundg72) (by exact @boundg7) (by decide) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g71 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg71) (by exact @boundg4) (by decide) (by decide)

def g76 : Edges 13 := [(0,1), (0,5), (1,2), (1,3), (4,1), (5,6), (5,7), (5,8), (9,5), (10,5), (11,0), (12,0)]

def g76p5 : Rule (edge g76) :=
  labelled_rule g76 g68 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 3 (by exact @boundg68) (by exact @boundg17) (by decide) (by decide)

def g77 : Edges 12 := [(0,1), (0,4), (1,2), (3,1), (4,5), (4,6), (4,7), (8,4), (9,4), (10,0), (11,0)]

def g78 : Edges 8 := [(0,1), (1,2), (3,1), (6,0), (7,0)]

def g79 : Edges 6 := [(0,1), (1,2), (3,1), (4,0), (5,0)]

theorem boundg79 : Universal (edge g79) 7 :=
  LeafCertificates.relabel g79 PortBatch.g333 ([0, 1, 3, 2, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg333) (by decide)

theorem boundg78 : Universal (edge g78) 8 :=
  combine_pieces g78 g79 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    7 2 (by exact @boundg79) (by exact @boundg4) (by decide) (by decide)

def g77p4 : Rule (edge g77) :=
  labelled_rule g77 g78 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @boundg78) (by exact @boundg17) (by decide) (by decide)

def g80 : Edges 10 := [(0,2), (2,3), (2,4), (2,5), (6,2), (7,2), (8,0), (9,0)]

def g81 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,1), (6,1), (7,0), (8,0)]

noncomputable def middle7grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g81) 13 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g81) middle7grade 13 2 8 {1}
    [(0,1,false,0), (5,1,false,0), (6,1,false,0), (7,0,false,0), (8,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g81) (edge g7) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g4 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg4) (by exact @boundg19) (by decide) (by decide)

def g82 : Edges 8 := [(0,1), (1,2), (1,3), (4,1), (5,1), (6,0), (7,0)]

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g73 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg73) (by exact @boundg4) (by decide) (by decide)

def g83 : Edges 7 := [(0,1), (1,2), (3,1), (4,1), (5,0), (6,0)]

noncomputable def middle8grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g83) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g83) middle8grade 9 4 4 {1}
    [(0,1,false,0), (3,1,false,0), (4,1,false,0), (5,0,false,0), (6,0,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g83) (edge g7) middle8grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83p1 : Rule (edge g83) :=
  labelled_rule g83 g73 g7 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg73) (by exact @boundg7) (by decide) (by decide)

def g83p0 : Rule (edge g83) :=
  labelled_rule g83 g4 g47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg47) (by decide) (by decide)

def g83p3 : Rule (edge g83) :=
  labelled_rule g83 g10 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg79) (by decide) (by decide)

def g84 : Edges 6 := [(0,1), (2,1), (3,1), (4,0), (5,0)]

theorem boundg84 : Universal (edge g84) 8 :=
  LeafCertificates.relabel g84 PortBatch.g810 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

def g83p2 : Rule (edge g83) :=
  labelled_rule g83 g84 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg84) (by exact @boundg10) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 9 :=
  ScoreSeed.by_scores ([g83p1, g83p0, g83p3, g83p2] : List (Rule (edge g83))).get 9 4 4 (by decide) middle8

def g82p2 : Rule (edge g82) :=
  labelled_rule g82 g83 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg83) (by exact @boundg10) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 11 :=
  by_window ([g82p1, g82p2] : List (Rule (edge g82))).get 11 5 0 (by decide) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g82 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg82) (by exact @boundg10) (by decide) (by decide)

def g81p5 : Rule (edge g81) :=
  labelled_rule g81 g10 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg10) (by exact @boundg65) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 13 :=
  ScoreSeed.by_scores ([g81p0, g81p2, g81p5] : List (Rule (edge g81))).get 13 2 8 (by decide) middle7

theorem boundg80 : Universal (edge g80) 13 :=
  combine_pieces g80 g81 g7 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg81) (by exact @boundg7) (by decide) (by decide)

def g77p1 : Rule (edge g77) :=
  labelled_rule g77 g80 g7 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg80) (by exact @boundg7) (by decide) (by decide)

def g85 : Edges 11 := [(0,1), (0,3), (2,1), (3,4), (3,5), (3,6), (7,3), (8,3), (9,0), (10,0)]

noncomputable def middle9grade : Fin 11 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g85) 15 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g85) middle9grade 15 2 8 {3}
    [(0,3,false,0), (1,0,true,0), (4,3,true,0), (7,3,false,0), (8,3,false,0), (2,1,false,0), (9,0,false,0), (10,0,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g85) (edge g7) middle9grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g86 : Edges 8 := [(1,0), (2,3), (2,4), (2,5), (6,2), (7,2)]

theorem boundg86 : Universal (edge g86) 9 :=
  LeafCertificates.relabel g86 PortBatch.g413 ([1, 0, 3, 2, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg413) (by decide)

def g85p0 : Rule (edge g85) :=
  labelled_rule g85 g4 g86 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg4) (by exact @boundg86) (by decide) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g80 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg80) (by exact @boundg10) (by decide) (by decide)

def g87 : Edges 10 := [(0,1), (0,3), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0), (9,0)]

def g88 : Edges 7 := [(1,0), (2,3), (2,4), (2,5), (6,2)]

theorem boundg88 : Universal (edge g88) 7 :=
  LeafCertificates.relabel g88 PortPilot.g9 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g87p0 : Rule (edge g87) :=
  labelled_rule g87 g4 g88 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg4) (by exact @boundg88) (by decide) (by decide)

def g89 : Edges 6 := [(0,1), (2,1), (4,0), (5,0)]

def g90 : Edges 5 := [(0,1), (2,1), (3,0), (4,0)]

theorem boundg90 : Universal (edge g90) 5 :=
  LeafCertificates.relabel g90 PortBatch.g358 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg89 : Universal (edge g89) 6 :=
  combine_pieces g89 g90 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4]).get
    5 1 (by exact @boundg90) (by exact @boundg7) (by decide) (by decide)

def g87p3 : Rule (edge g87) :=
  labelled_rule g87 g89 g17 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @boundg89) (by exact @boundg17) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 13 :=
  by_window ([g87p0, g87p3] : List (Rule (edge g87))).get 13 2 3 (by decide) (by decide)

def g85p7 : Rule (edge g85) :=
  labelled_rule g85 g10 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg10) (by exact @boundg87) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 15 :=
  ScoreSeed.by_scores ([g85p0, g85p1, g85p7] : List (Rule (edge g85))).get 15 2 8 (by decide) middle9

def g77p2 : Rule (edge g77) :=
  labelled_rule g77 g85 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg85) (by exact @boundg10) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 16 :=
  by_window ([g77p4, g77p1, g77p2] : List (Rule (edge g77))).get 16 8 0 (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g77 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg77) (by exact @boundg10) (by decide) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g80 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg80) (by exact @boundg4) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 18 :=
  by_window ([g76p5, g76p2, g76p1] : List (Rule (edge g76))).get 18 9 0 (by decide) (by decide)

def g67p6 : Rule (edge g67) :=
  labelled_rule g67 g76 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg76) (by exact @boundg10) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 20 :=
  by_window ([g67p5, g67p1, g67p6] : List (Rule (edge g67))).get 20 9 0 (by decide) (by decide)

def g63p2 : Rule (edge g63) :=
  labelled_rule g63 g67 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg67) (by exact @boundg10) (by decide) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g71 g17 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg71) (by exact @boundg17) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 23 :=
  by_window ([g63p6, g63p2, g63p1] : List (Rule (edge g63))).get 23 11 0 (by decide) (by decide)

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g63 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg63) (by exact @boundg10) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 27 :=
  by_window ([g60p7, g60p2] : List (Rule (edge g60))).get 27 13 0 (by decide) (by decide)

def g56p2 : Rule (edge g56) :=
  labelled_rule g56 g60 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    27 0 (by exact @boundg60) (by exact @boundg10) (by decide) (by decide)

theorem fixed61r1t0e0 : Universal (edge g56) 31 :=
  by_window ([g56p8, g56p2] : List (Rule (edge g56))).get 31 15 0 (by decide) (by decide)

theorem corner61r1t0e0 : Universal (PendantPivot.Growth (edge g0) 0 true 1 0) 31 :=
  ForestBudget.transport (E:=edge g56) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed61r1t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners61
