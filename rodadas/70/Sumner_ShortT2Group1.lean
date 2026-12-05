import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group1
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (9,0), (9,10), (9,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg0at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg0at32mid : PortOrder.Middle (edge g1) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) targetg0at32grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,false,0), (7,6,false,0), (8,6,false,0), (15,12,true,0), (10,9,true,0), (11,9,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) targetg0at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 17 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g4 : Edges 0 := []

def g5 : Edges 4 := [(0,1), (2,1), (3,1)]

def g6 : Edges 13 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g7 : Edges 4 := [(1,0), (2,0), (3,0)]

def g8 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg7 : Universal (edge g7) 6 :=
  LeafCertificates.relabel g7 g5 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

def g9 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g10 : Edges 3 := [(0,1), (0,2)]

theorem boundg9 : Universal (edge g9) 8 :=
  LeafCertificates.relabel g9 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg8 : Universal (edge g8) 10 :=
  combine_pieces g8 g9 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 14 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 18 :=
  combine_pieces g3 g5 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g11 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g12 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g13 : Edges 3 := [(1,0), (2,0)]

def g14 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g15 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g16 : Edges 2 := []

def g17 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 g10 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg17 : Universal (edge g17) 7 :=
  LeafCertificates.relabel g17 PendantCases.g477 ([4, 1, 0, 2, 3, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg477) (by decide)

def g15p5 : Rule (edge g15) :=
  labelled_rule g15 g13 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg13) (by exact @boundg17) (by decide) (by decide)

def g18 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g19 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg19 : Universal (edge g19) 6 :=
  LeafCertificates.relabel g19 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g18p4 : Rule (edge g18) :=
  labelled_rule g18 g13 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg19) (by decide) (by decide)

def g20 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg16 : Universal (edge g16) 2 :=
  LeafCertificates.relabel g16 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg20 : Universal (edge g20) 10 :=
  LeafCertificates.relabel g20 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g16 g20 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg16) (by exact @boundg20) (by decide) (by decide)

def g21 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g22 : Edges 2 := [(1,0)]

theorem boundg22 : Universal (edge g22) 2 :=
  LeafCertificates.relabel g22 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g21p4 : Rule (edge g21) :=
  labelled_rule g21 g22 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg22) (by exact @boundg19) (by decide) (by decide)

def g23 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g24 : Edges 5 := [(1,0), (2,1)]

theorem boundg24 : Universal (edge g24) 5 :=
  LeafCertificates.relabel g24 PortBatch.g393 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g23p3 : Rule (edge g23) :=
  labelled_rule g23 g22 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg22) (by exact @boundg24) (by decide) (by decide)

def g25 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg25 : Universal (edge g25) 8 :=
  LeafCertificates.relabel g25 PortBatch.g119 ([2, 1, 3, 4, 0, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g2 g25 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg2) (by exact @boundg25) (by decide) (by decide)

def g26 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg26 : Universal (edge g26) 9 :=
  LeafCertificates.relabel g26 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g23p7 : Rule (edge g23) :=
  labelled_rule g23 g4 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg4) (by exact @boundg26) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 10 :=
  by_window ([g23p3, g23p1, g23p7] : List (Rule (edge g23))).get 10 0 5 (by decide) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g4 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 12 :=
  by_window ([g21p4, g21p2] : List (Rule (edge g21))).get 12 0 6 (by decide) (by decide)

def g18p8 : Rule (edge g18) :=
  labelled_rule g18 g4 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 14 :=
  by_window ([g18p4, g18p1, g18p8] : List (Rule (edge g18))).get 14 0 6 (by decide) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g4 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

def g27 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g27p5 : Rule (edge g27) :=
  labelled_rule g27 g4 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg17) (by decide) (by decide)

def g28 : Edges 3 := []

def g29 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg28 : Universal (edge g28) 3 :=
  LeafCertificates.relabel g28 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg29 : Universal (edge g29) 6 :=
  LeafCertificates.relabel g29 g7 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g28 g29 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg28) (by exact @boundg29) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 12 :=
  by_window ([g27p5, g27p1] : List (Rule (edge g27))).get 12 0 6 (by decide) (by decide)

def g15p8 : Rule (edge g15) :=
  labelled_rule g15 g16 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg16) (by exact @boundg27) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 16 :=
  by_window ([g15p5, g15p2, g15p8] : List (Rule (edge g15))).get 16 0 7 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 16 :=
  combine_pieces g14 g15 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g4 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

def g30 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg30 : Universal (edge g30) 12 :=
  combine_pieces g30 g27 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg27) (by exact @boundg16) (by decide) (by decide)

def g12p8 : Rule (edge g12) :=
  labelled_rule g12 g13 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg13) (by exact @boundg30) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 24 :=
  by_window ([g12p5, g12p8] : List (Rule (edge g12))).get 24 0 12 (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 24 :=
  combine_pieces g11 g12 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g4 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

def g31 : Edges 14 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9)]

def g32 : Edges 12 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9)]

def g33 : Edges 12 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (9,0), (9,10), (9,11)]

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g33) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g33) middle0grade 20 8 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (9,0,false,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g33) (edge g2) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g34 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,8)]

theorem boundg34 : Universal (edge g34) 12 :=
  combine_pieces g34 g27 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 4 (by exact @boundg27) (by exact @boundg13) (by decide) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g4 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

def g35 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8)]

def g36 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg36 : Universal (edge g36) 8 :=
  LeafCertificates.relabel g36 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg35 : Universal (edge g35) 12 :=
  combine_pieces g35 g5 g36 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg5) (by exact @boundg36) (by decide) (by decide)

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g35 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg35) (by exact @boundg4) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 20 :=
  ScoreSeed.by_scores ([g32p0, g32p1] : List (Rule (edge g32))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g32) (E:=edge g33) (by decide) middle0 (by decide))

theorem boundg31 : Universal (edge g31) 20 :=
  combine_pieces g31 g32 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @boundg32) (by exact @boundg16) (by decide) (by decide)

def g0p12 : Rule (edge g0) :=
  labelled_rule g0 g13 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg31) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  ScoreSeed.by_scores ([g0p1, g0p0, g0p12] : List (Rule (edge g0))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) targetg0at32mid (by decide))

theorem fixed20s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 2 false) 32 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def cell20s0 : ShortWindow.Cell := ⟨20,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 2 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site020Labels ForkSavingsGroup1.site020Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed20s0)⟩

theorem fixed21s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 2 false) 32 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def cell21s0 : ShortWindow.Cell := ⟨21,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 6 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site021Labels ForkSavingsGroup1.site021Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed21s0)⟩

def g37 : Edges 18 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g38 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (9,0), (9,10), (9,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg37at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg37at32mid : PortOrder.Middle (edge g38) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g38) targetg37at32grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,false,0), (7,6,false,0), (8,6,false,0), (15,12,true,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g38) (edge g2) targetg37at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g39 : Edges 17 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g40 : Edges 13 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g41 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g42 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg41 : Universal (edge g41) 10 :=
  combine_pieces g41 g42 g10 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg42) (by exact @boundg10) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 14 :=
  combine_pieces g40 g7 g41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg7) (by exact @boundg41) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 18 :=
  combine_pieces g39 g5 g40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg5) (by exact @boundg40) (by decide) (by decide)

def g37p1 : Rule (edge g37) :=
  labelled_rule g37 g39 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg39) (by exact @boundg4) (by decide) (by decide)

def g43 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g44 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g45 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g46 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g46p5 : Rule (edge g46) :=
  labelled_rule g46 g10 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg10) (by exact @boundg17) (by decide) (by decide)

def g46p8 : Rule (edge g46) :=
  labelled_rule g46 g4 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg30) (by decide) (by decide)

def g47 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg47 : Universal (edge g47) 10 :=
  LeafCertificates.relabel g47 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

def g46p1 : Rule (edge g46) :=
  labelled_rule g46 g28 g47 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg28) (by exact @boundg47) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 15 :=
  by_window ([g46p5, g46p8, g46p1] : List (Rule (edge g46))).get 15 0 7 (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 15 :=
  combine_pieces g45 g46 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg46) (by exact @boundg16) (by decide) (by decide)

def g44p5 : Rule (edge g44) :=
  labelled_rule g44 g4 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg4) (by exact @boundg45) (by decide) (by decide)

def g44p8 : Rule (edge g44) :=
  labelled_rule g44 g10 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg10) (by exact @boundg30) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 24 :=
  by_window ([g44p5, g44p8] : List (Rule (edge g44))).get 24 0 12 (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 24 :=
  combine_pieces g43 g44 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg44) (by exact @boundg13) (by decide) (by decide)

def g37p0 : Rule (edge g37) :=
  labelled_rule g37 g4 g43 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg43) (by decide) (by decide)

def g37p12 : Rule (edge g37) :=
  labelled_rule g37 g10 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg31) (by decide) (by decide)

theorem targetg37at32 : Universal (edge g37) 32 :=
  ScoreSeed.by_scores ([g37p1, g37p0, g37p12] : List (Rule (edge g37))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g37) (E:=edge g38) (by decide) targetg37at32mid (by decide))

theorem fixed20s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 2 true) 32 :=
  SingleCatalog.placed _ g37 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg37at32) (by decide)

def cell20s1 : ShortWindow.Cell := ⟨20,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 2 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site020Labels ForkSavingsGroup1.site020Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed20s1)⟩

theorem fixed21s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 2 true) 32 :=
  SingleCatalog.placed _ g37 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg37at32) (by decide)

def cell21s1 : ShortWindow.Cell := ⟨21,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 6 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site021Labels ForkSavingsGroup1.site021Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed21s1)⟩

def g48 : Edges 18 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g49 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg48at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg48at32mid : PortOrder.Middle (edge g49) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) targetg48at32grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,false,0), (7,6,true,0), (8,6,true,0), (15,12,true,0), (10,9,true,0), (11,9,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g2) targetg48at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 17 := [(0,8), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g51 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g52 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg52 : Universal (edge g52) 10 :=
  LeafCertificates.relabel g52 g8 ([0, 1, 2, 6, 7, 8, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg8) (by decide)

theorem boundg51 : Universal (edge g51) 14 :=
  combine_pieces g51 g7 g52 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg7) (by exact @boundg52) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 18 :=
  combine_pieces g50 g5 g51 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg5) (by exact @boundg51) (by decide) (by decide)

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g50 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg50) (by exact @boundg4) (by decide) (by decide)

def g53 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g54 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g55 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

theorem boundg55 : Universal (edge g55) 11 :=
  LeafCertificates.relabel g55 PendantCorners08.g56 ([0, 6, 7, 8, 9, 3, 4, 5, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg56) (by decide)

def g54p8 : Rule (edge g54) :=
  labelled_rule g54 g13 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg13) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g57 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

def g58 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

theorem boundg58 : Universal (edge g58) 9 :=
  LeafCertificates.relabel g58 PortBatch.g287 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg57 : Universal (edge g57) 9 :=
  combine_pieces g57 g58 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg58) (by exact @boundg16) (by decide) (by decide)

def g56p7 : Rule (edge g56) :=
  labelled_rule g56 g13 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg13) (by exact @boundg57) (by decide) (by decide)

def g56p5 : Rule (edge g56) :=
  labelled_rule g56 g2 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 16 (by exact @boundg2) (by exact @boundg15) (by decide) (by decide)

def g59 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g13 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg13) (by exact @boundg24) (by decide) (by decide)

def g60 : Edges 6 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

noncomputable def middle1grade : Fin 6 → ℕ := ([0, 0, 0, 4, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g60) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g60) middle1grade 9 4 4 {3}
    [(0,3,true,0), (4,3,true,0), (5,3,true,0), (1,0,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g60) (edge g2) middle1grade {3} ([0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g61 : Edges 5 := [(1,0), (2,3), (2,4)]

theorem boundg61 : Universal (edge g61) 5 :=
  LeafCertificates.relabel g61 PortPilot.g35 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g60p0 : Rule (edge g60) :=
  labelled_rule g60 g61 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg61) (by exact @boundg4) (by decide) (by decide)

def g60p3 : Rule (edge g60) :=
  labelled_rule g60 g4 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg24) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 9 :=
  ScoreSeed.by_scores ([g60p0, g60p3] : List (Rule (edge g60))).get 9 4 4 (by decide) middle1

def g59p6 : Rule (edge g59) :=
  labelled_rule g59 g16 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg16) (by exact @boundg60) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 13 :=
  by_window ([g59p3, g59p6] : List (Rule (edge g59))).get 13 2 5 (by decide) (by decide)

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g28 g59 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 13 (by exact @boundg28) (by exact @boundg59) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 19 :=
  by_window ([g56p7, g56p5, g56p1] : List (Rule (edge g56))).get 19 1 9 (by decide) (by decide)

def g54p6 : Rule (edge g54) :=
  labelled_rule g54 g4 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg4) (by exact @boundg56) (by decide) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g28 g18 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @boundg28) (by exact @boundg18) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 22 :=
  by_window ([g54p8, g54p6, g54p1] : List (Rule (edge g54))).get 22 0 11 (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 22 :=
  combine_pieces g53 g54 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @boundg54) (by exact @boundg13) (by decide) (by decide)

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g4 g53 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg53) (by decide) (by decide)

def g62 : Edges 14 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g63 : Edges 12 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g64 : Edges 12 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

noncomputable def middle2grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g64) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g64) middle2grade 20 8 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (9,0,false,0), (7,6,true,0), (10,9,true,0), (11,9,true,0), (8,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g64) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g65 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (9,8), (10,8)]

def g66 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

theorem boundg66 : Universal (edge g66) 11 :=
  LeafCertificates.relabel g66 PortBatch.g775 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem boundg65 : Universal (edge g65) 12 :=
  combine_pieces g65 g66 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg66) (by exact @boundg13) (by decide) (by decide)

def g63p0 : Rule (edge g63) :=
  labelled_rule g63 g4 g65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg65) (by decide) (by decide)

def g67 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,8)]

def g68 : Edges 7 := [(1,0), (2,0), (3,0), (5,4), (6,4)]

theorem boundg68 : Universal (edge g68) 8 :=
  LeafCertificates.relabel g68 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg67 : Universal (edge g67) 12 :=
  combine_pieces g67 g5 g68 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg5) (by exact @boundg68) (by decide) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g67 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg67) (by exact @boundg4) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 20 :=
  ScoreSeed.by_scores ([g63p0, g63p1] : List (Rule (edge g63))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g63) (E:=edge g64) (by decide) middle2 (by decide))

theorem boundg62 : Universal (edge g62) 20 :=
  combine_pieces g62 g63 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @boundg63) (by exact @boundg16) (by decide) (by decide)

def g48p12 : Rule (edge g48) :=
  labelled_rule g48 g13 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg62) (by decide) (by decide)

theorem targetg48at32 : Universal (edge g48) 32 :=
  ScoreSeed.by_scores ([g48p1, g48p0, g48p12] : List (Rule (edge g48))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g48) (E:=edge g49) (by decide) targetg48at32mid (by decide))

theorem fixed22s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g29) 1 2 false) 32 :=
  SingleCatalog.placed _ g48 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg48at32) (by decide)

def cell22s0 : ShortWindow.Cell := ⟨22,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g28) 2 true (edge ForkSavingsGroup1.g29) 1
    ForkSavingsGroup1.site022Labels ForkSavingsGroup1.site022Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed22s0)⟩

theorem fixed23s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g29) 1 2 false) 32 :=
  SingleCatalog.placed _ g48 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg48at32) (by decide)

def cell23s0 : ShortWindow.Cell := ⟨23,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g28) 6 true (edge ForkSavingsGroup1.g29) 1
    ForkSavingsGroup1.site023Labels ForkSavingsGroup1.site023Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed23s0)⟩

def g69 : Edges 18 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g70 : Edges 18 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg69at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg69at32mid : PortOrder.Middle (edge g70) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g70) targetg69at32grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,false,0), (7,6,true,0), (8,6,true,0), (15,12,true,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g70) (edge g2) targetg69at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g71 : Edges 17 := [(0,8), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g72 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g73 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg73 : Universal (edge g73) 10 :=
  combine_pieces g73 g42 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg42) (by exact @boundg13) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 14 :=
  combine_pieces g72 g7 g73 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg7) (by exact @boundg73) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 18 :=
  combine_pieces g71 g5 g72 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg5) (by exact @boundg72) (by decide) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g71 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg71) (by exact @boundg4) (by decide) (by decide)

def g74 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g75 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g75p8 : Rule (edge g75) :=
  labelled_rule g75 g10 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg10) (by exact @boundg55) (by decide) (by decide)

def g76 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g76p7 : Rule (edge g76) :=
  labelled_rule g76 g10 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg10) (by exact @boundg57) (by decide) (by decide)

def g76p5 : Rule (edge g76) :=
  labelled_rule g76 g2 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 15 (by exact @boundg2) (by exact @boundg46) (by decide) (by decide)

def g77 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g77p3 : Rule (edge g77) :=
  labelled_rule g77 g10 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg10) (by exact @boundg24) (by decide) (by decide)

def g78 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

theorem boundg78 : Universal (edge g78) 9 :=
  combine_pieces g78 g60 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg60) (by exact @boundg16) (by decide) (by decide)

def g77p6 : Rule (edge g77) :=
  labelled_rule g77 g4 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg4) (by exact @boundg78) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 13 :=
  by_window ([g77p3, g77p6] : List (Rule (edge g77))).get 13 0 5 (by decide) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g28 g77 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 13 (by exact @boundg28) (by exact @boundg77) (by decide) (by decide)

def g79 : Edges 12 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g80 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4)]

theorem boundg80 : Universal (edge g80) 8 :=
  LeafCertificates.relabel g80 PendantCorners08.g67 ([0, 5, 6, 7, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg67) (by decide)

def g79p6 : Rule (edge g79) :=
  labelled_rule g79 g10 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg10) (by exact @boundg80) (by decide) (by decide)

def g81 : Edges 11 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,0), (6,7), (6,8)]

def g82 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,0), (6,7), (6,8)]

def g83 : Edges 9 := [(0,1), (0,4), (0,6), (1,2), (1,3), (4,5), (7,6), (8,6)]

noncomputable def middle3grade : Fin 9 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g83) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g83) middle3grade 14 6 7 {1}
    [(0,1,false,0), (2,1,true,0), (4,0,true,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (5,4,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g83) (edge g2) middle3grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g84 : Edges 8 := [(1,0), (2,0), (4,3), (5,6), (5,7)]

theorem boundg84 : Universal (edge g84) 8 :=
  combine_pieces g84 g13 g61 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg13) (by exact @boundg61) (by decide) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g84 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg84) (by exact @boundg4) (by decide) (by decide)

def g82p6 : Rule (edge g82) :=
  labelled_rule g82 g4 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg80) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 14 :=
  ScoreSeed.by_scores ([g82p0, g82p6] : List (Rule (edge g82))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g82) (E:=edge g83) (by decide) middle3 (by decide))

theorem boundg81 : Universal (edge g81) 14 :=
  combine_pieces g81 g82 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg82) (by exact @boundg16) (by decide) (by decide)

def g79p9 : Rule (edge g79) :=
  labelled_rule g79 g4 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg81) (by decide) (by decide)

def g79p1 : Rule (edge g79) :=
  labelled_rule g79 g16 g77 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @boundg16) (by exact @boundg77) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 17 :=
  by_window ([g79p6, g79p9, g79p1] : List (Rule (edge g79))).get 17 0 8 (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g4 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg4) (by exact @boundg79) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 18 :=
  by_window ([g76p7, g76p5, g76p1, g76p2] : List (Rule (edge g76))).get 18 0 9 (by decide) (by decide)

def g75p6 : Rule (edge g75) :=
  labelled_rule g75 g4 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg76) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 22 :=
  by_window ([g75p8, g75p6] : List (Rule (edge g75))).get 22 0 11 (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 22 :=
  combine_pieces g74 g75 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @boundg75) (by exact @boundg13) (by decide) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g4 g74 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg74) (by decide) (by decide)

def g69p12 : Rule (edge g69) :=
  labelled_rule g69 g10 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg62) (by decide) (by decide)

theorem targetg69at32 : Universal (edge g69) 32 :=
  ScoreSeed.by_scores ([g69p1, g69p0, g69p12] : List (Rule (edge g69))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g69) (E:=edge g70) (by decide) targetg69at32mid (by decide))

theorem fixed22s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g29) 1 2 true) 32 :=
  SingleCatalog.placed _ g69 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg69at32) (by decide)

def cell22s1 : ShortWindow.Cell := ⟨22,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g28) 2 true (edge ForkSavingsGroup1.g29) 1
    ForkSavingsGroup1.site022Labels ForkSavingsGroup1.site022Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed22s1)⟩

theorem fixed23s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g29) 1 2 true) 32 :=
  SingleCatalog.placed _ g69 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg69at32) (by decide)

def cell23s1 : ShortWindow.Cell := ⟨23,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g28) 6 true (edge ForkSavingsGroup1.g29) 1
    ForkSavingsGroup1.site023Labels ForkSavingsGroup1.site023Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed23s1)⟩

def g85 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g86 : Edges 18 := [(0,9), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (7,6), (8,6), (10,9), (11,9), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle4grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g86) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g86) middle4grade 32 10 17 {15}
    [(12,15,false,0), (1,12,false,0), (13,12,false,0), (0,1,true,0), (2,1,true,0), (6,1,true,0), (9,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (10,9,false,0), (11,9,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g86) (edge g2) middle4grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g87 : Edges 17 := [(1,2), (1,3), (1,4), (5,6), (5,7), (8,0), (8,9), (8,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg87 : Universal (edge g87) 18 :=
  LeafCertificates.relabel g87 g50 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg50) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g87 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg87) (by exact @boundg4) (by decide) (by decide)

def g88 : Edges 17 := [(0,1), (5,1), (5,6), (5,7), (8,0), (8,9), (8,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g89 : Edges 14 := [(0,1), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g90 : Edges 13 := [(0,1), (4,0), (4,5), (4,6), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g91 : Edges 11 := [(0,1), (2,0), (2,3), (2,4), (5,1), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g92 : Edges 7 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg92 : Universal (edge g92) 7 :=
  LeafCertificates.relabel g92 PortBatch.g502 ([1, 2, 0, 3, 6, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

def g91p5 : Rule (edge g91) :=
  labelled_rule g91 g13 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg13) (by exact @boundg92) (by decide) (by decide)

def g93 : Edges 10 := [(0,1), (4,1), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g94 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g95 : Edges 4 := [(0,1)]

theorem boundg95 : Universal (edge g95) 4 :=
  LeafCertificates.relabel g95 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g94p2 : Rule (edge g94) :=
  labelled_rule g94 g13 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg13) (by exact @boundg95) (by decide) (by decide)

def g96 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg96 : Universal (edge g96) 8 :=
  LeafCertificates.relabel g96 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g94p5 : Rule (edge g94) :=
  labelled_rule g94 g16 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg16) (by exact @boundg96) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 12 :=
  by_window ([g94p2, g94p5] : List (Rule (edge g94))).get 12 2 4 (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 12 :=
  combine_pieces g93 g94 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg94) (by exact @boundg16) (by decide) (by decide)

def g91p2 : Rule (edge g91) :=
  labelled_rule g91 g4 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg93) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 16 :=
  by_window ([g91p5, g91p2] : List (Rule (edge g91))).get 16 0 7 (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 16 :=
  combine_pieces g90 g91 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg91) (by exact @boundg16) (by decide) (by decide)

def g89p2 : Rule (edge g89) :=
  labelled_rule g89 g4 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg90) (by decide) (by decide)

def g97 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7)]

def g98 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7)]

theorem boundg98 : Universal (edge g98) 12 :=
  LeafCertificates.relabel g98 PortBatch.g661 ([1, 0, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

theorem boundg97 : Universal (edge g97) 12 :=
  combine_pieces g97 g98 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg98) (by exact @boundg16) (by decide) (by decide)

def g89p8 : Rule (edge g89) :=
  labelled_rule g89 g13 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg13) (by exact @boundg97) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 24 :=
  by_window ([g89p2, g89p8] : List (Rule (edge g89))).get 24 0 12 (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 24 :=
  combine_pieces g88 g89 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @boundg89) (by exact @boundg28) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g4 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg88) (by decide) (by decide)

def g99 : Edges 14 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g100 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g101 : Edges 7 := [(1,2), (1,3), (4,0), (4,5), (4,6)]

theorem boundg101 : Universal (edge g101) 8 :=
  LeafCertificates.relabel g101 g68 ([1, 4, 5, 6, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg68) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g100) :=
  PortOrder.labelled g100 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g4 g28 g101 g4) (PortOrder.four_bounds g4 g28 g101 g4 (by exact @boundg4) (by exact @boundg28) (by exact @boundg101) (by exact @boundg4))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g100.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g28 g101 g4) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g100))).get ([a0] : List (PortOrder.Rule (edge g100))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 22 :=
  combine_pieces g99 g100 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg100) (by exact @boundg16) (by decide) (by decide)

def g85p12 : Rule (edge g85) :=
  labelled_rule g85 g13 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg13) (by exact @boundg99) (by decide) (by decide)

theorem proofr24s0 : Universal (edge g85) 32 :=
  ScoreSeed.by_scores ([g85p1, g85p2, g85p12] : List (Rule (edge g85))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g85) (E:=edge g86) (by decide) middle4 (by decide))

theorem fixed24s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g36) 1 2 false) 32 :=
  SingleCatalog.placed _ g85 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr24s0) (by decide)

def cell24s0 : ShortWindow.Cell := ⟨24,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g35) 6 true (edge ForkSavingsGroup1.g36) 1
    ForkSavingsGroup1.site024Labels ForkSavingsGroup1.site024Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed24s0)⟩

def g102 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g103 : Edges 18 := [(0,9), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (10,9), (11,9), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle5grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g103) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g103) middle5grade 32 11 17 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (9,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (15,12,true,0), (13,12,false,0), (16,15,true,0), (17,15,true,0), (10,9,false,0), (11,9,false,0), (14,12,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g103) (edge g2) middle5grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g104 : Edges 17 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,0), (8,9), (8,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg104 : Universal (edge g104) 18 :=
  LeafCertificates.relabel g104 g3 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

def g102p1 : Rule (edge g102) :=
  labelled_rule g102 g104 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg104) (by exact @boundg4) (by decide) (by decide)

def g105 : Edges 17 := [(0,1), (5,1), (6,5), (7,5), (8,0), (8,9), (8,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g106 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g107 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g108 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g109 : Edges 7 := [(0,1), (2,1), (3,2), (4,2)]

def g110 : Edges 5 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg110 : Universal (edge g110) 5 :=
  LeafCertificates.relabel g110 PortBatch.g358 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg109 : Universal (edge g109) 7 :=
  combine_pieces g109 g110 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg110) (by exact @boundg16) (by decide) (by decide)

def g108p5 : Rule (edge g108) :=
  labelled_rule g108 g4 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg109) (by decide) (by decide)

def g111 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg111 : Universal (edge g111) 5 :=
  LeafCertificates.relabel g111 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g108p0 : Rule (edge g108) :=
  labelled_rule g108 g10 g111 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg10) (by exact @boundg111) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 11 :=
  by_window ([g108p5, g108p0] : List (Rule (edge g108))).get 11 0 5 (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 11 :=
  combine_pieces g107 g108 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg108) (by exact @boundg16) (by decide) (by decide)

def g106p8 : Rule (edge g106) :=
  labelled_rule g106 g13 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg13) (by exact @boundg107) (by decide) (by decide)

def g112 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g113 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g113p5 : Rule (edge g113) :=
  labelled_rule g113 g13 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg13) (by exact @boundg109) (by decide) (by decide)

def g113p0 : Rule (edge g113) :=
  labelled_rule g113 g4 g18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

def g113p2 : Rule (edge g113) :=
  labelled_rule g113 g16 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 12 (by exact @boundg16) (by exact @boundg94) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 16 :=
  by_window ([g113p5, g113p0, g113p2] : List (Rule (edge g113))).get 16 0 7 (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 16 :=
  combine_pieces g112 g113 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg113) (by exact @boundg16) (by decide) (by decide)

def g106p5 : Rule (edge g106) :=
  labelled_rule g106 g4 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg112) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 22 :=
  by_window ([g106p8, g106p5] : List (Rule (edge g106))).get 22 0 11 (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 22 :=
  combine_pieces g105 g106 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @boundg106) (by exact @boundg28) (by decide) (by decide)

def g102p2 : Rule (edge g102) :=
  labelled_rule g102 g4 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg105) (by decide) (by decide)

def g114 : Edges 14 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11)]

def g115 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g115) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g115) middle6grade 21 9 10 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (6,1,false,0), (9,0,false,0), (10,9,true,0), (11,9,true,0), (7,6,false,0), (8,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g115) (edge g2) middle6grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g116 : Edges 11 := [(0,1), (5,1), (6,5), (7,5), (8,0), (8,9), (8,10)]

theorem boundg116 : Universal (edge g116) 11 :=
  combine_pieces g116 g108 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg108) (by exact @boundg28) (by decide) (by decide)

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g4 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

def g117 : Edges 11 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,0), (8,9), (8,10)]

theorem boundg117 : Universal (edge g117) 12 :=
  LeafCertificates.relabel g117 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg35) (by decide)

def g115p1 : Rule (edge g115) :=
  labelled_rule g115 g117 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg117) (by exact @boundg4) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 21 :=
  ScoreSeed.by_scores ([g115p2, g115p1] : List (Rule (edge g115))).get 21 9 10 (by decide) middle6

theorem boundg114 : Universal (edge g114) 21 :=
  combine_pieces g114 g115 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    21 2 (by exact @boundg115) (by exact @boundg16) (by decide) (by decide)

def g102p12 : Rule (edge g102) :=
  labelled_rule g102 g13 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg13) (by exact @boundg114) (by decide) (by decide)

theorem proofr25s0 : Universal (edge g102) 32 :=
  ScoreSeed.by_scores ([g102p1, g102p2, g102p12] : List (Rule (edge g102))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g102) (E:=edge g103) (by decide) middle5 (by decide))

theorem fixed25s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g41) 1 2 false) 32 :=
  SingleCatalog.placed _ g102 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr25s0) (by decide)

def cell25s0 : ShortWindow.Cell := ⟨25,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g40) 6 true (edge ForkSavingsGroup1.g41) 1
    ForkSavingsGroup1.site025Labels ForkSavingsGroup1.site025Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed25s0)⟩

def g118 : Edges 18 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g119 : Edges 18 := [(0,9), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (10,9), (11,9), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle7grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g119) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g119) middle7grade 32 11 17 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (9,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (15,12,true,0), (13,12,false,0), (10,9,false,0), (11,9,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g119) (edge g2) middle7grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g120 : Edges 17 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,0), (8,9), (8,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g121 : Edges 13 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g122 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg122 : Universal (edge g122) 6 :=
  LeafCertificates.relabel g122 g29 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg29) (by decide)

theorem boundg121 : Universal (edge g121) 14 :=
  combine_pieces g121 g122 g73 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg122) (by exact @boundg73) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 18 :=
  combine_pieces g120 g29 g121 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg29) (by exact @boundg121) (by decide) (by decide)

def g118p1 : Rule (edge g118) :=
  labelled_rule g118 g120 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg120) (by exact @boundg4) (by decide) (by decide)

def g123 : Edges 17 := [(0,1), (5,1), (6,5), (7,5), (8,0), (8,9), (8,10), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g124 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7), (8,1), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g124p8 : Rule (edge g124) :=
  labelled_rule g124 g10 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg10) (by exact @boundg107) (by decide) (by decide)

def g125 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g126 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g126p5 : Rule (edge g126) :=
  labelled_rule g126 g10 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg10) (by exact @boundg109) (by decide) (by decide)

def g127 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6), (5,7)]

def g128 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6), (5,7)]

def g129 : Edges 8 := [(1,0), (1,2), (1,5), (2,3), (2,4), (6,5), (7,5)]

noncomputable def middle8grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g129) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g129) middle8grade 12 5 6 {2}
    [(1,2,false,0), (0,1,true,0), (5,1,true,0), (6,5,false,0), (7,5,false,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g129) (edge g2) middle8grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g130 : Edges 7 := [(2,1), (3,1), (4,5), (4,6)]

def g131 : Edges 4 := [(1,2), (1,3)]

theorem boundg131 : Universal (edge g131) 4 :=
  LeafCertificates.relabel g131 PortBatch.g550 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg130 : Universal (edge g130) 7 :=
  combine_pieces g130 g13 g131 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg13) (by exact @boundg131) (by decide) (by decide)

def g128p1 : Rule (edge g128) :=
  labelled_rule g128 g130 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg130) (by exact @boundg4) (by decide) (by decide)

def g128p5 : Rule (edge g128) :=
  labelled_rule g128 g4 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg109) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 12 :=
  ScoreSeed.by_scores ([g128p1, g128p5] : List (Rule (edge g128))).get 12 5 6 (by decide) (PortOrder.turn_middle (D:=edge g128) (E:=edge g129) (by decide) middle8 (by decide))

theorem boundg127 : Universal (edge g127) 12 :=
  combine_pieces g127 g128 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg128) (by exact @boundg16) (by decide) (by decide)

def g126p8 : Rule (edge g126) :=
  labelled_rule g126 g4 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg127) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 16 :=
  by_window ([g126p5, g126p8] : List (Rule (edge g126))).get 16 0 7 (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 16 :=
  combine_pieces g125 g126 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg126) (by exact @boundg16) (by decide) (by decide)

def g124p5 : Rule (edge g124) :=
  labelled_rule g124 g4 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg125) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 22 :=
  by_window ([g124p8, g124p5] : List (Rule (edge g124))).get 22 0 11 (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 22 :=
  combine_pieces g123 g124 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @boundg124) (by exact @boundg28) (by decide) (by decide)

def g118p2 : Rule (edge g118) :=
  labelled_rule g118 g4 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg123) (by decide) (by decide)

def g118p12 : Rule (edge g118) :=
  labelled_rule g118 g10 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg10) (by exact @boundg114) (by decide) (by decide)

theorem proofr25s1 : Universal (edge g118) 32 :=
  ScoreSeed.by_scores ([g118p1, g118p2, g118p12] : List (Rule (edge g118))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g118) (E:=edge g119) (by decide) middle7 (by decide))

theorem fixed25s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g41) 1 2 true) 32 :=
  SingleCatalog.placed _ g118 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr25s1) (by decide)

def cell25s1 : ShortWindow.Cell := ⟨25,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g40) 6 true (edge ForkSavingsGroup1.g41) 1
    ForkSavingsGroup1.site025Labels ForkSavingsGroup1.site025Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed25s1)⟩

def g132 : Edges 18 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g133 : Edges 18 := [(0,9), (1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle9grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g133) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g133) middle9grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (15,12,true,0), (13,12,false,0), (10,9,false,0), (16,15,true,0), (17,15,true,0), (11,9,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g133) (edge g2) middle9grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g134 : Edges 17 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg134 : Universal (edge g134) 18 :=
  combine_pieces g134 g29 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg29) (by exact @boundg6) (by decide) (by decide)

def g132p1 : Rule (edge g132) :=
  labelled_rule g132 g134 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg134) (by exact @boundg4) (by decide) (by decide)

def g135 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g136 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g137 : Edges 12 := [(0,9), (1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9)]

noncomputable def middle10grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g137) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g137) middle10grade 20 8 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (10,9,false,0), (11,9,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g137) (edge g2) middle10grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g138 : Edges 11 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10)]

theorem boundg138 : Universal (edge g138) 12 :=
  combine_pieces g138 g29 g36 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg29) (by exact @boundg36) (by decide) (by decide)

def g136p1 : Rule (edge g136) :=
  labelled_rule g136 g138 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg138) (by exact @boundg4) (by decide) (by decide)

def g139 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,0), (8,9), (8,10)]

def g140 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8)]

def g141 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g142 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g143 : Edges 2 := [(0,1)]

theorem boundg143 : Universal (edge g143) 2 :=
  LeafCertificates.relabel g143 g22 ([1, 0]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

def g142p2 : Rule (edge g142) :=
  labelled_rule g142 g28 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg28) (by exact @boundg143) (by decide) (by decide)

def g142p3 : Rule (edge g142) :=
  labelled_rule g142 g4 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg110) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 8 :=
  by_window ([g142p2, g142p3] : List (Rule (edge g142))).get 8 0 2 (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 8 :=
  combine_pieces g141 g142 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg142) (by exact @boundg16) (by decide) (by decide)

def g140p6 : Rule (edge g140) :=
  labelled_rule g140 g4 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg141) (by decide) (by decide)

def g144 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg144 : Universal (edge g144) 7 :=
  LeafCertificates.relabel g144 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g140p0 : Rule (edge g140) :=
  labelled_rule g140 g10 g144 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg10) (by exact @boundg144) (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 14 :=
  by_window ([g140p6, g140p0] : List (Rule (edge g140))).get 14 0 7 (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 14 :=
  combine_pieces g139 g140 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg140) (by exact @boundg16) (by decide) (by decide)

def g136p6 : Rule (edge g136) :=
  labelled_rule g136 g4 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg139) (by decide) (by decide)

def g136p0 : Rule (edge g136) :=
  labelled_rule g136 g10 g27 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg10) (by exact @boundg27) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 20 :=
  ScoreSeed.by_scores ([g136p1, g136p6, g136p0] : List (Rule (edge g136))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g136) (E:=edge g137) (by decide) middle10 (by decide))

theorem boundg135 : Universal (edge g135) 20 :=
  combine_pieces g135 g136 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @boundg136) (by exact @boundg16) (by decide) (by decide)

def g132p12 : Rule (edge g132) :=
  labelled_rule g132 g13 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg135) (by decide) (by decide)

def g145 : Edges 17 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,0), (8,9), (8,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g146 : Edges 15 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,1), (9,10), (9,11), (12,9), (13,12), (14,12)]

noncomputable def middle11grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g146) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g146) middle11grade 26 10 13 {9}
    [(1,9,true,0), (10,9,true,0), (12,9,false,0), (0,1,false,0), (2,1,false,0), (13,12,false,0), (14,12,false,0), (6,0,false,0), (7,6,true,0), (8,6,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g146) (edge g2) middle11grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g147 : Edges 14 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g148 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg148 : Universal (edge g148) 12 :=
  combine_pieces g148 g7 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg7) (by exact @boundg9) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 16 :=
  combine_pieces g147 g29 g148 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg29) (by exact @boundg148) (by decide) (by decide)

def g146p1 : Rule (edge g146) :=
  labelled_rule g146 g147 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg147) (by exact @boundg4) (by decide) (by decide)

def g149 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g150 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g150p6 : Rule (edge g150) :=
  labelled_rule g150 g13 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg141) (by decide) (by decide)

def g150p0 : Rule (edge g150) :=
  labelled_rule g150 g4 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg15) (by decide) (by decide)

def g151 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8)]

def g152 : Edges 9 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6)]

noncomputable def middle12grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g152) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g152) middle12grade 14 6 7 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (7,6,false,0), (8,6,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g152) (edge g2) middle12grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g153 : Edges 8 := [(2,1), (3,1), (4,1), (5,6), (5,7)]

theorem boundg153 : Universal (edge g153) 8 :=
  combine_pieces g153 g7 g131 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg7) (by exact @boundg131) (by decide) (by decide)

def g151p1 : Rule (edge g151) :=
  labelled_rule g151 g153 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg153) (by exact @boundg4) (by decide) (by decide)

def g151p6 : Rule (edge g151) :=
  labelled_rule g151 g4 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg141) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 14 :=
  ScoreSeed.by_scores ([g151p1, g151p6] : List (Rule (edge g151))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g151) (E:=edge g152) (by decide) middle12 (by decide))

def g150p9 : Rule (edge g150) :=
  labelled_rule g150 g16 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg16) (by exact @boundg151) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 18 :=
  by_window ([g150p6, g150p0, g150p9] : List (Rule (edge g150))).get 18 0 8 (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 18 :=
  combine_pieces g149 g150 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg150) (by exact @boundg16) (by decide) (by decide)

def g146p6 : Rule (edge g146) :=
  labelled_rule g146 g4 g149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg4) (by exact @boundg149) (by decide) (by decide)

def g154 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8)]

theorem boundg154 : Universal (edge g154) 14 :=
  LeafCertificates.relabel g154 g139 ([0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]).get false (by decide) (by decide) (by exact @boundg139) (by decide)

def g146p9 : Rule (edge g146) :=
  labelled_rule g146 g13 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg13) (by exact @boundg154) (by decide) (by decide)

theorem boundg146 : Universal (edge g146) 26 :=
  ScoreSeed.by_scores ([g146p1, g146p6, g146p9] : List (Rule (edge g146))).get 26 10 13 (by decide) middle11

theorem boundg145 : Universal (edge g145) 26 :=
  combine_pieces g145 g146 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg146) (by exact @boundg16) (by decide) (by decide)

def g132p6 : Rule (edge g132) :=
  labelled_rule g132 g4 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg145) (by decide) (by decide)

theorem proofr26s0 : Universal (edge g132) 32 :=
  ScoreSeed.by_scores ([g132p1, g132p12, g132p6] : List (Rule (edge g132))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g132) (E:=edge g133) (by decide) middle9 (by decide))

theorem fixed26s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 2 false) 32 :=
  SingleCatalog.placed _ g132 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr26s0) (by decide)

def cell26s0 : ShortWindow.Cell := ⟨26,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 2 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site026Labels ForkSavingsGroup1.site026Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed26s0)⟩

theorem fixed27s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 2 false) 32 :=
  SingleCatalog.placed _ g132 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr26s0) (by decide)

def cell27s0 : ShortWindow.Cell := ⟨27,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 6 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site027Labels ForkSavingsGroup1.site027Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed27s0)⟩

def g155 : Edges 18 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g156 : Edges 18 := [(0,9), (1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle13grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g156) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g156) middle13grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (15,12,true,0), (13,12,false,0), (10,9,false,0), (11,9,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g156) (edge g2) middle13grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g157 : Edges 17 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg157 : Universal (edge g157) 18 :=
  combine_pieces g157 g29 g40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg29) (by exact @boundg40) (by decide) (by decide)

def g155p1 : Rule (edge g155) :=
  labelled_rule g155 g157 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg157) (by exact @boundg4) (by decide) (by decide)

def g155p12 : Rule (edge g155) :=
  labelled_rule g155 g10 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg135) (by decide) (by decide)

def g158 : Edges 17 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,0), (8,9), (8,10), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g159 : Edges 15 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,1), (9,10), (9,11), (12,9), (12,13), (12,14)]

noncomputable def middle14grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g159) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g159) middle14grade 26 10 13 {9}
    [(1,9,true,0), (10,9,true,0), (12,9,false,0), (0,1,false,0), (2,1,false,0), (13,12,true,0), (14,12,true,0), (6,0,false,0), (7,6,true,0), (8,6,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g159) (edge g2) middle14grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g160 : Edges 14 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g161 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg161 : Universal (edge g161) 12 :=
  combine_pieces g161 g7 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg7) (by exact @boundg42) (by decide) (by decide)

theorem boundg160 : Universal (edge g160) 16 :=
  combine_pieces g160 g29 g161 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg29) (by exact @boundg161) (by decide) (by decide)

def g159p1 : Rule (edge g159) :=
  labelled_rule g159 g160 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg160) (by exact @boundg4) (by decide) (by decide)

def g162 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,1), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g163 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g163p6 : Rule (edge g163) :=
  labelled_rule g163 g10 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg10) (by exact @boundg141) (by decide) (by decide)

def g164 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8)]

theorem boundg164 : Universal (edge g164) 14 :=
  combine_pieces g164 g151 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg151) (by exact @boundg16) (by decide) (by decide)

def g163p9 : Rule (edge g163) :=
  labelled_rule g163 g4 g164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg164) (by decide) (by decide)

def g165 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g165p2 : Rule (edge g165) :=
  labelled_rule g165 g10 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg10) (by exact @boundg95) (by decide) (by decide)

def g166 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg166 : Universal (edge g166) 8 :=
  LeafCertificates.relabel g166 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g165p5 : Rule (edge g165) :=
  labelled_rule g165 g4 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg166) (by decide) (by decide)

theorem boundg165 : Universal (edge g165) 12 :=
  by_window ([g165p2, g165p5] : List (Rule (edge g165))).get 12 0 4 (by decide) (by decide)

def g163p2 : Rule (edge g163) :=
  labelled_rule g163 g28 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg28) (by exact @boundg165) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 17 :=
  by_window ([g163p6, g163p9, g163p2] : List (Rule (edge g163))).get 17 0 8 (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 17 :=
  combine_pieces g162 g163 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg163) (by exact @boundg16) (by decide) (by decide)

def g159p6 : Rule (edge g159) :=
  labelled_rule g159 g4 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg4) (by exact @boundg162) (by decide) (by decide)

def g159p9 : Rule (edge g159) :=
  labelled_rule g159 g10 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg10) (by exact @boundg154) (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 26 :=
  ScoreSeed.by_scores ([g159p1, g159p6, g159p9] : List (Rule (edge g159))).get 26 10 13 (by decide) middle14

theorem boundg158 : Universal (edge g158) 26 :=
  combine_pieces g158 g159 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg159) (by exact @boundg16) (by decide) (by decide)

def g155p6 : Rule (edge g155) :=
  labelled_rule g155 g4 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg158) (by decide) (by decide)

theorem proofr26s1 : Universal (edge g155) 32 :=
  ScoreSeed.by_scores ([g155p1, g155p12, g155p6] : List (Rule (edge g155))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g155) (E:=edge g156) (by decide) middle13 (by decide))

theorem fixed26s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 2 true) 32 :=
  SingleCatalog.placed _ g155 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr26s1) (by decide)

def cell26s1 : ShortWindow.Cell := ⟨26,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 2 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site026Labels ForkSavingsGroup1.site026Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed26s1)⟩

theorem fixed27s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 2 true) 32 :=
  SingleCatalog.placed _ g155 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr26s1) (by decide)

def cell27s1 : ShortWindow.Cell := ⟨27,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 6 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site027Labels ForkSavingsGroup1.site027Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed27s1)⟩

def g167 : Edges 18 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g168 : Edges 18 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg167at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg167at32mid : PortOrder.Middle (edge g168) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g168) targetg167at32grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (15,12,true,0), (13,12,false,0), (7,6,true,0), (11,6,true,0), (16,15,true,0), (17,15,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g168) (edge g2) targetg167at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g169 : Edges 17 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g170 : Edges 5 := [(0,1), (0,2), (0,3)]

theorem boundg170 : Universal (edge g170) 6 :=
  LeafCertificates.relabel g170 PortBatch.g446 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

theorem boundg169 : Universal (edge g169) 18 :=
  combine_pieces g169 g150 g170 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg150) (by exact @boundg170) (by decide) (by decide)

def g167p6 : Rule (edge g167) :=
  labelled_rule g167 g169 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg169) (by exact @boundg4) (by decide) (by decide)

def g171 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g172 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,0)]

theorem boundg172 : Universal (edge g172) 10 :=
  LeafCertificates.relabel g172 PortBatch.g546 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg171 : Universal (edge g171) 21 :=
  combine_pieces g171 g15 g172 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 10 (by exact @boundg15) (by exact @boundg172) (by decide) (by decide)

def g167p0 : Rule (edge g167) :=
  labelled_rule g167 g4 g171 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg4) (by exact @boundg171) (by decide) (by decide)

def g173 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6)]

def g174 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6)]

def g175 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7)]

noncomputable def middle15grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g175) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g175) middle15grade 20 9 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g175) (edge g2) middle15grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g176 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,6)]

def g177 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6)]

def g178 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (6,5)]

theorem boundg178 : Universal (edge g178) 7 :=
  LeafCertificates.relabel g178 PortPilot.g9 ([5, 1, 2, 3, 4, 6, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g177p0 : Rule (edge g177) :=
  labelled_rule g177 g4 g178 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg178) (by decide) (by decide)

def g179 : Edges 4 := [(0,1), (0,2), (3,2)]

theorem boundg179 : Universal (edge g179) 4 :=
  LeafCertificates.relabel g179 PortBatch.g8 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g177p2 : Rule (edge g177) :=
  labelled_rule g177 g28 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg28) (by exact @boundg179) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 10 :=
  by_window ([g177p0, g177p2] : List (Rule (edge g177))).get 10 0 4 (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 11 :=
  combine_pieces g176 g177 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg177) (by exact @boundg28) (by decide) (by decide)

def g174p7 : Rule (edge g174) :=
  labelled_rule g174 g4 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg176) (by decide) (by decide)

def g180 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9)]

theorem boundg180 : Universal (edge g180) 12 :=
  combine_pieces g180 g142 g170 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg142) (by exact @boundg170) (by decide) (by decide)

def g174p6 : Rule (edge g174) :=
  labelled_rule g174 g180 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg180) (by exact @boundg4) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 20 :=
  ScoreSeed.by_scores ([g174p7, g174p6] : List (Rule (edge g174))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g174) (E:=edge g175) (by decide) middle15 (by decide))

theorem boundg173 : Universal (edge g173) 20 :=
  combine_pieces g173 g174 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @boundg174) (by exact @boundg16) (by decide) (by decide)

def g167p12 : Rule (edge g167) :=
  labelled_rule g167 g13 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg173) (by decide) (by decide)

theorem targetg167at32 : Universal (edge g167) 32 :=
  ScoreSeed.by_scores ([g167p6, g167p0, g167p12] : List (Rule (edge g167))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g167) (E:=edge g168) (by decide) targetg167at32mid (by decide))

theorem fixed28s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 2 false) 32 :=
  SingleCatalog.placed _ g167 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg167at32) (by decide)

def cell28s1 : ShortWindow.Cell := ⟨28,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 2 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site028Labels ForkSavingsGroup1.site028Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed28s0)⟩

theorem fixed29s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 2 false) 32 :=
  SingleCatalog.placed _ g167 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg167at32) (by decide)

def cell29s1 : ShortWindow.Cell := ⟨29,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 6 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site029Labels ForkSavingsGroup1.site029Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed29s0)⟩

def g181 : Edges 18 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g182 : Edges 18 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg181at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg181at32mid : PortOrder.Middle (edge g182) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g182) targetg181at32grade 32 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (15,12,true,0), (13,12,false,0), (7,6,true,0), (11,6,true,0), (16,15,false,0), (17,15,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g182) (edge g2) targetg181at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g183 : Edges 17 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg183 : Universal (edge g183) 18 :=
  combine_pieces g183 g163 g170 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 6 (by exact @boundg163) (by exact @boundg170) (by decide) (by decide)

def g181p6 : Rule (edge g181) :=
  labelled_rule g181 g183 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg183) (by exact @boundg4) (by decide) (by decide)

def g184 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg184 : Universal (edge g184) 21 :=
  combine_pieces g184 g46 g172 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 10 (by exact @boundg46) (by exact @boundg172) (by decide) (by decide)

def g181p0 : Rule (edge g181) :=
  labelled_rule g181 g4 g184 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg4) (by exact @boundg184) (by decide) (by decide)

def g181p12 : Rule (edge g181) :=
  labelled_rule g181 g10 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg173) (by decide) (by decide)

theorem targetg181at32 : Universal (edge g181) 32 :=
  ScoreSeed.by_scores ([g181p6, g181p0, g181p12] : List (Rule (edge g181))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g181) (E:=edge g182) (by decide) targetg181at32mid (by decide))

theorem fixed28s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 2 true) 32 :=
  SingleCatalog.placed _ g181 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg181at32) (by decide)

def cell28s0 : ShortWindow.Cell := ⟨28,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 2 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site028Labels ForkSavingsGroup1.site028Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed28s1)⟩

theorem fixed29s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 2 true) 32 :=
  SingleCatalog.placed _ g181 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg181at32) (by decide)

def cell29s0 : ShortWindow.Cell := ⟨29,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 6 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site029Labels ForkSavingsGroup1.site029Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed29s1)⟩

def g185 : Edges 18 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg185at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg185at32mid : PortOrder.Middle (edge g185) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g185) targetg185at32grade 32 13 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (2,1,false,0), (16,15,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (17,15,false,0), (11,0,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g185) (edge g2) targetg185at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g186 : Edges 17 := [(0,5), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g187 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0)]

def g188 : Edges 10 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg187 : Universal (edge g187) 11 :=
  LeafCertificates.relabel g187 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg188 : Universal (edge g188) 12 :=
  LeafCertificates.relabel g188 g148 ([0, 1, 2, 3, 7, 8, 9, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg148) (by decide)

theorem boundg186 : Universal (edge g186) 19 :=
  combine_pieces g186 g187 g188 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    11 12 (by exact @boundg187) (by exact @boundg188) (by decide) (by decide)

def g185p1 : Rule (edge g185) :=
  labelled_rule g185 g186 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg186) (by exact @boundg4) (by decide) (by decide)

def g189 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g190 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g191 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g192 : Edges 10 := [(4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg192 : Universal (edge g192) 10 :=
  combine_pieces g192 g20 g28 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg20) (by exact @boundg28) (by decide) (by decide)

def g190p1 : Rule (edge g190) :=
  labelled_rule g190 g4 g192 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg4) (by exact @boundg192) (by decide) (by decide)

def g193 : Edges 7 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg193 : Universal (edge g193) 8 :=
  LeafCertificates.relabel g193 PortBatch.g802 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

def g190p5 : Rule (edge g190) :=
  labelled_rule g190 g13 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg193) (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 16 :=
  by_window ([g190p1, g190p5] : List (Rule (edge g190))).get 16 0 8 (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 8 :=
  LeafCertificates.relabel g191 PortBatch.g84 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg189 : Universal (edge g189) 19 :=
  combine_pieces g189 g190 g191 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 8 (by exact @boundg190) (by exact @boundg191) (by decide) (by decide)

def g185p0 : Rule (edge g185) :=
  labelled_rule g185 g2 g189 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @boundg2) (by exact @boundg189) (by decide) (by decide)

def g194 : Edges 17 := [(0,1), (0,5), (6,5), (6,7), (6,8), (6,9), (10,0), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g195 : Edges 14 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle16grade : Fin 14 → ℕ := ([0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g195) 23 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g195) middle16grade 23 8 11 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (8,1,false,0), (9,8,true,0), (10,8,true,0), (6,3,true,0), (11,8,false,0), (12,11,false,0), (13,11,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g195) (edge g2) middle16grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g196 : Edges 13 := [(0,1), (0,2), (6,0), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g197 : Edges 10 := [(0,1), (0,2), (3,0), (4,1), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g198 : Edges 6 := [(0,1), (0,2), (3,0)]

theorem boundg198 : Universal (edge g198) 6 :=
  LeafCertificates.relabel g198 g19 ([1, 2, 3, 0, 4, 5]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

def g197p4 : Rule (edge g197) :=
  labelled_rule g197 g13 g198 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg198) (by decide) (by decide)

def g199 : Edges 8 := [(2,0), (2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg199 : Universal (edge g199) 10 :=
  combine_pieces g199 g20 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg20) (by exact @boundg2) (by decide) (by decide)

def g197p0 : Rule (edge g197) :=
  labelled_rule g197 g2 g199 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 10 (by exact @boundg2) (by exact @boundg199) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 14 :=
  by_window ([g197p4, g197p0] : List (Rule (edge g197))).get 14 1 6 (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 14 :=
  combine_pieces g196 g197 g28 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg197) (by exact @boundg28) (by decide) (by decide)

def g195p3 : Rule (edge g195) :=
  labelled_rule g195 g4 g196 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg196) (by decide) (by decide)

def g200 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg200 : Universal (edge g200) 15 :=
  combine_pieces g200 g187 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 8 (by exact @boundg187) (by exact @boundg9) (by decide) (by decide)

def g195p1 : Rule (edge g195) :=
  labelled_rule g195 g200 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg200) (by exact @boundg4) (by decide) (by decide)

def g201 : Edges 10 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0)]

def g202 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg202 : Universal (edge g202) 12 :=
  LeafCertificates.relabel g202 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

theorem boundg201 : Universal (edge g201) 12 :=
  combine_pieces g201 g202 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg202) (by exact @boundg16) (by decide) (by decide)

def g195p8 : Rule (edge g195) :=
  labelled_rule g195 g13 g201 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg13) (by exact @boundg201) (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 23 :=
  ScoreSeed.by_scores ([g195p3, g195p1, g195p8] : List (Rule (edge g195))).get 23 8 11 (by decide) middle16

theorem boundg194 : Universal (edge g194) 23 :=
  combine_pieces g194 g195 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 3 (by exact @boundg195) (by exact @boundg28) (by decide) (by decide)

def g185p2 : Rule (edge g185) :=
  labelled_rule g185 g4 g194 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 23 (by exact @boundg4) (by exact @boundg194) (by decide) (by decide)

theorem targetg185at32 : Universal (edge g185) 32 :=
  ScoreSeed.by_scores ([g185p1, g185p0, g185p2] : List (Rule (edge g185))).get 32 13 18 (by decide) targetg185at32mid

theorem fixed31s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g75) 1 2 false) 32 :=
  SingleCatalog.placed _ g185 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg185at32) (by decide)

def cell31s0 : ShortWindow.Cell := ⟨31,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g74) 6 true (edge ForkSavingsGroup1.g75) 1
    ForkSavingsGroup1.site031Labels ForkSavingsGroup1.site031Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed31s0)⟩

def g203 : Edges 18 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg203at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg203at32mid : PortOrder.Middle (edge g203) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g203) targetg203at32grade 32 13 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (2,1,false,0), (16,15,false,0), (17,15,false,0), (6,0,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,false,0), (11,0,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g203) (edge g2) targetg203at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g204 : Edges 17 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg204 : Universal (edge g204) 19 :=
  combine_pieces g204 g187 g148 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    11 12 (by exact @boundg187) (by exact @boundg148) (by decide) (by decide)

def g203p1 : Rule (edge g203) :=
  labelled_rule g203 g204 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg204) (by exact @boundg4) (by decide) (by decide)

def g205 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (14,13), (15,13)]

theorem boundg205 : Universal (edge g205) 19 :=
  combine_pieces g205 g15 g191 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 8 (by exact @boundg15) (by exact @boundg191) (by decide) (by decide)

def g203p0 : Rule (edge g203) :=
  labelled_rule g203 g2 g205 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @boundg2) (by exact @boundg205) (by decide) (by decide)

def g206 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g207 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g208 : Edges 10 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

def g209 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

theorem boundg209 : Universal (edge g209) 10 :=
  LeafCertificates.relabel g209 PortBatch.g375 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

theorem boundg208 : Universal (edge g208) 10 :=
  combine_pieces g208 g209 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg209) (by exact @boundg16) (by decide) (by decide)

def g207p8 : Rule (edge g207) :=
  labelled_rule g207 g13 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg13) (by exact @boundg208) (by decide) (by decide)

def g210 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg210 : Universal (edge g210) 16 :=
  combine_pieces g210 g15 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg15) (by exact @boundg2) (by decide) (by decide)

def g207p0 : Rule (edge g207) :=
  labelled_rule g207 g2 g210 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 16 (by exact @boundg2) (by exact @boundg210) (by decide) (by decide)

def g211 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g212 : Edges 9 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0)]

def g213 : Edges 7 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0)]

theorem boundg213 : Universal (edge g213) 9 :=
  LeafCertificates.relabel g213 PortBatch.g376 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg376) (by decide)

theorem boundg212 : Universal (edge g212) 9 :=
  combine_pieces g212 g213 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg213) (by exact @boundg16) (by decide) (by decide)

def g211p7 : Rule (edge g211) :=
  labelled_rule g211 g13 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg13) (by exact @boundg212) (by decide) (by decide)

def g214 : Edges 11 := [(1,0), (2,1), (3,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

theorem boundg214 : Universal (edge g214) 14 :=
  combine_pieces g214 g18 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

def g211p0 : Rule (edge g211) :=
  labelled_rule g211 g2 g214 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 14 (by exact @boundg2) (by exact @boundg214) (by decide) (by decide)

def g215 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (5,0), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g216 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (5,0)]

theorem boundg216 : Universal (edge g216) 8 :=
  LeafCertificates.relabel g216 PortBatch.g428 ([0, 1, 2, 3, 4, 7, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg428) (by decide)

def g215p6 : Rule (edge g215) :=
  labelled_rule g215 g13 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg216) (by decide) (by decide)

def g217 : Edges 10 := [(1,0), (2,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg217 : Universal (edge g217) 13 :=
  combine_pieces g217 g59 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg59) (by exact @boundg2) (by decide) (by decide)

def g215p0 : Rule (edge g215) :=
  labelled_rule g215 g2 g217 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @boundg2) (by exact @boundg217) (by decide) (by decide)

theorem boundg215 : Universal (edge g215) 17 :=
  by_window ([g215p6, g215p0] : List (Rule (edge g215))).get 17 1 8 (by decide) (by decide)

def g211p3 : Rule (edge g211) :=
  labelled_rule g211 g4 g215 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg4) (by exact @boundg215) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 18 :=
  by_window ([g211p7, g211p0, g211p3] : List (Rule (edge g211))).get 18 0 9 (by decide) (by decide)

def g207p3 : Rule (edge g207) :=
  labelled_rule g207 g4 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg211) (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 20 :=
  by_window ([g207p8, g207p0, g207p3] : List (Rule (edge g207))).get 20 0 10 (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 20 :=
  combine_pieces g206 g207 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @boundg207) (by exact @boundg28) (by decide) (by decide)

def g203p7 : Rule (edge g203) :=
  labelled_rule g203 g4 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg206) (by decide) (by decide)

theorem targetg203at32 : Universal (edge g203) 32 :=
  ScoreSeed.by_scores ([g203p1, g203p0, g203p7] : List (Rule (edge g203))).get 32 13 18 (by decide) targetg203at32mid

theorem fixed32s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 2 false) 32 :=
  SingleCatalog.placed _ g203 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg203at32) (by decide)

def cell32s0 : ShortWindow.Cell := ⟨32,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 2 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site032Labels ForkSavingsGroup1.site032Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed32s0)⟩

theorem fixed33s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 2 false) 32 :=
  SingleCatalog.placed _ g203 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg203at32) (by decide)

def cell33s0 : ShortWindow.Cell := ⟨33,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 6 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site033Labels ForkSavingsGroup1.site033Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed33s0)⟩

def g218 : Edges 18 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg218at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg218at32mid : PortOrder.Middle (edge g218) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g218) targetg218at32grade 32 13 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (2,1,false,0), (16,15,true,0), (17,15,true,0), (6,0,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,false,0), (11,0,false,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g218) (edge g2) targetg218at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g219 : Edges 17 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg219 : Universal (edge g219) 19 :=
  combine_pieces g219 g187 g161 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    11 12 (by exact @boundg187) (by exact @boundg161) (by decide) (by decide)

def g218p1 : Rule (edge g218) :=
  labelled_rule g218 g219 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg219) (by exact @boundg4) (by decide) (by decide)

def g220 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (10,11), (10,12), (13,10), (13,14), (13,15)]

theorem boundg220 : Universal (edge g220) 19 :=
  combine_pieces g220 g46 g191 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 8 (by exact @boundg46) (by exact @boundg191) (by decide) (by decide)

def g218p0 : Rule (edge g218) :=
  labelled_rule g218 g2 g220 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @boundg2) (by exact @boundg220) (by decide) (by decide)

def g221 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g222 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g222p8 : Rule (edge g222) :=
  labelled_rule g222 g10 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg10) (by exact @boundg208) (by decide) (by decide)

def g223 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg223 : Universal (edge g223) 15 :=
  combine_pieces g223 g46 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg46) (by exact @boundg2) (by decide) (by decide)

def g222p0 : Rule (edge g222) :=
  labelled_rule g222 g2 g223 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 15 (by exact @boundg2) (by exact @boundg223) (by decide) (by decide)

def g224 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g224p7 : Rule (edge g224) :=
  labelled_rule g224 g10 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg10) (by exact @boundg212) (by decide) (by decide)

def g225 : Edges 11 := [(1,0), (2,1), (3,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g226 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g226p4 : Rule (edge g226) :=
  labelled_rule g226 g10 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg10) (by exact @boundg19) (by decide) (by decide)

def g227 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g228 : Edges 7 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g228p4 : Rule (edge g228) :=
  labelled_rule g228 g4 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg19) (by decide) (by decide)

noncomputable def a1roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 3 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g228) :=
  PortOrder.labelled g228 (PortOrder.four 2 0 3 0) (PortOrder.four 2 0 4 0) (PortOrder.four 5 0 4 0)
    (PortOrder.forests g16 g4 g10 g4) (PortOrder.four_bounds g16 g4 g10 g4 (by exact @boundg16) (by exact @boundg4) (by exact @boundg10) (by exact @boundg4))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g228.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g16 g4 g10 g4) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 11 :=
  PortOrder.by_crossing ([g228p4] : List (Rule (edge g228))).get ([a1] : List (PortOrder.Rule (edge g228))).get 11 5 (by decide) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 11 :=
  combine_pieces g227 g228 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg228) (by exact @boundg16) (by decide) (by decide)

def g226p7 : Rule (edge g226) :=
  labelled_rule g226 g4 g227 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg227) (by decide) (by decide)

def g226p1 : Rule (edge g226) :=
  labelled_rule g226 g16 g47 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg16) (by exact @boundg47) (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 14 :=
  by_window ([g226p4, g226p7, g226p1] : List (Rule (edge g226))).get 14 0 6 (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 14 :=
  combine_pieces g225 g226 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg226) (by exact @boundg2) (by decide) (by decide)

def g224p0 : Rule (edge g224) :=
  labelled_rule g224 g2 g225 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 14 (by exact @boundg2) (by exact @boundg225) (by decide) (by decide)

def g229 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (5,0), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g229p6 : Rule (edge g229) :=
  labelled_rule g229 g10 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg10) (by exact @boundg216) (by decide) (by decide)

def g230 : Edges 10 := [(1,0), (2,1), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg230 : Universal (edge g230) 13 :=
  combine_pieces g230 g77 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg77) (by exact @boundg2) (by decide) (by decide)

def g229p0 : Rule (edge g229) :=
  labelled_rule g229 g2 g230 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @boundg2) (by exact @boundg230) (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 17 :=
  by_window ([g229p6, g229p0] : List (Rule (edge g229))).get 17 1 8 (by decide) (by decide)

def g224p3 : Rule (edge g224) :=
  labelled_rule g224 g4 g229 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg4) (by exact @boundg229) (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 18 :=
  by_window ([g224p7, g224p0, g224p3] : List (Rule (edge g224))).get 18 0 9 (by decide) (by decide)

def g222p3 : Rule (edge g222) :=
  labelled_rule g222 g4 g224 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg224) (by decide) (by decide)

theorem boundg222 : Universal (edge g222) 20 :=
  by_window ([g222p8, g222p0, g222p3] : List (Rule (edge g222))).get 20 0 10 (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 20 :=
  combine_pieces g221 g222 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @boundg222) (by exact @boundg28) (by decide) (by decide)

def g218p7 : Rule (edge g218) :=
  labelled_rule g218 g4 g221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg221) (by decide) (by decide)

theorem targetg218at32 : Universal (edge g218) 32 :=
  ScoreSeed.by_scores ([g218p1, g218p0, g218p7] : List (Rule (edge g218))).get 32 13 18 (by decide) targetg218at32mid

theorem fixed32s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 2 true) 32 :=
  SingleCatalog.placed _ g218 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg218at32) (by decide)

def cell32s1 : ShortWindow.Cell := ⟨32,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 2 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site032Labels ForkSavingsGroup1.site032Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed32s1)⟩

theorem fixed33s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 2 true) 32 :=
  SingleCatalog.placed _ g218 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg218at32) (by decide)

def cell33s1 : ShortWindow.Cell := ⟨33,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 6 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site033Labels ForkSavingsGroup1.site033Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed33s1)⟩

def g231 : Edges 18 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g232 : Edges 18 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,0), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg231at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg231at32mid : PortOrder.Middle (edge g232) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g232) targetg231at32grade 32 13 18 {2}
    [(1,2,false,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (11,0,false,0), (15,12,true,0), (13,12,false,0), (14,12,false,0), (7,6,true,0), (16,15,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (17,15,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g232) (edge g2) targetg231at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g233 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g234 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg234 : Universal (edge g234) 8 :=
  LeafCertificates.relabel g234 PortBatch.g618 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

theorem boundg233 : Universal (edge g233) 19 :=
  combine_pieces g233 g15 g234 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 8 (by exact @boundg15) (by exact @boundg234) (by decide) (by decide)

def g231p0 : Rule (edge g231) :=
  labelled_rule g231 g4 g233 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg233) (by decide) (by decide)

def g235 : Edges 17 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g236 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

theorem boundg236 : Universal (edge g236) 12 :=
  LeafCertificates.relabel g236 PortBatch.g613 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg235 : Universal (edge g235) 19 :=
  combine_pieces g235 g236 g148 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    12 12 (by exact @boundg236) (by exact @boundg148) (by decide) (by decide)

def g231p1 : Rule (edge g231) :=
  labelled_rule g231 g235 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg235) (by exact @boundg4) (by decide) (by decide)

theorem targetg231at32 : Universal (edge g231) 32 :=
  ScoreSeed.by_scores ([g231p0, g231p1] : List (Rule (edge g231))).get 32 13 18 (by decide) (PortOrder.turn_middle (D:=edge g231) (E:=edge g232) (by decide) targetg231at32mid (by decide))

theorem fixed34s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 2 false) 32 :=
  SingleCatalog.placed _ g231 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg231at32) (by decide)

def cell34s1 : ShortWindow.Cell := ⟨34,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 2 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site034Labels ForkSavingsGroup1.site034Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed34s0)⟩

theorem fixed35s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 2 false) 32 :=
  SingleCatalog.placed _ g231 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg231at32) (by decide)

def cell35s1 : ShortWindow.Cell := ⟨35,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 6 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site035Labels ForkSavingsGroup1.site035Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed35s0)⟩

def g237 : Edges 18 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g238 : Edges 18 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,0), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg237at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg237at32mid : PortOrder.Middle (edge g238) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g238) targetg237at32grade 32 13 18 {2}
    [(1,2,false,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (11,0,false,0), (15,12,true,0), (13,12,false,0), (7,6,true,0), (16,15,false,0), (17,15,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (14,12,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g238) (edge g2) targetg237at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g239 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg239 : Universal (edge g239) 19 :=
  combine_pieces g239 g46 g234 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 8 (by exact @boundg46) (by exact @boundg234) (by decide) (by decide)

def g237p0 : Rule (edge g237) :=
  labelled_rule g237 g4 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg239) (by decide) (by decide)

def g240 : Edges 17 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg240 : Universal (edge g240) 19 :=
  combine_pieces g240 g236 g161 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    12 12 (by exact @boundg236) (by exact @boundg161) (by decide) (by decide)

def g237p1 : Rule (edge g237) :=
  labelled_rule g237 g240 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg240) (by exact @boundg4) (by decide) (by decide)

theorem targetg237at32 : Universal (edge g237) 32 :=
  ScoreSeed.by_scores ([g237p0, g237p1] : List (Rule (edge g237))).get 32 13 18 (by decide) (PortOrder.turn_middle (D:=edge g237) (E:=edge g238) (by decide) targetg237at32mid (by decide))

theorem fixed34s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 2 true) 32 :=
  SingleCatalog.placed _ g237 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg237at32) (by decide)

def cell34s0 : ShortWindow.Cell := ⟨34,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 2 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site034Labels ForkSavingsGroup1.site034Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed34s1)⟩

theorem fixed35s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 2 true) 32 :=
  SingleCatalog.placed _ g237 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg237at32) (by decide)

def cell35s0 : ShortWindow.Cell := ⟨35,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 6 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site035Labels ForkSavingsGroup1.site035Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed35s1)⟩

def g241 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g242 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle17grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g242) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g242) middle17grade 32 12 18 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (15,12,true,0), (13,12,false,0), (16,15,true,0), (17,15,true,0), (14,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g242) (edge g2) middle17grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g243 : Edges 17 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g244 : Edges 9 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,4), (8,4)]

theorem boundg244 : Universal (edge g244) 11 :=
  LeafCertificates.relabel g244 PendantCorners07.g32 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PendantCorners07.boundg32) (by decide)

theorem boundg243 : Universal (edge g243) 19 :=
  combine_pieces g243 g94 g244 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg94) (by exact @boundg244) (by decide) (by decide)

def g241p0 : Rule (edge g241) :=
  labelled_rule g241 g243 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg243) (by exact @boundg4) (by decide) (by decide)

def g245 : Edges 17 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g246 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g247 : Edges 9 := [(2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g248 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg248 : Universal (edge g248) 9 :=
  LeafCertificates.relabel g248 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg247 : Universal (edge g247) 10 :=
  combine_pieces g247 g248 g13 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg248) (by exact @boundg13) (by decide) (by decide)

def g246p1 : Rule (edge g246) :=
  labelled_rule g246 g4 g247 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg247) (by decide) (by decide)

def g249 : Edges 4 := []

def g250 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

theorem boundg249 : Universal (edge g249) 4 :=
  LeafCertificates.relabel g249 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg250 : Universal (edge g250) 8 :=
  LeafCertificates.relabel g250 g96 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg96) (by decide)

def g246p5 : Rule (edge g246) :=
  labelled_rule g246 g249 g250 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg249) (by exact @boundg250) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 16 :=
  by_window ([g246p1, g246p5] : List (Rule (edge g246))).get 16 0 8 (by decide) (by decide)

theorem boundg245 : Universal (edge g245) 20 :=
  combine_pieces g245 g246 g20 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg246) (by exact @boundg20) (by decide) (by decide)

def g241p1 : Rule (edge g241) :=
  labelled_rule g241 g4 g245 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg245) (by decide) (by decide)

theorem proofr38s0 : Universal (edge g241) 32 :=
  ScoreSeed.by_scores ([g241p0, g241p1] : List (Rule (edge g241))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g241) (E:=edge g242) (by decide) middle17 (by decide))

theorem fixed38s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g19) 2 2 false) 32 :=
  SingleCatalog.placed _ g241 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr38s0) (by decide)

def cell38s0 : ShortWindow.Cell := ⟨38,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g18) 3 true (edge ForkSavingsGroup2.g19) 2
    ForkSavingsGroup2.site038Labels ForkSavingsGroup2.site038Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed38s0)⟩

def g251 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g252 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle18grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g252) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g252) middle18grade 32 12 18 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g252) (edge g2) middle18grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g253 : Edges 17 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg253 : Universal (edge g253) 19 :=
  combine_pieces g253 g165 g244 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg165) (by exact @boundg244) (by decide) (by decide)

def g251p0 : Rule (edge g251) :=
  labelled_rule g251 g253 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg253) (by exact @boundg4) (by decide) (by decide)

def g254 : Edges 17 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg254 : Universal (edge g254) 20 :=
  combine_pieces g254 g246 g47 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg246) (by exact @boundg47) (by decide) (by decide)

def g251p1 : Rule (edge g251) :=
  labelled_rule g251 g4 g254 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg254) (by decide) (by decide)

theorem proofr38s1 : Universal (edge g251) 32 :=
  ScoreSeed.by_scores ([g251p0, g251p1] : List (Rule (edge g251))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g251) (E:=edge g252) (by decide) middle18 (by decide))

theorem fixed38s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g19) 2 2 true) 32 :=
  SingleCatalog.placed _ g251 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr38s1) (by decide)

def cell38s1 : ShortWindow.Cell := ⟨38,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g18) 3 true (edge ForkSavingsGroup2.g19) 2
    ForkSavingsGroup2.site038Labels ForkSavingsGroup2.site038Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed38s1)⟩

def cells : List ShortWindow.Cell := [cell20s0, cell21s0, cell20s1, cell21s1, cell22s0, cell23s0, cell22s1, cell23s1, cell24s0, cell25s0, cell25s1, cell26s0, cell27s0, cell26s1, cell27s1, cell28s1, cell29s1, cell28s0, cell29s0, cell31s0, cell32s0, cell33s0, cell32s1, cell33s1, cell34s1, cell35s1, cell34s0, cell35s0, cell38s0, cell38s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group1
