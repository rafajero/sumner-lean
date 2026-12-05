import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group4
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13), (15,13)]

def g1 : Edges 12 := [(0,1), (0,3), (3,4), (4,5), (4,6), (4,7), (8,3), (9,8), (10,9), (11,9)]

def g2 : Edges 3 := []

def g3 : Edges 11 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6), (7,2), (8,7), (9,8), (10,8)]

def g4 : Edges 1 := []

def g5 : Edges 7 := [(0,1), (0,2), (3,2), (4,3), (5,4), (6,4)]

def g6 : Edges 0 := []

def g7 : Edges 6 := [(2,1), (3,2), (4,3), (5,3)]

theorem boundg6 : Universal (edge g6) 0 :=
  LeafCertificates.relabel g6 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg7 : Universal (edge g7) 6 :=
  LeafCertificates.relabel g7 PortBatch.g306 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g5p0 : Rule (edge g5) :=
  labelled_rule g5 g6 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g8 : Edges 2 := []

def g9 : Edges 4 := [(0,1), (0,2), (3,2)]

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 PortBatch.g8 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g5p4 : Rule (edge g5) :=
  labelled_rule g5 g8 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  by_window ([g5p0, g5p4] : List (Rule (edge g5))).get 8 0 4 (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g3p3 : Rule (edge g3) :=
  labelled_rule g3 g5 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg5) (by exact @boundg2) (by decide) (by decide)

def g10 : Edges 10 := [(0,1), (0,2), (2,3), (3,4), (3,5), (6,2), (7,6), (8,7), (9,7)]

def g11 : Edges 6 := [(0,1), (3,2), (4,3), (5,3)]

def g12 : Edges 3 := [(0,1), (0,2)]

theorem boundg11 : Universal (edge g11) 6 :=
  LeafCertificates.relabel g11 PortPilot.g15 ([0, 5, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

theorem boundg12 : Universal (edge g12) 4 :=
  LeafCertificates.relabel g12 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g10p2 : Rule (edge g10) :=
  labelled_rule g10 g11 g12 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g10p3 : Rule (edge g10) :=
  labelled_rule g10 g5 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg5) (by exact @boundg8) (by decide) (by decide)

def g13 : Edges 9 := [(0,1), (0,2), (2,3), (3,4), (5,2), (6,5), (7,6), (8,6)]

def g14 : Edges 8 := [(1,2), (2,3), (4,1), (5,4), (6,5), (7,5)]

def g15 : Edges 7 := [(0,1), (1,2), (3,0), (4,3), (5,4), (6,4)]

def g16 : Edges 4 := [(0,1), (1,2), (3,0)]

theorem boundg16 : Universal (edge g16) 4 :=
  LeafCertificates.relabel g16 PortPilot.g12 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g15p4 : Rule (edge g15) :=
  labelled_rule g15 g8 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 6 := [(0,1), (1,2), (3,0), (4,3), (5,4)]

theorem boundg17 : Universal (edge g17) 6 :=
  linear g17 ([3, 4, 5, 2, 1, 0]).get (by decide) (by decide)

def g15p5 : Rule (edge g15) :=
  labelled_rule g15 g6 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg6) (by exact @boundg17) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 8 :=
  by_window ([g15p4, g15p5] : List (Rule (edge g15))).get 8 0 4 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 1 :=
  LeafCertificates.relabel g4 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  combine_pieces g14 g15 g4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg15) (by exact @boundg4) (by decide) (by decide)

def g13p0 : Rule (edge g13) :=
  labelled_rule g13 g6 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg6) (by exact @boundg14) (by decide) (by decide)

def g18 : Edges 6 := [(0,1), (0,2), (2,3), (3,4), (5,2)]

def g19 : Edges 3 := [(0,1)]

def g20 : Edges 2 := [(0,1)]

theorem boundg19 : Universal (edge g19) 3 :=
  LeafCertificates.relabel g19 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

theorem boundg20 : Universal (edge g20) 2 :=
  LeafCertificates.relabel g20 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g18p2 : Rule (edge g18) :=
  labelled_rule g18 g19 g20 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2]).get
    3 2 (by exact @boundg19) (by exact @boundg20) (by decide) (by decide)

def g18p3 : Rule (edge g18) :=
  labelled_rule g18 g9 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg9) (by exact @boundg4) (by decide) (by decide)

def g21 : Edges 5 := [(0,1), (0,2), (2,3), (4,2)]

theorem boundg21 : Universal (edge g21) 5 :=
  LeafCertificates.relabel g21 PortBatch.g314 ([1, 2, 0, 4, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g18p4 : Rule (edge g18) :=
  labelled_rule g18 g21 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg21) (by exact @boundg6) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 6 :=
  by_window ([g18p2, g18p3, g18p4] : List (Rule (edge g18))).get 6 3 0 (by decide) (by decide)

def g13p6 : Rule (edge g13) :=
  labelled_rule g13 g8 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg8) (by exact @boundg18) (by decide) (by decide)

def g22 : Edges 3 := [(1,0), (2,0)]

def g23 : Edges 5 := [(0,1), (0,2), (2,3), (3,4)]

theorem boundg22 : Universal (edge g22) 4 :=
  LeafCertificates.relabel g22 g12 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg23 : Universal (edge g23) 5 :=
  PortSmall.certified g23 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([0, 4, 1, 2, 3]).get, ([1, 2, 3, 4, 0]).get, ([3, 4, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g13p5 : Rule (edge g13) :=
  labelled_rule g13 g22 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 10 :=
  by_window ([g13p0, g13p6, g13p5] : List (Rule (edge g13))).get 10 0 5 (by decide) (by decide)

def g10p4 : Rule (edge g10) :=
  labelled_rule g10 g13 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg13) (by exact @boundg6) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 12 :=
  by_window ([g10p2, g10p3, g10p4] : List (Rule (edge g10))).get 12 6 0 (by decide) (by decide)

def g3p4 : Rule (edge g3) :=
  labelled_rule g3 g10 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg10) (by exact @boundg6) (by decide) (by decide)

def g24 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg24 : Universal (edge g24) 6 :=
  LeafCertificates.relabel g24 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g3p2 : Rule (edge g3) :=
  labelled_rule g3 g11 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 6 (by exact @boundg11) (by exact @boundg24) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 15 :=
  by_window ([g3p3, g3p4, g3p2] : List (Rule (edge g3))).get 15 6 0 (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 15 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 3 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g25 : Edges 15 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9), (7,10), (11,6), (12,11), (13,12), (14,12)]

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g1 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 2 (by exact @boundg1) (by exact @boundg8) (by decide) (by decide)

def g26 : Edges 10 := [(0,1), (1,2), (2,4), (2,5), (3,2), (7,6), (8,7), (9,7)]

def g27 : Edges 6 := [(0,1), (1,2), (2,4), (2,5), (3,2)]

def g28 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg27 : Universal (edge g27) 7 :=
  LeafCertificates.relabel g27 PortBatch.g116 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem boundg28 : Universal (edge g28) 5 :=
  LeafCertificates.relabel g28 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg26 : Universal (edge g26) 11 :=
  combine_pieces g26 g27 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 5 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g25p6 : Rule (edge g25) :=
  labelled_rule g25 g26 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg26) (by exact @boundg24) (by decide) (by decide)

def g29 : Edges 14 := [(0,1), (0,5), (1,2), (2,4), (3,2), (5,6), (6,7), (6,8), (6,9), (10,5), (11,10), (12,11), (13,11)]

def g30 : Edges 9 := [(0,1), (1,2), (2,4), (3,2), (6,5), (7,6), (8,6)]

def g31 : Edges 5 := [(0,1), (1,2), (2,4), (3,2)]

theorem boundg31 : Universal (edge g31) 5 :=
  LeafCertificates.relabel g31 PortPilot.g20 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

theorem boundg30 : Universal (edge g30) 9 :=
  combine_pieces g30 g28 g31 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 5 (by exact @boundg28) (by exact @boundg31) (by decide) (by decide)

def g29p5 : Rule (edge g29) :=
  labelled_rule g29 g30 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 6 (by exact @boundg30) (by exact @boundg24) (by decide) (by decide)

def g29p2 : Rule (edge g29) :=
  labelled_rule g29 g1 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 1 (by exact @boundg1) (by exact @boundg4) (by decide) (by decide)

def g32 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,1), (7,6), (8,7), (9,7)]

def g33 : Edges 3 := [(0,2), (1,0)]

def g34 : Edges 5 := [(2,1), (3,2), (4,2)]

theorem boundg34 : Universal (edge g34) 5 :=
  LeafCertificates.relabel g34 PortBatch.g350 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g34 g24 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 6 (by exact @boundg34) (by exact @boundg24) (by decide) (by decide)

def g35 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g36 : Edges 5 := [(0,1), (2,1), (3,2), (4,3)]

theorem boundg36 : Universal (edge g36) 5 :=
  LeafCertificates.relabel g36 g23 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg23) (by decide)

def g35p4 : Rule (edge g35) :=
  labelled_rule g35 g6 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg6) (by exact @boundg36) (by decide) (by decide)

def g37 : Edges 3 := [(0,1), (2,1)]

theorem boundg37 : Universal (edge g37) 4 :=
  LeafCertificates.relabel g37 g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

def g35p3 : Rule (edge g35) :=
  labelled_rule g35 g8 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg37) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 8 :=
  by_window ([g35p4, g35p3] : List (Rule (edge g35))).get 8 0 4 (by decide) (by decide)

def g32p2 : Rule (edge g32) :=
  labelled_rule g32 g35 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

def g38 : Edges 6 := [(0,1), (1,2), (2,3), (2,4), (2,5)]

theorem boundg38 : Universal (edge g38) 8 :=
  LeafCertificates.relabel g38 PortBatch.g119 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g32p6 : Rule (edge g32) :=
  labelled_rule g32 g22 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg22) (by exact @boundg38) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 14 :=
  by_window ([g32p1, g32p2, g32p6] : List (Rule (edge g32))).get 14 4 3 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 3 :=
  LeafCertificates.relabel g33 PortPilot.g22 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g32 g33 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg32) (by exact @boundg33) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 20 :=
  by_window ([g29p5, g29p2, g29p1] : List (Rule (edge g29))).get 20 9 1 (by decide) (by decide)

def g25p4 : Rule (edge g25) :=
  labelled_rule g25 g29 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg29) (by exact @boundg6) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 22 :=
  by_window ([g25p2, g25p6, g25p4] : List (Rule (edge g25))).get 22 11 0 (by decide) (by decide)

def g0p4 : Rule (edge g0) :=
  labelled_rule g0 g25 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg25) (by exact @boundg6) (by decide) (by decide)

def g39 : Edges 11 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2), (8,7), (9,8), (10,8)]

def g40 : Edges 7 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2)]

theorem boundg40 : Universal (edge g40) 9 :=
  LeafCertificates.relabel g40 PortBatch.g114 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg39 : Universal (edge g39) 12 :=
  combine_pieces g39 g40 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 5 (by exact @boundg40) (by exact @boundg28) (by decide) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g39 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg39) (by exact @boundg24) (by decide) (by decide)

theorem proofr80s0 : Universal (edge g0) 28 :=
  by_window ([g0p2, g0p4, g0p7] : List (Rule (edge g0))).get 28 12 0 (by decide) (by decide)

theorem fixed80s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g83) 7 0 false) 28 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr80s0) (by decide)

def cell80s1 : ShortWindow.Cell := ⟨80,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 8 false (edge ForkSavingsGroup4.g83) 7
    ForkSavingsGroup4.site080Labels ForkSavingsGroup4.site080Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed80s0)⟩

def g41 : Edges 16 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14), (13,15)]

def g42 : Edges 12 := [(0,1), (0,3), (3,4), (4,5), (4,6), (4,7), (8,3), (9,8), (9,10), (9,11)]

def g43 : Edges 11 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6), (7,2), (8,7), (8,9), (8,10)]

def g44 : Edges 10 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6), (7,2)]

def g45 : Edges 8 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6), (7,2)]

def g45p3 : Rule (edge g45) :=
  labelled_rule g45 g9 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3]).get
    4 3 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g19 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2]).get
    3 6 (by exact @boundg19) (by exact @boundg24) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 11 :=
  by_window ([g45p3, g45p2] : List (Rule (edge g45))).get 11 3 3 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 11 :=
  combine_pieces g44 g45 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg45) (by exact @boundg8) (by decide) (by decide)

def g43p8 : Rule (edge g43) :=
  labelled_rule g43 g6 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg6) (by exact @boundg44) (by decide) (by decide)

def g46 : Edges 6 := [(0,1), (3,2), (3,4), (3,5)]

theorem boundg46 : Universal (edge g46) 6 :=
  LeafCertificates.relabel g46 PortPilot.g39 ([5, 0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g46 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 6 (by exact @boundg46) (by exact @boundg24) (by decide) (by decide)

def g47 : Edges 7 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6)]

def g47p3 : Rule (edge g47) :=
  labelled_rule g47 g12 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @boundg12) (by exact @boundg2) (by decide) (by decide)

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g20 g24 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 6 (by exact @boundg20) (by exact @boundg24) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 10 :=
  by_window ([g47p3, g47p2] : List (Rule (edge g47))).get 10 2 3 (by decide) (by decide)

def g43p7 : Rule (edge g43) :=
  labelled_rule g43 g12 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg12) (by exact @boundg47) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 16 :=
  by_window ([g43p8, g43p2, g43p7] : List (Rule (edge g43))).get 16 0 6 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 16 :=
  combine_pieces g42 g43 g4 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg43) (by exact @boundg4) (by decide) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g42 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g48 : Edges 15 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9), (7,10), (11,6), (12,11), (12,13), (12,14)]

def g49 : Edges 10 := [(0,1), (1,2), (2,4), (2,5), (3,2), (7,6), (7,8), (7,9)]

def g50 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg50 : Universal (edge g50) 6 :=
  LeafCertificates.relabel g50 g24 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg24) (by decide)

theorem boundg49 : Universal (edge g49) 11 :=
  combine_pieces g49 g50 g27 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @boundg50) (by exact @boundg27) (by decide) (by decide)

def g48p6 : Rule (edge g48) :=
  labelled_rule g48 g49 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg49) (by exact @boundg24) (by decide) (by decide)

def g48p2 : Rule (edge g48) :=
  labelled_rule g48 g42 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg42) (by exact @boundg8) (by decide) (by decide)

def g51 : Edges 14 := [(0,1), (0,5), (1,2), (2,4), (3,2), (5,6), (6,7), (6,8), (6,9), (10,5), (11,10), (11,12), (11,13)]

def g52 : Edges 9 := [(0,1), (1,2), (2,4), (3,2), (6,5), (6,7), (6,8)]

theorem boundg52 : Universal (edge g52) 9 :=
  combine_pieces g52 g50 g31 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @boundg50) (by exact @boundg31) (by decide) (by decide)

def g51p5 : Rule (edge g51) :=
  labelled_rule g51 g52 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 6 (by exact @boundg52) (by exact @boundg24) (by decide) (by decide)

def g53 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,1), (7,6), (7,8), (7,9)]

def g54 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,1)]

def g55 : Edges 7 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg55 : Universal (edge g55) 10 :=
  LeafCertificates.relabel g55 PortBatch.g843 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  combine_pieces g54 g55 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg55) (by exact @boundg8) (by decide) (by decide)

def g53p7 : Rule (edge g53) :=
  labelled_rule g53 g6 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg6) (by exact @boundg54) (by decide) (by decide)

def g56 : Edges 5 := [(2,1), (2,3), (2,4)]

theorem boundg56 : Universal (edge g56) 6 :=
  LeafCertificates.relabel g56 PortBatch.g446 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g53p1 : Rule (edge g53) :=
  labelled_rule g53 g56 g24 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 6 (by exact @boundg56) (by exact @boundg24) (by decide) (by decide)

def g53p6 : Rule (edge g53) :=
  labelled_rule g53 g12 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg12) (by exact @boundg38) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 14 :=
  by_window ([g53p7, g53p1, g53p6] : List (Rule (edge g53))).get 14 0 6 (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g53 g33 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg53) (by exact @boundg33) (by decide) (by decide)

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g42 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @boundg42) (by exact @boundg4) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 20 :=
  by_window ([g51p5, g51p1, g51p2] : List (Rule (edge g51))).get 20 9 1 (by decide) (by decide)

def g48p4 : Rule (edge g48) :=
  labelled_rule g48 g51 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg51) (by exact @boundg6) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 22 :=
  by_window ([g48p6, g48p2, g48p4] : List (Rule (edge g48))).get 22 11 0 (by decide) (by decide)

def g41p4 : Rule (edge g41) :=
  labelled_rule g41 g48 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg48) (by exact @boundg6) (by decide) (by decide)

def g57 : Edges 11 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2), (8,7), (8,9), (8,10)]

theorem boundg57 : Universal (edge g57) 13 :=
  combine_pieces g57 g40 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg40) (by exact @boundg50) (by decide) (by decide)

def g41p7 : Rule (edge g41) :=
  labelled_rule g41 g57 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 6 (by exact @boundg57) (by exact @boundg24) (by decide) (by decide)

theorem proofr80s1 : Universal (edge g41) 28 :=
  by_window ([g41p2, g41p4, g41p7] : List (Rule (edge g41))).get 28 13 0 (by decide) (by decide)

theorem fixed80s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g83) 7 0 true) 28 :=
  SingleCatalog.placed _ g41 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr80s1) (by decide)

def cell80s0 : ShortWindow.Cell := ⟨80,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 8 false (edge ForkSavingsGroup4.g83) 7
    ForkSavingsGroup4.site080Labels ForkSavingsGroup4.site080Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed80s1)⟩

def g58 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13), (15,13)]

def g59 : Edges 12 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7), (8,3), (9,8), (10,9), (11,9)]

def g60 : Edges 11 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (8,7), (9,8), (10,8)]

def g61 : Edges 6 := [(1,0), (2,3), (2,4), (2,5)]

theorem boundg61 : Universal (edge g61) 6 :=
  LeafCertificates.relabel g61 g46 ([1, 0, 3, 2, 4, 5]).get false (by decide) (by decide) (by exact @boundg46) (by decide)

def g60p2 : Rule (edge g60) :=
  labelled_rule g60 g28 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg28) (by exact @boundg61) (by decide) (by decide)

def g62 : Edges 8 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2)]

theorem boundg62 : Universal (edge g62) 10 :=
  LeafCertificates.relabel g62 PendantCorners06.g121 ([2, 3, 1, 0, 5, 6, 7, 4]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg121) (by decide)

def g60p8 : Rule (edge g60) :=
  labelled_rule g60 g8 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg8) (by exact @boundg62) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 15 :=
  by_window ([g60p2, g60p8] : List (Rule (edge g60))).get 15 2 6 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 15 :=
  combine_pieces g59 g60 g4 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg60) (by exact @boundg4) (by decide) (by decide)

def g58p2 : Rule (edge g58) :=
  labelled_rule g58 g2 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 15 (by exact @boundg2) (by exact @boundg59) (by decide) (by decide)

def g63 : Edges 15 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (6,7), (7,8), (7,9), (7,10), (11,6), (12,11), (13,12), (14,12)]

def g64 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,7), (6,8), (6,9)]

def g65 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,2)]

theorem boundg65 : Universal (edge g65) 7 :=
  LeafCertificates.relabel g65 g27 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg64 : Universal (edge g64) 11 :=
  combine_pieces g64 g24 g65 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @boundg24) (by exact @boundg65) (by decide) (by decide)

def g63p6 : Rule (edge g63) :=
  labelled_rule g63 g28 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg28) (by exact @boundg64) (by decide) (by decide)

def g66 : Edges 14 := [(1,0), (2,1), (2,3), (4,2), (5,0), (5,6), (6,7), (6,8), (6,9), (10,5), (11,10), (12,11), (13,11)]

def g67 : Edges 9 := [(1,0), (2,1), (2,3), (4,2), (5,6), (5,7), (5,8)]

theorem boundg67 : Universal (edge g67) 9 :=
  LeafCertificates.relabel g67 PendantCorners06.g178 ([6, 5, 0, 8, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg178) (by decide)

def g66p5 : Rule (edge g66) :=
  labelled_rule g66 g28 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 9 (by exact @boundg28) (by exact @boundg67) (by decide) (by decide)

def g68 : Edges 3 := [(0,1), (2,0)]

def g69 : Edges 10 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,6), (8,7), (9,7)]

theorem boundg68 : Universal (edge g68) 3 :=
  LeafCertificates.relabel g68 g33 ([0, 2, 1]).get false (by decide) (by decide) (by exact @boundg33) (by decide)

def g70 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg70 : Universal (edge g70) 7 :=
  LeafCertificates.relabel g70 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g69p2 : Rule (edge g69) :=
  labelled_rule g69 g70 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

def g71 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg71 : Universal (edge g71) 6 :=
  LeafCertificates.relabel g71 g56 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg56) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g28 g71 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg28) (by exact @boundg71) (by decide) (by decide)

def g72 : Edges 6 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

def g73 : Edges 2 := [(1,0)]

theorem boundg73 : Universal (edge g73) 2 :=
  LeafCertificates.relabel g73 g20 ([1, 0]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

def g72p2 : Rule (edge g72) :=
  labelled_rule g72 g73 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg73) (by exact @boundg2) (by decide) (by decide)

def g72p1 : Rule (edge g72) :=
  labelled_rule g72 g6 g71 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg6) (by exact @boundg71) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 8 :=
  by_window ([g72p2, g72p1] : List (Rule (edge g72))).get 8 0 3 (by decide) (by decide)

def g69p6 : Rule (edge g69) :=
  labelled_rule g69 g22 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg22) (by exact @boundg72) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 13 :=
  by_window ([g69p2, g69p1, g69p6] : List (Rule (edge g69))).get 13 4 3 (by decide) (by decide)

def g66p1 : Rule (edge g66) :=
  labelled_rule g66 g68 g69 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 13 (by exact @boundg68) (by exact @boundg69) (by decide) (by decide)

def g66p2 : Rule (edge g66) :=
  labelled_rule g66 g4 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 15 (by exact @boundg4) (by exact @boundg59) (by decide) (by decide)

def g74 : Edges 13 := [(1,0), (2,1), (2,3), (4,0), (4,5), (5,6), (5,7), (5,8), (9,4), (10,9), (11,10), (12,10)]

def g75 : Edges 8 := [(1,0), (2,1), (2,3), (4,5), (4,6), (4,7)]

def g76 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg76 : Universal (edge g76) 4 :=
  LeafCertificates.relabel g76 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem boundg75 : Universal (edge g75) 8 :=
  combine_pieces g75 g24 g76 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg24) (by exact @boundg76) (by decide) (by decide)

def g74p4 : Rule (edge g74) :=
  labelled_rule g74 g28 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg28) (by exact @boundg75) (by decide) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g20 g69 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 13 (by exact @boundg20) (by exact @boundg69) (by decide) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g6 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg6) (by exact @boundg59) (by decide) (by decide)

def g77 : Edges 9 := [(1,0), (2,1), (2,3), (4,0), (4,5), (5,6), (5,7), (5,8)]

def g78 : Edges 5 := [(1,0), (2,1), (2,3), (4,0)]

theorem boundg78 : Universal (edge g78) 5 :=
  PortSmall.certified g78 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 2, 3, 4]).get, ([2, 0, 3, 4, 1]).get, ([3, 2, 1, 4, 0]).get, ([0, 2, 1, 4, 3]).get, ([1, 3, 0, 2, 4]).get, ([1, 4, 2, 3, 0]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g77p5 : Rule (edge g77) :=
  labelled_rule g77 g78 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 3 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

def g79 : Edges 8 := [(1,0), (1,2), (3,4), (4,5), (4,6), (4,7)]

def g80 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

def g81 : Edges 3 := [(1,0), (1,2)]

theorem boundg80 : Universal (edge g80) 7 :=
  LeafCertificates.relabel g80 PortPilot.g3 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg81 : Universal (edge g81) 4 :=
  LeafCertificates.relabel g81 g37 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg37) (by decide)

theorem boundg79 : Universal (edge g79) 9 :=
  combine_pieces g79 g80 g81 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg80) (by exact @boundg81) (by decide) (by decide)

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g79 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg79) (by exact @boundg6) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 12 :=
  by_window ([g77p5, g77p0] : List (Rule (edge g77))).get 12 5 0 (by decide) (by decide)

def g74p9 : Rule (edge g74) :=
  labelled_rule g74 g22 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg22) (by exact @boundg77) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 17 :=
  by_window ([g74p4, g74p1, g74p2, g74p9] : List (Rule (edge g74))).get 17 0 8 (by decide) (by decide)

def g66p4 : Rule (edge g66) :=
  labelled_rule g66 g6 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg6) (by exact @boundg74) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 18 :=
  by_window ([g66p5, g66p1, g66p2, g66p4] : List (Rule (edge g66))).get 18 0 9 (by decide) (by decide)

def g63p4 : Rule (edge g63) :=
  labelled_rule g63 g6 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg6) (by exact @boundg66) (by decide) (by decide)

def g63p2 : Rule (edge g63) :=
  labelled_rule g63 g8 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 15 (by exact @boundg8) (by exact @boundg59) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 22 :=
  by_window ([g63p6, g63p4, g63p2] : List (Rule (edge g63))).get 22 0 11 (by decide) (by decide)

def g58p4 : Rule (edge g58) :=
  labelled_rule g58 g6 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg6) (by exact @boundg63) (by decide) (by decide)

def g82 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

theorem boundg82 : Universal (edge g82) 7 :=
  LeafCertificates.relabel g82 g80 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg80) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g82 g69 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    7 13 (by exact @boundg82) (by exact @boundg69) (by decide) (by decide)

theorem proofr81s0 : Universal (edge g58) 28 :=
  by_window ([g58p2, g58p4, g58p1] : List (Rule (edge g58))).get 28 0 13 (by decide) (by decide)

theorem fixed81s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g108) 7 0 false) 28 :=
  SingleCatalog.placed _ g58 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr81s0) (by decide)

def cell81s0 : ShortWindow.Cell := ⟨81,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 12 true (edge ForkSavingsGroup4.g108) 7
    ForkSavingsGroup4.site081Labels ForkSavingsGroup4.site081Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed81s0)⟩

def g83 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14), (13,15)]

def g84 : Edges 15 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7)]

def g85 : Edges 13 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7)]

def g86 : Edges 9 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7), (8,3)]

theorem boundg86 : Universal (edge g86) 10 :=
  combine_pieces g86 g62 g4 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg62) (by exact @boundg4) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g2 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg2) (by exact @boundg86) (by decide) (by decide)

def g87 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g88 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2)]

theorem boundg88 : Universal (edge g88) 9 :=
  LeafCertificates.relabel g88 g40 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg40) (by decide)

theorem boundg87 : Universal (edge g87) 13 :=
  combine_pieces g87 g88 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg88) (by exact @boundg24) (by decide) (by decide)

def g85p7 : Rule (edge g85) :=
  labelled_rule g85 g4 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg4) (by exact @boundg87) (by decide) (by decide)

def g89 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg89 : Universal (edge g89) 9 :=
  LeafCertificates.relabel g89 PendantCorners07.g48 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g82 g89 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    7 9 (by exact @boundg82) (by exact @boundg89) (by decide) (by decide)

def g90 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g91 : Edges 8 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7)]

def g92 : Edges 7 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6)]

theorem boundg92 : Universal (edge g92) 10 :=
  LeafCertificates.relabel g92 PendantCases.g35 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

theorem boundg91 : Universal (edge g91) 10 :=
  combine_pieces g91 g92 g4 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg92) (by exact @boundg4) (by decide) (by decide)

def g90p2 : Rule (edge g90) :=
  labelled_rule g90 g2 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg2) (by exact @boundg91) (by decide) (by decide)

def g90p7 : Rule (edge g90) :=
  labelled_rule g90 g6 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg6) (by exact @boundg87) (by decide) (by decide)

def g90p1 : Rule (edge g90) :=
  labelled_rule g90 g82 g72 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 8 (by exact @boundg82) (by exact @boundg72) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 17 :=
  by_window ([g90p2, g90p7, g90p1] : List (Rule (edge g90))).get 17 0 8 (by decide) (by decide)

def g85p12 : Rule (edge g85) :=
  labelled_rule g85 g6 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ())]).get
    0 17 (by exact @boundg6) (by exact @boundg90) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 18 :=
  by_window ([g85p2, g85p7, g85p1, g85p12] : List (Rule (edge g85))).get 18 0 9 (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 18 :=
  combine_pieces g84 g85 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg85) (by exact @boundg8) (by decide) (by decide)

def g83p13 : Rule (edge g83) :=
  labelled_rule g83 g6 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg6) (by exact @boundg84) (by decide) (by decide)

def g83p7 : Rule (edge g83) :=
  labelled_rule g83 g50 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg50) (by exact @boundg87) (by decide) (by decide)

theorem targetg83at28 : Universal (edge g83) 28 :=
  by_window ([g83p13, g83p7] : List (Rule (edge g83))).get 28 0 13 (by decide) (by decide)

theorem fixed81s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g108) 7 0 true) 28 :=
  SingleCatalog.placed _ g83 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg83at28) (by decide)

def cell81s1 : ShortWindow.Cell := ⟨81,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 12 true (edge ForkSavingsGroup4.g108) 7
    ForkSavingsGroup4.site081Labels ForkSavingsGroup4.site081Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed81s1)⟩

def g93 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (14,13), (15,13)]

def g94 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg94 : Universal (edge g94) 13 :=
  LeafCertificates.relabel g94 g57 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]).get true (by decide) (by decide) (by exact @boundg57) (by decide)

def g93p7 : Rule (edge g93) :=
  labelled_rule g93 g28 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg28) (by exact @boundg94) (by decide) (by decide)

def g95 : Edges 15 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,6), (12,11), (13,12), (14,12)]

def g96 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,2), (7,6), (8,6), (9,6)]

theorem boundg96 : Universal (edge g96) 11 :=
  LeafCertificates.relabel g96 g49 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9]).get true (by decide) (by decide) (by exact @boundg49) (by decide)

def g95p6 : Rule (edge g95) :=
  labelled_rule g95 g28 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg28) (by exact @boundg96) (by decide) (by decide)

def g97 : Edges 12 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3), (9,8), (10,9), (11,9)]

def g98 : Edges 11 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2), (8,7), (9,8), (10,8)]

def g99 : Edges 10 := [(1,0), (2,0), (6,2), (7,6), (8,7), (9,7)]

def g100 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4)]

def g101 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg101 : Universal (edge g101) 4 :=
  LeafCertificates.relabel g101 g76 ([2, 3, 1, 0]).get true (by decide) (by decide) (by exact @boundg76) (by decide)

def g100p4 : Rule (edge g100) :=
  labelled_rule g100 g8 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg101) (by decide) (by decide)

def g100p1 : Rule (edge g100) :=
  labelled_rule g100 g6 g70 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg6) (by exact @boundg70) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 9 :=
  by_window ([g100p4, g100p1] : List (Rule (edge g100))).get 9 0 4 (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 10 :=
  combine_pieces g99 g100 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg100) (by exact @boundg2) (by decide) (by decide)

def g98p3 : Rule (edge g98) :=
  labelled_rule g98 g99 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg99) (by exact @boundg6) (by decide) (by decide)

def g102 : Edges 6 := [(1,0), (3,2), (4,2), (5,2)]

theorem boundg102 : Universal (edge g102) 6 :=
  LeafCertificates.relabel g102 g61 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg61) (by decide)

def g98p2 : Rule (edge g98) :=
  labelled_rule g98 g28 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg28) (by exact @boundg102) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 16 :=
  by_window ([g98p3, g98p2] : List (Rule (edge g98))).get 16 5 0 (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 16 :=
  combine_pieces g97 g98 g4 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg98) (by exact @boundg4) (by decide) (by decide)

def g95p2 : Rule (edge g95) :=
  labelled_rule g95 g8 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 16 (by exact @boundg8) (by exact @boundg97) (by decide) (by decide)

def g103 : Edges 14 := [(1,0), (2,1), (2,3), (4,2), (5,0), (5,6), (7,6), (8,6), (9,6), (10,5), (11,10), (12,11), (13,11)]

def g104 : Edges 9 := [(1,0), (2,1), (2,3), (4,2), (6,5), (7,5), (8,5)]

theorem boundg104 : Universal (edge g104) 9 :=
  LeafCertificates.relabel g104 g52 ([0, 1, 2, 3, 4, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @boundg52) (by decide)

def g103p5 : Rule (edge g103) :=
  labelled_rule g103 g28 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 9 (by exact @boundg28) (by exact @boundg104) (by decide) (by decide)

def g103p2 : Rule (edge g103) :=
  labelled_rule g103 g4 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 16 (by exact @boundg4) (by exact @boundg97) (by decide) (by decide)

def g105 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,6), (8,7), (9,7)]

def g106 : Edges 5 := [(2,1), (3,1), (4,1)]

theorem boundg106 : Universal (edge g106) 6 :=
  LeafCertificates.relabel g106 g71 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg71) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g28 g106 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg28) (by exact @boundg106) (by decide) (by decide)

def g107 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

theorem boundg107 : Universal (edge g107) 10 :=
  LeafCertificates.relabel g107 PortBatch.g898 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

def g105p7 : Rule (edge g105) :=
  labelled_rule g105 g8 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg8) (by exact @boundg107) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 15 :=
  by_window ([g105p1, g105p7] : List (Rule (edge g105))).get 15 2 6 (by decide) (by decide)

def g103p1 : Rule (edge g103) :=
  labelled_rule g103 g68 g105 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 15 (by exact @boundg68) (by exact @boundg105) (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 20 :=
  by_window ([g103p5, g103p2, g103p1] : List (Rule (edge g103))).get 20 1 9 (by decide) (by decide)

def g95p4 : Rule (edge g95) :=
  labelled_rule g95 g6 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg6) (by exact @boundg103) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 22 :=
  by_window ([g95p6, g95p2, g95p4] : List (Rule (edge g95))).get 22 0 11 (by decide) (by decide)

def g93p4 : Rule (edge g93) :=
  labelled_rule g93 g6 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg6) (by exact @boundg95) (by decide) (by decide)

theorem proofr82s0 : Universal (edge g93) 28 :=
  by_window ([g93p7, g93p4] : List (Rule (edge g93))).get 28 0 13 (by decide) (by decide)

theorem fixed82s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g122) 7 0 false) 28 :=
  SingleCatalog.placed _ g93 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr82s0) (by decide)

def cell82s0 : ShortWindow.Cell := ⟨82,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g121) 12 true (edge ForkSavingsGroup4.g122) 7
    ForkSavingsGroup4.site082Labels ForkSavingsGroup4.site082Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed82s0)⟩

def g108 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (13,14), (13,15)]

def g109 : Edges 12 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3), (9,8), (9,10), (9,11)]

def g110 : Edges 11 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2), (8,7), (8,9), (8,10)]

def g111 : Edges 10 := [(1,0), (2,0), (6,2), (7,6), (7,8), (7,9)]

def g112 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (4,5), (4,6)]

def g113 : Edges 6 := [(1,0), (2,0), (3,2)]

theorem boundg113 : Universal (edge g113) 6 :=
  LeafCertificates.relabel g113 PortBatch.g111 ([0, 1, 2, 5, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g112p4 : Rule (edge g112) :=
  labelled_rule g112 g6 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg6) (by exact @boundg113) (by decide) (by decide)

def g112p3 : Rule (edge g112) :=
  labelled_rule g112 g12 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg12) (by exact @boundg22) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 10 :=
  by_window ([g112p4, g112p3] : List (Rule (edge g112))).get 10 0 4 (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 10 :=
  combine_pieces g111 g112 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg112) (by exact @boundg2) (by decide) (by decide)

def g110p3 : Rule (edge g110) :=
  labelled_rule g110 g111 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg111) (by exact @boundg6) (by decide) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g50 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg50) (by exact @boundg102) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 16 :=
  by_window ([g110p3, g110p2] : List (Rule (edge g110))).get 16 6 0 (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 16 :=
  combine_pieces g109 g110 g4 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg110) (by exact @boundg4) (by decide) (by decide)

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g2 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 16 (by exact @boundg2) (by exact @boundg109) (by decide) (by decide)

def g108p7 : Rule (edge g108) :=
  labelled_rule g108 g50 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg50) (by exact @boundg94) (by decide) (by decide)

def g114 : Edges 15 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7)]

def g115 : Edges 13 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7)]

noncomputable def middle0grade : Fin 13 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g115) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g115) middle0grade 19 7 9 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (6,2,false,0), (12,7,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g115) (edge g4) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g116 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (11,7)]

def g117 : Edges 9 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (8,7)]

def g118 : Edges 5 := [(1,0), (3,0), (4,3)]

theorem boundg118 : Universal (edge g118) 5 :=
  LeafCertificates.relabel g118 PortBatch.g518 ([1, 2, 4, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g117p2 : Rule (edge g117) :=
  labelled_rule g117 g2 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg2) (by exact @boundg118) (by decide) (by decide)

def g117p7 : Rule (edge g117) :=
  labelled_rule g117 g4 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0]).get
    1 9 (by exact @boundg4) (by exact @boundg88) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 12 :=
  by_window ([g117p2, g117p7] : List (Rule (edge g117))).get 12 1 5 (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 12 :=
  combine_pieces g116 g117 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8]).get
    12 3 (by exact @boundg117) (by exact @boundg2) (by decide) (by decide)

def g115p8 : Rule (edge g115) :=
  labelled_rule g115 g116 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg116) (by exact @boundg6) (by decide) (by decide)

def g115p7 : Rule (edge g115) :=
  labelled_rule g115 g4 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg4) (by exact @boundg94) (by decide) (by decide)

def g115p1 : Rule (edge g115) :=
  labelled_rule g115 g82 g107 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    7 10 (by exact @boundg82) (by exact @boundg107) (by decide) (by decide)

def g119 : Edges 9 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3)]

def g120 : Edges 8 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2)]

def g120p2 : Rule (edge g120) :=
  labelled_rule g120 g4 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg4) (by exact @boundg102) (by decide) (by decide)

def g120p1 : Rule (edge g120) :=
  labelled_rule g120 g6 g107 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg6) (by exact @boundg107) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 12 :=
  by_window ([g120p2, g120p1] : List (Rule (edge g120))).get 12 0 6 (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 12 :=
  combine_pieces g119 g120 g4 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg120) (by exact @boundg4) (by decide) (by decide)

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g2 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg2) (by exact @boundg119) (by decide) (by decide)

def g121 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,6)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g121) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g121) middle1grade 18 7 9 {2}
    [(1,2,true,0), (4,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,2,false,0), (11,6,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g121) (edge g4) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g122 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (10,6)]

def g123 : Edges 8 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (7,6)]

def g123p2 : Rule (edge g123) :=
  labelled_rule g123 g8 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg8) (by exact @boundg118) (by decide) (by decide)

def g124 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,0), (6,5)]

def g125 : Edges 3 := [(1,0), (2,1)]

theorem boundg125 : Universal (edge g125) 3 :=
  LeafCertificates.relabel g125 g68 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg68) (by decide)

def g124p1 : Rule (edge g124) :=
  labelled_rule g124 g68 g125 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2)]).get
    3 3 (by exact @boundg68) (by exact @boundg125) (by decide) (by decide)

def g124p2 : Rule (edge g124) :=
  labelled_rule g124 g4 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg4) (by exact @boundg118) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 8 :=
  by_window ([g124p1, g124p2] : List (Rule (edge g124))).get 8 1 3 (by decide) (by decide)

def g123p4 : Rule (edge g123) :=
  labelled_rule g123 g6 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg6) (by exact @boundg124) (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 10 :=
  by_window ([g123p2, g123p4] : List (Rule (edge g123))).get 10 0 5 (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 11 :=
  combine_pieces g122 g123 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg123) (by exact @boundg2) (by decide) (by decide)

def g121p7 : Rule (edge g121) :=
  labelled_rule g121 g122 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg122) (by exact @boundg6) (by decide) (by decide)

def g121p6 : Rule (edge g121) :=
  labelled_rule g121 g4 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg4) (by exact @boundg96) (by decide) (by decide)

def g126 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg126 : Universal (edge g126) 5 :=
  LeafCertificates.relabel g126 g28 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg28) (by decide)

def g121p1 : Rule (edge g121) :=
  labelled_rule g121 g126 g107 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 10 (by exact @boundg126) (by exact @boundg107) (by decide) (by decide)

def g127 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,0), (5,6), (7,6), (8,6), (9,6), (10,5)]

noncomputable def middle2grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g127) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g127) middle2grade 17 7 8 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (0,5,true,0), (1,0,false,0), (2,1,false,0), (3,2,true,0), (9,6,false,0), (10,5,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g127) (edge g4) middle2grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g127p5 : Rule (edge g127) :=
  labelled_rule g127 g4 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg4) (by exact @boundg104) (by decide) (by decide)

def g128 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,0), (9,5)]

theorem boundg128 : Universal (edge g128) 10 :=
  combine_pieces g128 g124 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6]).get
    8 3 (by exact @boundg124) (by exact @boundg2) (by decide) (by decide)

def g127p6 : Rule (edge g127) :=
  labelled_rule g127 g128 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg128) (by exact @boundg6) (by decide) (by decide)

def g129 : Edges 10 := [(1,0), (2,1), (2,3), (4,0), (4,5), (6,5), (7,5), (8,5), (9,4)]

def g130 : Edges 8 := [(1,0), (2,1), (2,3), (5,4), (6,4), (7,4)]

theorem boundg130 : Universal (edge g130) 8 :=
  LeafCertificates.relabel g130 PortBatch.g619 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg619) (by decide)

def g129p4 : Rule (edge g129) :=
  labelled_rule g129 g4 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg4) (by exact @boundg130) (by decide) (by decide)

def g129p2 : Rule (edge g129) :=
  labelled_rule g129 g6 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg6) (by exact @boundg119) (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 16 :=
  by_window ([g129p4, g129p2] : List (Rule (edge g129))).get 16 0 8 (by decide) (by decide)

def g127p4 : Rule (edge g127) :=
  labelled_rule g127 g6 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg6) (by exact @boundg129) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 17 :=
  ScoreSeed.by_scores ([g127p5, g127p6, g127p4] : List (Rule (edge g127))).get 17 7 8 (by decide) middle2

def g121p4 : Rule (edge g121) :=
  labelled_rule g121 g6 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg6) (by exact @boundg127) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 18 :=
  ScoreSeed.by_scores ([g121p7, g121p6, g121p1, g121p4] : List (Rule (edge g121))).get 18 7 9 (by decide) middle1

def g115p4 : Rule (edge g115) :=
  labelled_rule g115 g6 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg6) (by exact @boundg121) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 19 :=
  ScoreSeed.by_scores ([g115p8, g115p7, g115p1, g115p2, g115p4] : List (Rule (edge g115))).get 19 7 9 (by decide) middle0

theorem boundg114 : Universal (edge g114) 19 :=
  combine_pieces g114 g115 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg115) (by exact @boundg8) (by decide) (by decide)

def g108p13 : Rule (edge g108) :=
  labelled_rule g108 g6 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg6) (by exact @boundg114) (by decide) (by decide)

theorem targetg108at28 : Universal (edge g108) 28 :=
  by_window ([g108p2, g108p7, g108p13] : List (Rule (edge g108))).get 28 0 13 (by decide) (by decide)

theorem fixed82s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g122) 7 0 true) 28 :=
  SingleCatalog.placed _ g108 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg108at28) (by decide)

def cell82s1 : ShortWindow.Cell := ⟨82,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g121) 12 true (edge ForkSavingsGroup4.g122) 7
    ForkSavingsGroup4.site082Labels ForkSavingsGroup4.site082Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed82s1)⟩

def g131 : Edges 16 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13), (15,13)]

def g132 : Edges 11 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (9,8), (10,8)]

def g133 : Edges 7 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6)]

theorem boundg133 : Universal (edge g133) 10 :=
  LeafCertificates.relabel g133 PortBatch.g298 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem boundg132 : Universal (edge g132) 12 :=
  combine_pieces g132 g133 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 5 (by exact @boundg133) (by exact @boundg28) (by decide) (by decide)

def g131p7 : Rule (edge g131) :=
  labelled_rule g131 g132 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg132) (by exact @boundg24) (by decide) (by decide)

def g134 : Edges 15 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (6,7), (7,8), (7,9), (7,10), (11,6), (12,11), (13,12), (14,12)]

def g135 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (2,5), (7,6), (8,7), (9,7)]

theorem boundg135 : Universal (edge g135) 11 :=
  combine_pieces g135 g38 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 5 (by exact @boundg38) (by exact @boundg28) (by decide) (by decide)

def g134p6 : Rule (edge g134) :=
  labelled_rule g134 g135 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg135) (by exact @boundg24) (by decide) (by decide)

def g134p2 : Rule (edge g134) :=
  labelled_rule g134 g3 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg3) (by exact @boundg2) (by decide) (by decide)

def g136 : Edges 14 := [(0,1), (0,5), (1,2), (2,3), (2,4), (5,6), (6,7), (6,8), (6,9), (10,5), (11,10), (12,11), (13,11)]

def g137 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (6,5), (7,6), (8,6)]

def g138 : Edges 5 := [(0,1), (1,2), (2,3), (2,4)]

theorem boundg138 : Universal (edge g138) 6 :=
  LeafCertificates.relabel g138 PortBatch.g245 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg137 : Universal (edge g137) 10 :=
  combine_pieces g137 g138 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 5 (by exact @boundg138) (by exact @boundg28) (by decide) (by decide)

def g136p5 : Rule (edge g136) :=
  labelled_rule g136 g137 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg137) (by exact @boundg24) (by decide) (by decide)

def g136p2 : Rule (edge g136) :=
  labelled_rule g136 g3 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg3) (by exact @boundg8) (by decide) (by decide)

def g139 : Edges 13 := [(0,1), (0,4), (1,2), (2,3), (4,5), (5,6), (5,7), (5,8), (9,4), (10,9), (11,10), (12,10)]

def g140 : Edges 8 := [(0,1), (1,2), (2,3), (5,4), (6,5), (7,5)]

theorem boundg140 : Universal (edge g140) 8 :=
  LeafCertificates.relabel g140 PortPilot.g65 ([6, 5, 0, 7, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg65) (by decide)

def g139p4 : Rule (edge g139) :=
  labelled_rule g139 g140 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 6 (by exact @boundg140) (by exact @boundg24) (by decide) (by decide)

def g141 : Edges 9 := [(0,1), (0,4), (1,2), (2,3), (5,4), (6,5), (7,6), (8,6)]

def g142 : Edges 8 := [(0,1), (1,2), (4,3), (5,4), (6,5), (7,5)]

def g143 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

def g144 : Edges 3 := [(0,1), (1,2)]

theorem boundg143 : Universal (edge g143) 6 :=
  LeafCertificates.relabel g143 g138 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg138) (by decide)

theorem boundg144 : Universal (edge g144) 3 :=
  LeafCertificates.relabel g144 g125 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg125) (by decide)

theorem boundg142 : Universal (edge g142) 8 :=
  combine_pieces g142 g143 g144 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg143) (by exact @boundg144) (by decide) (by decide)

def g141p0 : Rule (edge g141) :=
  labelled_rule g141 g6 g142 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg6) (by exact @boundg142) (by decide) (by decide)

def g145 : Edges 5 := [(0,1), (0,4), (1,2), (2,3)]

theorem boundg145 : Universal (edge g145) 5 :=
  LeafCertificates.relabel g145 g36 ([1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

def g141p5 : Rule (edge g141) :=
  labelled_rule g141 g22 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg22) (by exact @boundg145) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 12 :=
  by_window ([g141p0, g141p5] : List (Rule (edge g141))).get 12 0 5 (by decide) (by decide)

def g139p5 : Rule (edge g139) :=
  labelled_rule g139 g141 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg141) (by exact @boundg2) (by decide) (by decide)

def g139p2 : Rule (edge g139) :=
  labelled_rule g139 g3 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 18 :=
  by_window ([g139p4, g139p5, g139p2] : List (Rule (edge g139))).get 18 8 1 (by decide) (by decide)

def g136p3 : Rule (edge g136) :=
  labelled_rule g136 g139 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg139) (by exact @boundg6) (by decide) (by decide)

def g136p1 : Rule (edge g136) :=
  labelled_rule g136 g32 g12 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg32) (by exact @boundg12) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 20 :=
  by_window ([g136p5, g136p2, g136p3, g136p1] : List (Rule (edge g136))).get 20 10 0 (by decide) (by decide)

def g134p3 : Rule (edge g134) :=
  labelled_rule g134 g136 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg136) (by exact @boundg6) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 23 :=
  by_window ([g134p6, g134p2, g134p3] : List (Rule (edge g134))).get 23 11 0 (by decide) (by decide)

def g131p3 : Rule (edge g131) :=
  labelled_rule g131 g134 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg134) (by exact @boundg6) (by decide) (by decide)

def g146 : Edges 4 := []

theorem boundg146 : Universal (edge g146) 4 :=
  LeafCertificates.relabel g146 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g3 g146 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 4 (by exact @boundg3) (by exact @boundg146) (by decide) (by decide)

theorem proofr83s0 : Universal (edge g131) 28 :=
  by_window ([g131p7, g131p3, g131p2] : List (Rule (edge g131))).get 28 12 0 (by decide) (by decide)

theorem fixed83s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g137) 7 0 false) 28 :=
  SingleCatalog.placed _ g131 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr83s0) (by decide)

def cell83s1 : ShortWindow.Cell := ⟨83,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 8 false (edge ForkSavingsGroup4.g137) 7
    ForkSavingsGroup4.site083Labels ForkSavingsGroup4.site083Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed83s0)⟩

def g147 : Edges 16 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14), (13,15)]

def g148 : Edges 11 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9), (8,10)]

theorem boundg148 : Universal (edge g148) 13 :=
  combine_pieces g148 g133 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg133) (by exact @boundg50) (by decide) (by decide)

def g147p7 : Rule (edge g147) :=
  labelled_rule g147 g148 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 6 (by exact @boundg148) (by exact @boundg24) (by decide) (by decide)

def g149 : Edges 15 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14)]

def g150 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9)]

theorem boundg150 : Universal (edge g150) 11 :=
  combine_pieces g150 g133 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 4 (by exact @boundg133) (by exact @boundg81) (by decide) (by decide)

def g149p7 : Rule (edge g149) :=
  labelled_rule g149 g150 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg150) (by exact @boundg24) (by decide) (by decide)

def g151 : Edges 11 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (9,8), (9,10)]

def g152 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (7,6), (8,7), (8,9)]

def g153 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (1,5)]

theorem boundg153 : Universal (edge g153) 9 :=
  LeafCertificates.relabel g153 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg152 : Universal (edge g152) 10 :=
  combine_pieces g152 g153 g76 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg153) (by exact @boundg76) (by decide) (by decide)

def g151p0 : Rule (edge g151) :=
  labelled_rule g151 g6 g152 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg6) (by exact @boundg152) (by decide) (by decide)

def g154 : Edges 5 := [(0,1), (2,1), (3,2), (3,4)]

def g155 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg154 : Universal (edge g154) 5 :=
  LeafCertificates.relabel g154 g78 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg78) (by decide)

theorem boundg155 : Universal (edge g155) 8 :=
  LeafCertificates.relabel g155 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g151p1 : Rule (edge g151) :=
  labelled_rule g151 g154 g155 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 8 (by exact @boundg154) (by exact @boundg155) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 16 :=
  by_window ([g151p0, g151p1] : List (Rule (edge g151))).get 16 0 8 (by decide) (by decide)

def g149p8 : Rule (edge g149) :=
  labelled_rule g149 g151 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg151) (by exact @boundg2) (by decide) (by decide)

def g156 : Edges 14 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (11,7), (12,11), (12,13)]

def g156p7 : Rule (edge g156) :=
  labelled_rule g156 g150 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg150) (by exact @boundg12) (by decide) (by decide)

def g156p8 : Rule (edge g156) :=
  labelled_rule g156 g151 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg151) (by exact @boundg8) (by decide) (by decide)

def g157 : Edges 13 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (10,7), (11,10), (11,12)]

def g157p7 : Rule (edge g157) :=
  labelled_rule g157 g150 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9]).get
    11 2 (by exact @boundg150) (by exact @boundg20) (by decide) (by decide)

def g158 : Edges 7 := [(0,1), (1,2), (2,3), (4,1), (5,4), (5,6)]

def g159 : Edges 4 := [(0,1), (1,2), (2,3)]

theorem boundg159 : Universal (edge g159) 4 :=
  LeafCertificates.relabel g159 g16 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg16) (by decide)

def g158p4 : Rule (edge g158) :=
  labelled_rule g158 g20 g159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg20) (by exact @boundg159) (by decide) (by decide)

def g160 : Edges 6 := [(0,1), (1,2), (2,3), (4,1)]

theorem boundg160 : Universal (edge g160) 6 :=
  LeafCertificates.relabel g160 g7 ([4, 3, 2, 1, 5, 0]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

def g158p5 : Rule (edge g158) :=
  labelled_rule g158 g6 g160 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg6) (by exact @boundg160) (by decide) (by decide)

theorem boundg158 : Universal (edge g158) 8 :=
  by_window ([g158p4, g158p5] : List (Rule (edge g158))).get 8 0 4 (by decide) (by decide)

def g157p1 : Rule (edge g157) :=
  labelled_rule g157 g158 g155 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 8 (by exact @boundg158) (by exact @boundg155) (by decide) (by decide)

def g161 : Edges 12 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (6,7), (7,8), (9,6), (10,9), (10,11)]

def g162 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8)]

theorem boundg162 : Universal (edge g162) 10 :=
  combine_pieces g162 g38 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    8 4 (by exact @boundg38) (by exact @boundg81) (by decide) (by decide)

def g161p6 : Rule (edge g161) :=
  labelled_rule g161 g162 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 6, .inl 7, .inl 8]).get
    10 2 (by exact @boundg162) (by exact @boundg20) (by decide) (by decide)

def g161p1 : Rule (edge g161) :=
  labelled_rule g161 g158 g24 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 6 (by exact @boundg158) (by exact @boundg24) (by decide) (by decide)

def g163 : Edges 11 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (6,7), (8,6), (9,8), (9,10)]

def g164 : Edges 7 := [(0,1), (0,2), (2,3), (4,2), (5,4), (5,6)]

def g165 : Edges 6 := [(1,2), (3,1), (4,3), (4,5)]

def g166 : Edges 5 := [(0,1), (2,0), (3,2), (3,4)]

theorem boundg166 : Universal (edge g166) 5 :=
  LeafCertificates.relabel g166 g145 ([2, 3, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg145) (by decide)

theorem boundg165 : Universal (edge g165) 6 :=
  combine_pieces g165 g4 g166 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    1 5 (by exact @boundg4) (by exact @boundg166) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g6 g165 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg6) (by exact @boundg165) (by decide) (by decide)

def g167 : Edges 4 := [(0,1), (0,2), (2,3)]

theorem boundg167 : Universal (edge g167) 4 :=
  LeafCertificates.relabel g167 g101 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg101) (by decide)

def g164p4 : Rule (edge g164) :=
  labelled_rule g164 g20 g167 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg20) (by exact @boundg167) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 8 :=
  by_window ([g164p0, g164p4] : List (Rule (edge g164))).get 8 0 4 (by decide) (by decide)

def g163p2 : Rule (edge g163) :=
  labelled_rule g163 g164 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg164) (by exact @boundg2) (by decide) (by decide)

def g163p6 : Rule (edge g163) :=
  labelled_rule g163 g162 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg162) (by exact @boundg4) (by decide) (by decide)

def g168 : Edges 6 := [(0,1), (1,2), (3,1), (4,3), (4,5)]

def g168p0 : Rule (edge g168) :=
  labelled_rule g168 g6 g166 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg6) (by exact @boundg166) (by decide) (by decide)

def g168p3 : Rule (edge g168) :=
  labelled_rule g168 g20 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg20) (by exact @boundg144) (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 7 :=
  by_window ([g168p0, g168p3] : List (Rule (edge g168))).get 7 0 3 (by decide) (by decide)

def g163p1 : Rule (edge g163) :=
  labelled_rule g163 g168 g24 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 6 (by exact @boundg168) (by exact @boundg24) (by decide) (by decide)

def g169 : Edges 10 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (6,7), (8,6), (9,8)]

def g170 : Edges 8 := [(0,1), (1,2), (2,3), (2,4), (2,5), (7,6)]

theorem boundg170 : Universal (edge g170) 8 :=
  combine_pieces g170 g38 g73 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg38) (by exact @boundg73) (by decide) (by decide)

def g169p6 : Rule (edge g169) :=
  labelled_rule g169 g170 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg170) (by exact @boundg4) (by decide) (by decide)

def g171 : Edges 5 := [(0,1), (1,2), (3,1), (4,3)]

theorem boundg171 : Universal (edge g171) 5 :=
  LeafCertificates.relabel g171 g31 ([3, 2, 4, 1, 0]).get false (by decide) (by decide) (by exact @boundg31) (by decide)

def g169p1 : Rule (edge g169) :=
  labelled_rule g169 g171 g24 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 6 (by exact @boundg171) (by exact @boundg24) (by decide) (by decide)

def g172 : Edges 6 := [(0,1), (0,2), (2,3), (4,2), (5,4)]

theorem boundg172 : Universal (edge g172) 7 :=
  LeafCertificates.relabel g172 PortPilot.g28 ([2, 3, 1, 4, 0, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg28) (by decide)

def g169p2 : Rule (edge g169) :=
  labelled_rule g169 g172 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg172) (by exact @boundg2) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 13 :=
  by_window ([g169p6, g169p1, g169p2] : List (Rule (edge g169))).get 13 5 1 (by decide) (by decide)

def g163p10 : Rule (edge g163) :=
  labelled_rule g163 g169 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ())]).get
    13 0 (by exact @boundg169) (by exact @boundg6) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 14 :=
  by_window ([g163p2, g163p6, g163p1, g163p10] : List (Rule (edge g163))).get 14 7 0 (by decide) (by decide)

def g161p8 : Rule (edge g161) :=
  labelled_rule g161 g163 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg163) (by exact @boundg6) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 16 :=
  by_window ([g161p6, g161p1, g161p8] : List (Rule (edge g161))).get 16 8 0 (by decide) (by decide)

def g157p3 : Rule (edge g157) :=
  labelled_rule g157 g161 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg161) (by exact @boundg6) (by decide) (by decide)

def g173 : Edges 8 := [(0,1), (0,2), (2,3), (3,4), (5,2), (6,5), (6,7)]

def g174 : Edges 7 := [(1,2), (2,3), (4,1), (5,4), (5,6)]

def g175 : Edges 6 := [(0,1), (1,2), (3,0), (4,3), (4,5)]

def g175p3 : Rule (edge g175) :=
  labelled_rule g175 g20 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg20) (by exact @boundg144) (by decide) (by decide)

def g176 : Edges 5 := [(0,1), (1,2), (3,0)]

theorem boundg176 : Universal (edge g176) 5 :=
  LeafCertificates.relabel g176 PortPilot.g32 ([0, 1, 3, 4, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg32) (by decide)

def g175p4 : Rule (edge g175) :=
  labelled_rule g175 g6 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg6) (by exact @boundg176) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 7 :=
  by_window ([g175p3, g175p4] : List (Rule (edge g175))).get 7 0 3 (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 7 :=
  combine_pieces g174 g175 g4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg175) (by exact @boundg4) (by decide) (by decide)

def g173p0 : Rule (edge g173) :=
  labelled_rule g173 g6 g174 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg6) (by exact @boundg174) (by decide) (by decide)

def g173p5 : Rule (edge g173) :=
  labelled_rule g173 g20 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg20) (by exact @boundg23) (by decide) (by decide)

theorem boundg173 : Universal (edge g173) 10 :=
  by_window ([g173p0, g173p5] : List (Rule (edge g173))).get 10 0 5 (by decide) (by decide)

def g157p2 : Rule (edge g157) :=
  labelled_rule g157 g173 g146 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg173) (by exact @boundg146) (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 18 :=
  by_window ([g157p7, g157p1, g157p3, g157p2] : List (Rule (edge g157))).get 18 8 0 (by decide) (by decide)

def g156p9 : Rule (edge g156) :=
  labelled_rule g156 g157 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg157) (by exact @boundg6) (by decide) (by decide)

def g177 : Edges 8 := [(0,1), (1,2), (2,3), (2,4), (5,1), (6,5), (6,7)]

def g177p2 : Rule (edge g177) :=
  labelled_rule g177 g154 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg154) (by exact @boundg8) (by decide) (by decide)

def g177p3 : Rule (edge g177) :=
  labelled_rule g177 g158 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg158) (by exact @boundg6) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 10 :=
  by_window ([g177p2, g177p3] : List (Rule (edge g177))).get 10 5 0 (by decide) (by decide)

def g156p1 : Rule (edge g156) :=
  labelled_rule g156 g177 g155 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 8 (by exact @boundg177) (by exact @boundg155) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 20 :=
  by_window ([g156p7, g156p8, g156p9, g156p1] : List (Rule (edge g156))).get 20 10 0 (by decide) (by decide)

def g149p9 : Rule (edge g149) :=
  labelled_rule g149 g156 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg156) (by exact @boundg6) (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 23 :=
  by_window ([g149p7, g149p8, g149p9] : List (Rule (edge g149))).get 23 11 0 (by decide) (by decide)

def g147p14 : Rule (edge g147) :=
  labelled_rule g147 g149 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inr ()), .inl 14]).get
    23 0 (by exact @boundg149) (by exact @boundg6) (by decide) (by decide)

def g147p2 : Rule (edge g147) :=
  labelled_rule g147 g43 g146 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg43) (by exact @boundg146) (by decide) (by decide)

theorem proofr83s1 : Universal (edge g147) 28 :=
  by_window ([g147p7, g147p14, g147p2] : List (Rule (edge g147))).get 28 13 0 (by decide) (by decide)

theorem fixed83s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g137) 7 0 true) 28 :=
  SingleCatalog.placed _ g147 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr83s1) (by decide)

def cell83s0 : ShortWindow.Cell := ⟨83,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 8 false (edge ForkSavingsGroup4.g137) 7
    ForkSavingsGroup4.site083Labels ForkSavingsGroup4.site083Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed83s1)⟩

def g178 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13), (15,13)]

def g179 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g180 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2)]

theorem boundg180 : Universal (edge g180) 10 :=
  LeafCertificates.relabel g180 g133 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg133) (by decide)

theorem boundg179 : Universal (edge g179) 13 :=
  combine_pieces g179 g180 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg180) (by exact @boundg24) (by decide) (by decide)

def g178p7 : Rule (edge g178) :=
  labelled_rule g178 g28 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg28) (by exact @boundg179) (by decide) (by decide)

def g181 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13)]

def g181p7 : Rule (edge g181) :=
  labelled_rule g181 g125 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    3 13 (by exact @boundg125) (by exact @boundg179) (by decide) (by decide)

def g182 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g183 : Edges 9 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,6), (8,7)]

theorem boundg182 : Universal (edge g182) 8 :=
  LeafCertificates.relabel g182 g155 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg155) (by decide)

def g184 : Edges 5 := [(1,0), (2,1), (3,2), (4,3)]

theorem boundg184 : Universal (edge g184) 5 :=
  LeafCertificates.relabel g184 PortBatch.g585 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

def g183p2 : Rule (edge g183) :=
  labelled_rule g183 g184 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg184) (by exact @boundg2) (by decide) (by decide)

def g183p1 : Rule (edge g183) :=
  labelled_rule g183 g125 g71 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg125) (by exact @boundg71) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 11 :=
  by_window ([g183p2, g183p1] : List (Rule (edge g183))).get 11 3 3 (by decide) (by decide)

def g181p1 : Rule (edge g181) :=
  labelled_rule g181 g182 g183 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    8 11 (by exact @boundg182) (by exact @boundg183) (by decide) (by decide)

def g185 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7)]

def g185p2 : Rule (edge g185) :=
  labelled_rule g185 g146 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg146) (by exact @boundg62) (by decide) (by decide)

def g185p7 : Rule (edge g185) :=
  labelled_rule g185 g4 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg4) (by exact @boundg179) (by decide) (by decide)

def g185p1 : Rule (edge g185) :=
  labelled_rule g185 g182 g89 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    8 9 (by exact @boundg182) (by exact @boundg89) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 19 :=
  by_window ([g185p2, g185p7, g185p1] : List (Rule (edge g185))).get 19 1 9 (by decide) (by decide)

def g181p13 : Rule (edge g181) :=
  labelled_rule g181 g4 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0]).get
    1 19 (by exact @boundg4) (by exact @boundg185) (by decide) (by decide)

def g186 : Edges 14 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12)]

def g187 : Edges 9 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (8,7)]

def g187p2 : Rule (edge g187) :=
  labelled_rule g187 g73 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg73) (by exact @boundg61) (by decide) (by decide)

def g188 : Edges 5 := [(1,0), (2,0), (3,2), (4,3)]

theorem boundg188 : Universal (edge g188) 5 :=
  LeafCertificates.relabel g188 g166 ([3, 4, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg166) (by decide)

def g187p3 : Rule (edge g187) :=
  labelled_rule g187 g188 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4]).get
    5 3 (by exact @boundg188) (by exact @boundg2) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 11 :=
  by_window ([g187p2, g187p3] : List (Rule (edge g187))).get 11 2 3 (by decide) (by decide)

def g186p2 : Rule (edge g186) :=
  labelled_rule g186 g146 g187 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 11 (by exact @boundg146) (by exact @boundg187) (by decide) (by decide)

def g186p7 : Rule (edge g186) :=
  labelled_rule g186 g73 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg73) (by exact @boundg179) (by decide) (by decide)

def g189 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,6)]

def g190 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg190 : Universal (edge g190) 4 :=
  LeafCertificates.relabel g190 g159 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg159) (by decide)

def g189p2 : Rule (edge g189) :=
  labelled_rule g189 g190 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg190) (by exact @boundg2) (by decide) (by decide)

def g189p1 : Rule (edge g189) :=
  labelled_rule g189 g73 g71 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg73) (by exact @boundg71) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 10 :=
  by_window ([g189p2, g189p1] : List (Rule (edge g189))).get 10 2 3 (by decide) (by decide)

def g186p1 : Rule (edge g186) :=
  labelled_rule g186 g182 g189 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    8 10 (by exact @boundg182) (by exact @boundg189) (by decide) (by decide)

def g191 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g191p7 : Rule (edge g191) :=
  labelled_rule g191 g6 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg6) (by exact @boundg179) (by decide) (by decide)

def g191p2 : Rule (edge g191) :=
  labelled_rule g191 g146 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg146) (by exact @boundg92) (by decide) (by decide)

def g191p1 : Rule (edge g191) :=
  labelled_rule g191 g182 g72 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 8 (by exact @boundg182) (by exact @boundg72) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 18 :=
  by_window ([g191p7, g191p2, g191p1] : List (Rule (edge g191))).get 18 0 8 (by decide) (by decide)

def g186p12 : Rule (edge g186) :=
  labelled_rule g186 g4 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0]).get
    1 18 (by exact @boundg4) (by exact @boundg191) (by decide) (by decide)

def g186p13 : Rule (edge g186) :=
  labelled_rule g186 g6 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ())]).get
    0 19 (by exact @boundg6) (by exact @boundg185) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 20 :=
  by_window ([g186p2, g186p7, g186p1, g186p12, g186p13] : List (Rule (edge g186))).get 20 0 10 (by decide) (by decide)

def g181p14 : Rule (edge g181) :=
  labelled_rule g181 g6 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ())]).get
    0 20 (by exact @boundg6) (by exact @boundg186) (by decide) (by decide)

theorem boundg181 : Universal (edge g181) 22 :=
  by_window ([g181p7, g181p1, g181p13, g181p14] : List (Rule (edge g181))).get 22 0 11 (by decide) (by decide)

def g178p14 : Rule (edge g178) :=
  labelled_rule g178 g6 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14)]).get
    0 22 (by exact @boundg6) (by exact @boundg181) (by decide) (by decide)

theorem proofr84s0 : Universal (edge g178) 28 :=
  by_window ([g178p7, g178p14] : List (Rule (edge g178))).get 28 0 13 (by decide) (by decide)

theorem fixed84s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g143) 7 0 false) 28 :=
  SingleCatalog.placed _ g178 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr84s0) (by decide)

def cell84s0 : ShortWindow.Cell := ⟨84,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 12 true (edge ForkSavingsGroup4.g143) 7
    ForkSavingsGroup4.site084Labels ForkSavingsGroup4.site084Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed84s0)⟩

def g192 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14), (13,15)]

def g192p7 : Rule (edge g192) :=
  labelled_rule g192 g50 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg50) (by exact @boundg179) (by decide) (by decide)

def g193 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7)]

theorem boundg193 : Universal (edge g193) 19 :=
  combine_pieces g193 g185 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg185) (by exact @boundg8) (by decide) (by decide)

def g192p13 : Rule (edge g192) :=
  labelled_rule g192 g6 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg6) (by exact @boundg193) (by decide) (by decide)

theorem targetg192at28 : Universal (edge g192) 28 :=
  by_window ([g192p7, g192p13] : List (Rule (edge g192))).get 28 0 13 (by decide) (by decide)

theorem fixed84s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g143) 7 0 true) 28 :=
  SingleCatalog.placed _ g192 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg192at28) (by decide)

def cell84s1 : ShortWindow.Cell := ⟨84,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 12 true (edge ForkSavingsGroup4.g143) 7
    ForkSavingsGroup4.site084Labels ForkSavingsGroup4.site084Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed84s1)⟩

def g194 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (14,13), (15,13)]

def g195 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg195 : Universal (edge g195) 13 :=
  LeafCertificates.relabel g195 g148 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]).get true (by decide) (by decide) (by exact @boundg148) (by decide)

def g194p7 : Rule (edge g194) :=
  labelled_rule g194 g28 g195 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg28) (by exact @boundg195) (by decide) (by decide)

def g196 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,7), (12,11), (13,12), (14,12)]

def g197 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7)]

theorem boundg197 : Universal (edge g197) 11 :=
  LeafCertificates.relabel g197 g150 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9]).get true (by decide) (by decide) (by exact @boundg150) (by decide)

def g196p7 : Rule (edge g196) :=
  labelled_rule g196 g28 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg28) (by exact @boundg197) (by decide) (by decide)

def g198 : Edges 14 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,6), (11,10), (12,11), (13,11)]

def g199 : Edges 9 := [(1,0), (2,1), (3,2), (4,2), (5,2), (7,6), (8,6)]

theorem boundg199 : Universal (edge g199) 10 :=
  LeafCertificates.relabel g199 g162 ([0, 1, 2, 3, 4, 5, 7, 6, 8]).get true (by decide) (by decide) (by exact @boundg162) (by decide)

def g198p6 : Rule (edge g198) :=
  labelled_rule g198 g28 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 10 (by exact @boundg28) (by exact @boundg199) (by decide) (by decide)

def g200 : Edges 10 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,2), (7,6), (8,7), (9,7)]

def g201 : Edges 9 := [(1,0), (2,0), (5,2), (6,5), (7,6), (8,6)]

theorem boundg201 : Universal (edge g201) 9 :=
  combine_pieces g201 g100 g8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg100) (by exact @boundg8) (by decide) (by decide)

def g200p3 : Rule (edge g200) :=
  labelled_rule g200 g201 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg201) (by exact @boundg6) (by decide) (by decide)

def g202 : Edges 5 := [(1,0), (3,2), (4,2)]

theorem boundg202 : Universal (edge g202) 5 :=
  LeafCertificates.relabel g202 PortPilot.g35 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g200p2 : Rule (edge g200) :=
  labelled_rule g200 g28 g202 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 5 (by exact @boundg28) (by exact @boundg202) (by decide) (by decide)

theorem boundg200 : Universal (edge g200) 14 :=
  by_window ([g200p3, g200p2] : List (Rule (edge g200))).get 14 5 0 (by decide) (by decide)

def g198p2 : Rule (edge g198) :=
  labelled_rule g198 g2 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @boundg2) (by exact @boundg200) (by decide) (by decide)

def g203 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,5), (10,9), (11,10), (12,10)]

def g204 : Edges 8 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,5)]

theorem boundg204 : Universal (edge g204) 9 :=
  combine_pieces g204 g143 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    6 4 (by exact @boundg143) (by exact @boundg22) (by decide) (by decide)

def g203p5 : Rule (edge g203) :=
  labelled_rule g203 g28 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 9 (by exact @boundg28) (by exact @boundg204) (by decide) (by decide)

def g203p2 : Rule (edge g203) :=
  labelled_rule g203 g8 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 14 (by exact @boundg8) (by exact @boundg200) (by decide) (by decide)

def g205 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,0), (5,6), (7,6), (8,5), (9,8), (10,9), (11,9)]

def g206 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (6,5)]

theorem boundg206 : Universal (edge g206) 7 :=
  LeafCertificates.relabel g206 PortBatch.g257 ([4, 0, 1, 2, 3, 6, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

def g205p5 : Rule (edge g205) :=
  labelled_rule g205 g28 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 7 (by exact @boundg28) (by exact @boundg206) (by decide) (by decide)

def g207 : Edges 9 := [(1,0), (2,1), (3,2), (4,2), (5,0), (5,6), (7,6), (8,5)]

def g207p5 : Rule (edge g207) :=
  labelled_rule g207 g4 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg4) (by exact @boundg206) (by decide) (by decide)

def g208 : Edges 5 := [(1,0), (1,2), (3,2), (4,1)]

theorem boundg208 : Universal (edge g208) 5 :=
  LeafCertificates.relabel g208 g21 ([4, 2, 0, 1, 3]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

def g207p1 : Rule (edge g207) :=
  labelled_rule g207 g22 g208 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg22) (by exact @boundg208) (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 11 :=
  by_window ([g207p5, g207p1] : List (Rule (edge g207))).get 11 1 5 (by decide) (by decide)

def g205p9 : Rule (edge g205) :=
  labelled_rule g205 g8 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 11 (by exact @boundg8) (by exact @boundg207) (by decide) (by decide)

def g209 : Edges 11 := [(1,0), (2,1), (3,2), (4,0), (4,5), (6,5), (7,4), (8,7), (9,8), (10,8)]

def g210 : Edges 8 := [(1,0), (1,2), (3,2), (4,1), (5,4), (6,5), (7,5)]

def g210p5 : Rule (edge g210) :=
  labelled_rule g210 g8 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg208) (by decide) (by decide)

def g211 : Edges 7 := [(1,0), (1,2), (3,2), (4,1), (5,4), (6,5)]

def g212 : Edges 3 := [(2,1)]

theorem boundg212 : Universal (edge g212) 3 :=
  LeafCertificates.relabel g212 g19 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg19) (by decide)

def g211p1 : Rule (edge g211) :=
  labelled_rule g211 g125 g212 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg125) (by exact @boundg212) (by decide) (by decide)

def g213 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg213 : Universal (edge g213) 4 :=
  LeafCertificates.relabel g213 g9 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg9) (by decide)

def g211p4 : Rule (edge g211) :=
  labelled_rule g211 g73 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg73) (by exact @boundg213) (by decide) (by decide)

def g211p5 : Rule (edge g211) :=
  labelled_rule g211 g4 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0]).get
    1 5 (by exact @boundg4) (by exact @boundg208) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 7 :=
  by_window ([g211p1, g211p4, g211p5] : List (Rule (edge g211))).get 7 1 3 (by decide) (by decide)

def g210p6 : Rule (edge g210) :=
  labelled_rule g210 g6 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg6) (by exact @boundg211) (by decide) (by decide)

def g210p4 : Rule (edge g210) :=
  labelled_rule g210 g22 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg22) (by exact @boundg213) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 9 :=
  by_window ([g210p5, g210p6, g210p4] : List (Rule (edge g210))).get 9 0 4 (by decide) (by decide)

def g209p1 : Rule (edge g209) :=
  labelled_rule g209 g73 g210 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @boundg73) (by exact @boundg210) (by decide) (by decide)

def g214 : Edges 6 := [(1,0), (2,1), (3,2), (5,4)]

theorem boundg214 : Universal (edge g214) 6 :=
  LeafCertificates.relabel g214 PortPilot.g70 ([3, 0, 1, 2, 5, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg70) (by decide)

def g209p4 : Rule (edge g209) :=
  labelled_rule g209 g28 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg28) (by exact @boundg214) (by decide) (by decide)

def g215 : Edges 10 := [(1,0), (2,1), (3,2), (4,0), (4,5), (6,5), (7,4), (8,7), (9,8)]

def g215p1 : Rule (edge g215) :=
  labelled_rule g215 g73 g211 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg73) (by exact @boundg211) (by decide) (by decide)

def g216 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,3), (7,6), (8,7)]

def g216p1 : Rule (edge g216) :=
  labelled_rule g216 g4 g211 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg4) (by exact @boundg211) (by decide) (by decide)

def g217 : Edges 5 := [(1,0), (2,1), (4,3)]

theorem boundg217 : Universal (edge g217) 5 :=
  LeafCertificates.relabel g217 PortPilot.g21 ([2, 1, 3, 0, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g216p3 : Rule (edge g216) :=
  labelled_rule g216 g125 g217 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @boundg125) (by exact @boundg217) (by decide) (by decide)

def g218 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,6)]

def g219 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,5)]

theorem boundg219 : Universal (edge g219) 7 :=
  LeafCertificates.relabel g219 g211 ([2, 3, 1, 0, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg211) (by decide)

def g218p2 : Rule (edge g218) :=
  labelled_rule g218 g6 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg6) (by exact @boundg219) (by decide) (by decide)

def g220 : Edges 4 := [(1,0), (2,1)]

theorem boundg220 : Universal (edge g220) 4 :=
  LeafCertificates.relabel g220 PortBatch.g312 ([2, 0, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

def g218p3 : Rule (edge g218) :=
  labelled_rule g218 g125 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg125) (by exact @boundg220) (by decide) (by decide)

def g221 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg221 : Universal (edge g221) 5 :=
  PortSmall.certified g221 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([4, 3, 2, 0, 1]).get, ([0, 2, 1, 3, 4]).get, ([1, 4, 3, 0, 2]).get, ([4, 3, 0, 1, 2]).get, ([2, 0, 3, 1, 4]).get, ([1, 0, 2, 3, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g218p5 : Rule (edge g218) :=
  labelled_rule g218 g73 g221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg73) (by exact @boundg221) (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 9 :=
  by_window ([g218p2, g218p3, g218p5] : List (Rule (edge g218))).get 9 0 4 (by decide) (by decide)

def g216p5 : Rule (edge g216) :=
  labelled_rule g216 g6 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg6) (by exact @boundg218) (by decide) (by decide)

theorem boundg216 : Universal (edge g216) 10 :=
  by_window ([g216p1, g216p3, g216p5] : List (Rule (edge g216))).get 10 0 5 (by decide) (by decide)

def g215p3 : Rule (edge g215) :=
  labelled_rule g215 g6 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg6) (by exact @boundg216) (by decide) (by decide)

def g215p4 : Rule (edge g215) :=
  labelled_rule g215 g125 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg125) (by exact @boundg214) (by decide) (by decide)

theorem boundg215 : Universal (edge g215) 12 :=
  by_window ([g215p1, g215p3, g215p4] : List (Rule (edge g215))).get 12 0 6 (by decide) (by decide)

def g209p9 : Rule (edge g209) :=
  labelled_rule g209 g6 g215 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 12 (by exact @boundg6) (by exact @boundg215) (by decide) (by decide)

theorem boundg209 : Universal (edge g209) 14 :=
  by_window ([g209p1, g209p4, g209p9] : List (Rule (edge g209))).get 14 0 6 (by decide) (by decide)

def g205p3 : Rule (edge g205) :=
  labelled_rule g205 g6 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg6) (by exact @boundg209) (by decide) (by decide)

theorem boundg205 : Universal (edge g205) 16 :=
  by_window ([g205p5, g205p9, g205p3] : List (Rule (edge g205))).get 16 0 7 (by decide) (by decide)

def g203p7 : Rule (edge g203) :=
  labelled_rule g203 g6 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg6) (by exact @boundg205) (by decide) (by decide)

def g222 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,1), (6,5), (7,6), (8,6)]

def g223 : Edges 8 := [(1,0), (4,1), (5,4), (6,5), (7,5)]

theorem boundg223 : Universal (edge g223) 8 :=
  combine_pieces g223 g70 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg70) (by exact @boundg8) (by decide) (by decide)

def g222p2 : Rule (edge g222) :=
  labelled_rule g222 g223 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg223) (by exact @boundg6) (by decide) (by decide)

def g224 : Edges 4 := [(2,1), (3,1)]

theorem boundg224 : Universal (edge g224) 4 :=
  LeafCertificates.relabel g224 PortBatch.g550 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g222p1 : Rule (edge g222) :=
  labelled_rule g222 g28 g224 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg28) (by exact @boundg224) (by decide) (by decide)

theorem boundg222 : Universal (edge g222) 12 :=
  by_window ([g222p2, g222p1] : List (Rule (edge g222))).get 12 5 0 (by decide) (by decide)

def g203p1 : Rule (edge g203) :=
  labelled_rule g203 g22 g222 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg22) (by exact @boundg222) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 18 :=
  by_window ([g203p5, g203p2, g203p7, g203p1] : List (Rule (edge g203))).get 18 0 9 (by decide) (by decide)

def g198p3 : Rule (edge g198) :=
  labelled_rule g198 g6 g203 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg6) (by exact @boundg203) (by decide) (by decide)

def g225 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,6)]

def g225p6 : Rule (edge g225) :=
  labelled_rule g225 g4 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg4) (by exact @boundg199) (by decide) (by decide)

def g226 : Edges 4 := [(1,0), (2,0), (3,0)]

def g227 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,1)]

theorem boundg226 : Universal (edge g226) 6 :=
  LeafCertificates.relabel g226 g50 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg50) (by decide)

theorem boundg227 : Universal (edge g227) 8 :=
  LeafCertificates.relabel g227 PortBatch.g901 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

def g225p1 : Rule (edge g225) :=
  labelled_rule g225 g226 g227 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @boundg226) (by exact @boundg227) (by decide) (by decide)

def g228 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,5)]

noncomputable def middle3grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g228) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g228) middle3grade 15 6 7 {2}
    [(1,2,true,0), (3,2,false,0), (0,1,true,0), (5,0,false,0), (6,5,true,0), (7,6,false,0), (8,6,false,0), (4,2,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g228) (edge g4) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g229 : Edges 9 := [(1,0), (2,1), (3,2), (4,2), (5,0), (8,5)]

def g230 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (5,0), (6,5)]

def g230p2 : Rule (edge g230) :=
  labelled_rule g230 g8 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg8) (by exact @boundg101) (by decide) (by decide)

def g231 : Edges 6 := [(1,0), (2,1), (3,2), (4,0), (5,4)]

def g231p1 : Rule (edge g231) :=
  labelled_rule g231 g73 g125 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg73) (by exact @boundg125) (by decide) (by decide)

def g231p2 : Rule (edge g231) :=
  labelled_rule g231 g4 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg4) (by exact @boundg101) (by decide) (by decide)

def g232 : Edges 5 := [(1,0), (2,1), (3,0), (4,3)]

theorem boundg232 : Universal (edge g232) 5 :=
  LeafCertificates.relabel g232 PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

def g231p3 : Rule (edge g231) :=
  labelled_rule g231 g6 g232 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg6) (by exact @boundg232) (by decide) (by decide)

theorem boundg231 : Universal (edge g231) 6 :=
  by_window ([g231p1, g231p2, g231p3] : List (Rule (edge g231))).get 6 0 3 (by decide) (by decide)

def g230p3 : Rule (edge g230) :=
  labelled_rule g230 g6 g231 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg6) (by exact @boundg231) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 8 :=
  by_window ([g230p2, g230p3] : List (Rule (edge g230))).get 8 0 4 (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 9 :=
  combine_pieces g229 g230 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    8 2 (by exact @boundg230) (by exact @boundg8) (by decide) (by decide)

def g228p6 : Rule (edge g228) :=
  labelled_rule g228 g229 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg229) (by exact @boundg6) (by decide) (by decide)

def g228p5 : Rule (edge g228) :=
  labelled_rule g228 g4 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg4) (by exact @boundg204) (by decide) (by decide)

def g228p1 : Rule (edge g228) :=
  labelled_rule g228 g22 g227 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg22) (by exact @boundg227) (by decide) (by decide)

def g233 : Edges 9 := [(1,0), (2,1), (3,2), (4,0), (4,5), (6,5), (7,5), (8,4)]

noncomputable def middle4grade : Fin 9 → ℕ := ([0, 0, 0, 0, 6, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g233) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g233) middle4grade 13 5 6 {4}
    [(0,4,true,0), (5,4,true,0), (1,0,false,0), (6,5,false,0), (7,5,false,0), (2,1,false,0), (3,2,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g233) (edge g4) middle4grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g234 : Edges 8 := [(1,0), (2,1), (3,4), (5,4), (6,4), (7,3)]

def g235 : Edges 5 := [(0,1), (2,1), (3,1), (4,0)]

theorem boundg235 : Universal (edge g235) 7 :=
  LeafCertificates.relabel g235 PortPilot.g64 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg234 : Universal (edge g234) 8 :=
  combine_pieces g234 g235 g125 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 3 (by exact @boundg235) (by exact @boundg125) (by decide) (by decide)

def g233p0 : Rule (edge g233) :=
  labelled_rule g233 g234 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg234) (by exact @boundg6) (by decide) (by decide)

def g236 : Edges 7 := [(1,0), (2,1), (3,2), (5,4), (6,4)]

theorem boundg236 : Universal (edge g236) 7 :=
  LeafCertificates.relabel g236 PortPilot.g87 ([6, 0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg87) (by decide)

def g233p4 : Rule (edge g233) :=
  labelled_rule g233 g4 g236 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg4) (by exact @boundg236) (by decide) (by decide)

def g237 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,3)]

noncomputable def middle5grade : Fin 8 → ℕ := ([0, 0, 0, 5, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g237) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g237) middle5grade 11 4 5 {3}
    [(0,3,true,0), (4,3,true,0), (1,0,false,0), (5,4,false,0), (6,4,false,0), (2,1,false,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g237) (edge g4) middle5grade {3} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g238 : Edges 7 := [(1,0), (2,3), (4,3), (5,3), (6,2)]

theorem boundg238 : Universal (edge g238) 7 :=
  LeafCertificates.relabel g238 PortPilot.g86 ([5, 6, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g237p0 : Rule (edge g237) :=
  labelled_rule g237 g238 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg238) (by exact @boundg6) (by decide) (by decide)

def g239 : Edges 6 := [(1,0), (2,1), (4,3), (5,3)]

theorem boundg239 : Universal (edge g239) 6 :=
  LeafCertificates.relabel g239 PortBatch.g105 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

def g237p3 : Rule (edge g237) :=
  labelled_rule g237 g4 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg4) (by exact @boundg239) (by decide) (by decide)

def g240 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,2)]

def g240p2 : Rule (edge g240) :=
  labelled_rule g240 g4 g202 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg4) (by exact @boundg202) (by decide) (by decide)

def g240p1 : Rule (edge g240) :=
  labelled_rule g240 g6 g227 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg6) (by exact @boundg227) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 10 :=
  by_window ([g240p2, g240p1] : List (Rule (edge g240))).get 10 0 5 (by decide) (by decide)

def g237p2 : Rule (edge g237) :=
  labelled_rule g237 g6 g240 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg6) (by exact @boundg240) (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 11 :=
  ScoreSeed.by_scores ([g237p0, g237p3, g237p2] : List (Rule (edge g237))).get 11 4 5 (by decide) middle5

def g233p3 : Rule (edge g233) :=
  labelled_rule g233 g6 g237 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg6) (by exact @boundg237) (by decide) (by decide)

theorem boundg233 : Universal (edge g233) 13 :=
  ScoreSeed.by_scores ([g233p0, g233p4, g233p3] : List (Rule (edge g233))).get 13 5 6 (by decide) middle4

def g228p3 : Rule (edge g228) :=
  labelled_rule g228 g6 g233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg6) (by exact @boundg233) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 15 :=
  ScoreSeed.by_scores ([g228p6, g228p5, g228p1, g228p3] : List (Rule (edge g228))).get 15 6 7 (by decide) middle3

def g225p3 : Rule (edge g225) :=
  labelled_rule g225 g6 g228 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg6) (by exact @boundg228) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 16 :=
  by_window ([g225p6, g225p1, g225p3] : List (Rule (edge g225))).get 16 0 8 (by decide) (by decide)

def g198p11 : Rule (edge g198) :=
  labelled_rule g198 g8 g225 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1]).get
    2 16 (by exact @boundg8) (by exact @boundg225) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 20 :=
  by_window ([g198p6, g198p2, g198p3, g198p11] : List (Rule (edge g198))).get 20 0 10 (by decide) (by decide)

def g196p3 : Rule (edge g196) :=
  labelled_rule g196 g6 g198 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg6) (by exact @boundg198) (by decide) (by decide)

def g241 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,7)]

def g241p7 : Rule (edge g241) :=
  labelled_rule g241 g4 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg4) (by exact @boundg197) (by decide) (by decide)

def g241p1 : Rule (edge g241) :=
  labelled_rule g241 g182 g227 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 8 (by exact @boundg182) (by exact @boundg227) (by decide) (by decide)

def g241p2 : Rule (edge g241) :=
  labelled_rule g241 g146 g240 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg146) (by exact @boundg240) (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 18 :=
  by_window ([g241p7, g241p1, g241p2] : List (Rule (edge g241))).get 18 1 8 (by decide) (by decide)

def g196p12 : Rule (edge g196) :=
  labelled_rule g196 g8 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @boundg8) (by exact @boundg241) (by decide) (by decide)

def g196p2 : Rule (edge g196) :=
  labelled_rule g196 g146 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @boundg146) (by exact @boundg200) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 22 :=
  by_window ([g196p7, g196p3, g196p12, g196p2] : List (Rule (edge g196))).get 22 0 11 (by decide) (by decide)

def g194p9 : Rule (edge g194) :=
  labelled_rule g194 g6 g196 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg6) (by exact @boundg196) (by decide) (by decide)

theorem proofr85s0 : Universal (edge g194) 28 :=
  by_window ([g194p7, g194p9] : List (Rule (edge g194))).get 28 0 13 (by decide) (by decide)

theorem fixed85s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g151) 7 0 false) 28 :=
  SingleCatalog.placed _ g194 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr85s0) (by decide)

def cell85s0 : ShortWindow.Cell := ⟨85,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g150) 12 true (edge ForkSavingsGroup4.g151) 7
    ForkSavingsGroup4.site085Labels ForkSavingsGroup4.site085Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed85s0)⟩

def g242 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (13,14), (13,15)]

def g242p7 : Rule (edge g242) :=
  labelled_rule g242 g50 g195 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg50) (by exact @boundg195) (by decide) (by decide)

def g243 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7)]

def g244 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7)]

def g244p7 : Rule (edge g244) :=
  labelled_rule g244 g4 g195 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg4) (by exact @boundg195) (by decide) (by decide)

def g244p1 : Rule (edge g244) :=
  labelled_rule g244 g182 g107 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    8 10 (by exact @boundg182) (by exact @boundg107) (by decide) (by decide)

def g244p2 : Rule (edge g244) :=
  labelled_rule g244 g146 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 12 (by exact @boundg146) (by exact @boundg120) (by decide) (by decide)

def g245 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,6)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g245) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g245) middle6grade 19 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,2,false,0), (11,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g245) (edge g4) middle6grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g246 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (10,6)]

def g247 : Edges 8 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (7,6)]

def g248 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (6,5)]

theorem boundg248 : Universal (edge g248) 7 :=
  LeafCertificates.relabel g248 PortPilot.g9 ([5, 1, 2, 3, 4, 6, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g247p0 : Rule (edge g247) :=
  labelled_rule g247 g248 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg248) (by exact @boundg6) (by decide) (by decide)

def g247p2 : Rule (edge g247) :=
  labelled_rule g247 g2 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg2) (by exact @boundg101) (by decide) (by decide)

def g247p1 : Rule (edge g247) :=
  labelled_rule g247 g226 g125 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2)]).get
    6 3 (by exact @boundg226) (by exact @boundg125) (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 10 :=
  by_window ([g247p0, g247p2, g247p1] : List (Rule (edge g247))).get 10 3 0 (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 11 :=
  combine_pieces g246 g247 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg247) (by exact @boundg2) (by decide) (by decide)

def g245p7 : Rule (edge g245) :=
  labelled_rule g245 g246 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg246) (by exact @boundg6) (by decide) (by decide)

def g249 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6)]

def g250 : Edges 6 := [(1,0), (2,1), (3,2), (4,2), (5,2)]

theorem boundg250 : Universal (edge g250) 8 :=
  LeafCertificates.relabel g250 g38 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

theorem boundg249 : Universal (edge g249) 12 :=
  combine_pieces g249 g250 g226 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg250) (by exact @boundg226) (by decide) (by decide)

def g245p6 : Rule (edge g245) :=
  labelled_rule g245 g4 g249 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 12 (by exact @boundg4) (by exact @boundg249) (by decide) (by decide)

def g245p1 : Rule (edge g245) :=
  labelled_rule g245 g226 g107 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @boundg226) (by exact @boundg107) (by decide) (by decide)

def g251 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,6), (10,5)]

noncomputable def middle7grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g251) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g251) middle7grade 18 8 9 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (0,5,true,0), (1,0,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (10,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g251) (edge g4) middle7grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g252 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,0), (9,5)]

theorem boundg252 : Universal (edge g252) 10 :=
  combine_pieces g252 g230 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6]).get
    8 3 (by exact @boundg230) (by exact @boundg2) (by decide) (by decide)

def g251p6 : Rule (edge g251) :=
  labelled_rule g251 g252 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg252) (by exact @boundg6) (by decide) (by decide)

def g253 : Edges 9 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,5), (8,5)]

theorem boundg253 : Universal (edge g253) 10 :=
  combine_pieces g253 g226 g143 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg226) (by exact @boundg143) (by decide) (by decide)

def g251p5 : Rule (edge g251) :=
  labelled_rule g251 g4 g253 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg4) (by exact @boundg253) (by decide) (by decide)

def g254 : Edges 10 := [(1,0), (2,1), (3,2), (4,0), (4,5), (6,5), (7,5), (8,5), (9,4)]

noncomputable def middle8grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g254) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g254) middle8grade 15 6 7 {5}
    [(4,5,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (0,4,true,0), (1,0,false,0), (2,1,false,0), (3,2,false,0), (9,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g254) (edge g4) middle8grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g255 : Edges 8 := [(1,0), (2,1), (3,2), (5,4), (6,4), (7,4)]

theorem boundg255 : Universal (edge g255) 8 :=
  LeafCertificates.relabel g255 PortPilot.g56 ([7, 0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortPilot.boundg56) (by decide)

def g254p4 : Rule (edge g254) :=
  labelled_rule g254 g4 g255 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg4) (by exact @boundg255) (by decide) (by decide)

def g256 : Edges 9 := [(1,0), (2,1), (3,2), (4,0), (8,4)]

theorem boundg256 : Universal (edge g256) 9 :=
  combine_pieces g256 g231 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    6 3 (by exact @boundg231) (by exact @boundg2) (by decide) (by decide)

def g254p5 : Rule (edge g254) :=
  labelled_rule g254 g256 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg256) (by exact @boundg6) (by decide) (by decide)

def g257 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3)]

noncomputable def middle9grade : Fin 9 → ℕ := ([0, 0, 0, 0, 6, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g257) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g257) middle9grade 13 5 6 {4}
    [(3,4,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (0,3,true,0), (1,0,false,0), (2,1,false,0), (8,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g257) (edge g4) middle9grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g258 : Edges 7 := [(1,0), (2,1), (4,3), (5,3), (6,3)]

theorem boundg258 : Universal (edge g258) 7 :=
  LeafCertificates.relabel g258 PortPilot.g53 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg53) (by decide)

def g257p3 : Rule (edge g257) :=
  labelled_rule g257 g4 g258 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg4) (by exact @boundg258) (by decide) (by decide)

def g259 : Edges 8 := [(1,0), (2,1), (3,0), (7,3)]

theorem boundg259 : Universal (edge g259) 8 :=
  combine_pieces g259 g232 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4]).get
    5 3 (by exact @boundg232) (by exact @boundg2) (by decide) (by decide)

def g257p4 : Rule (edge g257) :=
  labelled_rule g257 g259 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg259) (by exact @boundg6) (by decide) (by decide)

def g257p2 : Rule (edge g257) :=
  labelled_rule g257 g6 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg6) (by exact @boundg120) (by decide) (by decide)

theorem boundg257 : Universal (edge g257) 13 :=
  ScoreSeed.by_scores ([g257p3, g257p4, g257p2] : List (Rule (edge g257))).get 13 5 6 (by decide) middle9

def g254p3 : Rule (edge g254) :=
  labelled_rule g254 g6 g257 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg6) (by exact @boundg257) (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 15 :=
  ScoreSeed.by_scores ([g254p4, g254p5, g254p3] : List (Rule (edge g254))).get 15 6 7 (by decide) middle8

def g251p3 : Rule (edge g251) :=
  labelled_rule g251 g6 g254 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg6) (by exact @boundg254) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 18 :=
  ScoreSeed.by_scores ([g251p6, g251p5, g251p3] : List (Rule (edge g251))).get 18 8 9 (by decide) middle7

def g245p3 : Rule (edge g245) :=
  labelled_rule g245 g6 g251 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @boundg6) (by exact @boundg251) (by decide) (by decide)

theorem boundg245 : Universal (edge g245) 19 :=
  ScoreSeed.by_scores ([g245p7, g245p6, g245p1, g245p3] : List (Rule (edge g245))).get 19 8 9 (by decide) middle6

def g244p3 : Rule (edge g244) :=
  labelled_rule g244 g6 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 19 (by exact @boundg6) (by exact @boundg245) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 20 :=
  by_window ([g244p7, g244p1, g244p2, g244p3] : List (Rule (edge g244))).get 20 0 10 (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 20 :=
  combine_pieces g243 g244 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    20 2 (by exact @boundg244) (by exact @boundg8) (by decide) (by decide)

def g242p13 : Rule (edge g242) :=
  labelled_rule g242 g6 g243 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg6) (by exact @boundg243) (by decide) (by decide)

theorem targetg242at28 : Universal (edge g242) 28 :=
  by_window ([g242p7, g242p13] : List (Rule (edge g242))).get 28 0 13 (by decide) (by decide)

theorem fixed85s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g151) 7 0 true) 28 :=
  SingleCatalog.placed _ g242 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg242at28) (by decide)

def cell85s1 : ShortWindow.Cell := ⟨85,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g150) 12 true (edge ForkSavingsGroup4.g151) 7
    ForkSavingsGroup4.site085Labels ForkSavingsGroup4.site085Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed85s1)⟩

def g260 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (13,12), (14,13), (15,13)]

def g261 : Edges 16 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9), (12,13), (13,14), (13,15)]

noncomputable def middle10grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g261) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g261) middle10grade 28 8 15 {5}
    [(0,5,false,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (4,1,false,0), (10,9,false,0), (11,9,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g261) (edge g4) middle10grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g262 : Edges 15 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10), (12,11), (13,12), (14,12)]

def g263 : Edges 11 := [(1,0), (2,0), (3,0), (4,5), (4,6), (8,7), (9,8), (10,8)]

def g264 : Edges 7 := [(0,1), (0,2), (4,3), (5,4), (6,4)]

theorem boundg264 : Universal (edge g264) 8 :=
  LeafCertificates.relabel g264 PortBatch.g391 ([0, 5, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem boundg263 : Universal (edge g263) 12 :=
  combine_pieces g263 g226 g264 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg226) (by exact @boundg264) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 16 :=
  combine_pieces g262 g24 g263 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg24) (by exact @boundg263) (by decide) (by decide)

def g260p0 : Rule (edge g260) :=
  labelled_rule g260 g262 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg262) (by exact @boundg6) (by decide) (by decide)

def g265 : Edges 15 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,0), (12,11), (13,12), (14,12)]

def g266 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (9,8), (10,9), (11,9)]

def g267 : Edges 12 := [(0,1), (0,5), (0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (8,9), (9,10), (9,11)]

noncomputable def middle11grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g267) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g267) middle11grade 20 8 11 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (8,0,true,0), (6,5,false,0), (7,5,false,0), (9,8,true,0), (10,9,true,0), (11,9,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g267) (edge g4) middle11grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g266p0 : Rule (edge g266) :=
  labelled_rule g266 g263 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg263) (by exact @boundg6) (by decide) (by decide)

def g268 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (7,0), (8,7), (9,8), (10,8)]

def g269 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

def g269p1 : Rule (edge g269) :=
  labelled_rule g269 g2 g143 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @boundg2) (by exact @boundg143) (by decide) (by decide)

def g270 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5), (7,5)]

def g271 : Edges 5 := [(1,0), (2,1), (3,1), (4,0)]

theorem boundg271 : Universal (edge g271) 5 :=
  LeafCertificates.relabel g271 PortBatch.g358 ([1, 0, 3, 4, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g270p5 : Rule (edge g270) :=
  labelled_rule g270 g8 g271 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg271) (by decide) (by decide)

def g272 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,4)]

theorem boundg272 : Universal (edge g272) 8 :=
  LeafCertificates.relabel g272 g230 ([0, 5, 6, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg230) (by decide)

def g270p2 : Rule (edge g270) :=
  labelled_rule g270 g6 g272 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg6) (by exact @boundg272) (by decide) (by decide)

theorem boundg270 : Universal (edge g270) 10 :=
  by_window ([g270p5, g270p2] : List (Rule (edge g270))).get 10 0 5 (by decide) (by decide)

def g269p2 : Rule (edge g269) :=
  labelled_rule g269 g6 g270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg6) (by exact @boundg270) (by decide) (by decide)

def g273 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

theorem boundg273 : Universal (edge g273) 8 :=
  LeafCertificates.relabel g273 g72 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg72) (by decide)

def g269p6 : Rule (edge g269) :=
  labelled_rule g269 g8 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg8) (by exact @boundg273) (by decide) (by decide)

theorem boundg269 : Universal (edge g269) 12 :=
  by_window ([g269p1, g269p2, g269p6] : List (Rule (edge g269))).get 12 0 6 (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 12 :=
  combine_pieces g268 g269 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg269) (by exact @boundg8) (by decide) (by decide)

def g266p5 : Rule (edge g266) :=
  labelled_rule g266 g6 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg6) (by exact @boundg268) (by decide) (by decide)

theorem boundg266 : Universal (edge g266) 20 :=
  ScoreSeed.by_scores ([g266p0, g266p5] : List (Rule (edge g266))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g266) (E:=edge g267) (by decide) middle11 (by decide))

theorem boundg265 : Universal (edge g265) 20 :=
  combine_pieces g265 g266 g2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg266) (by exact @boundg2) (by decide) (by decide)

def g260p1 : Rule (edge g260) :=
  labelled_rule g260 g6 g265 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg6) (by exact @boundg265) (by decide) (by decide)

theorem proofr88s0 : Universal (edge g260) 28 :=
  ScoreSeed.by_scores ([g260p0, g260p1] : List (Rule (edge g260))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g260) (E:=edge g261) (by decide) middle10 (by decide))

theorem fixed88s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 0 false) 28 :=
  SingleCatalog.placed _ g260 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr88s0) (by decide)

def cell88s0 : ShortWindow.Cell := ⟨88,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 5 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site088Labels ForkSavingsGroup4.site088Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed88s0)⟩

theorem fixed89s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 0 false) 28 :=
  SingleCatalog.placed _ g260 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr88s0) (by decide)

def cell89s0 : ShortWindow.Cell := ⟨89,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 9 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site089Labels ForkSavingsGroup4.site089Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed89s0)⟩

def g274 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (13,12), (13,14), (13,15)]

def g275 : Edges 16 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9), (12,13), (14,13), (15,13)]

noncomputable def middle12grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g275) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g275) middle12grade 28 8 15 {5}
    [(0,5,false,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,false,0), (13,12,true,0), (11,9,false,0), (14,13,false,0), (15,13,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g275) (edge g4) middle12grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g276 : Edges 15 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10), (12,11), (12,13), (12,14)]

def g277 : Edges 11 := [(1,0), (2,0), (3,0), (4,5), (4,6), (8,7), (8,9), (8,10)]

def g278 : Edges 7 := [(0,1), (0,2), (4,3), (4,5), (4,6)]

theorem boundg278 : Universal (edge g278) 8 :=
  LeafCertificates.relabel g278 PortBatch.g655 ([4, 5, 6, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg277 : Universal (edge g277) 12 :=
  combine_pieces g277 g226 g278 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg226) (by exact @boundg278) (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 16 :=
  combine_pieces g276 g24 g277 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg24) (by exact @boundg277) (by decide) (by decide)

def g274p0 : Rule (edge g274) :=
  labelled_rule g274 g276 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg276) (by exact @boundg6) (by decide) (by decide)

def g279 : Edges 15 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,0), (12,11), (12,13), (12,14)]

def g280 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (9,8), (9,10), (9,11)]

def g281 : Edges 12 := [(0,1), (0,5), (0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (8,9), (10,9), (11,9)]

noncomputable def middle13grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g281) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g281) middle13grade 20 8 11 {1}
    [(0,1,false,0), (5,0,true,0), (8,0,true,0), (6,5,false,0), (7,5,false,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g281) (edge g4) middle13grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g280p0 : Rule (edge g280) :=
  labelled_rule g280 g277 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg277) (by exact @boundg6) (by decide) (by decide)

def g282 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (7,0), (8,7), (8,9), (8,10)]

def g283 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (6,7), (6,8)]

def g284 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

theorem boundg284 : Universal (edge g284) 8 :=
  combine_pieces g284 g273 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg273) (by exact @boundg8) (by decide) (by decide)

def g283p6 : Rule (edge g283) :=
  labelled_rule g283 g6 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg6) (by exact @boundg284) (by decide) (by decide)

def g285 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg285 : Universal (edge g285) 7 :=
  LeafCertificates.relabel g285 g235 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg235) (by decide)

def g283p1 : Rule (edge g283) :=
  labelled_rule g283 g2 g285 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg2) (by exact @boundg285) (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 14 :=
  by_window ([g283p6, g283p1] : List (Rule (edge g283))).get 14 0 7 (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 14 :=
  combine_pieces g282 g283 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg283) (by exact @boundg8) (by decide) (by decide)

def g280p5 : Rule (edge g280) :=
  labelled_rule g280 g6 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg6) (by exact @boundg282) (by decide) (by decide)

def g286 : Edges 8 := [(1,0), (1,2), (1,3), (4,0), (5,4), (5,6), (5,7)]

theorem boundg286 : Universal (edge g286) 12 :=
  LeafCertificates.relabel g286 PortBatch.g661 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

def g280p1 : Rule (edge g280) :=
  labelled_rule g280 g2 g286 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg2) (by exact @boundg286) (by decide) (by decide)

theorem boundg280 : Universal (edge g280) 20 :=
  ScoreSeed.by_scores ([g280p0, g280p5, g280p1] : List (Rule (edge g280))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g280) (E:=edge g281) (by decide) middle13 (by decide))

theorem boundg279 : Universal (edge g279) 20 :=
  combine_pieces g279 g280 g2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg280) (by exact @boundg2) (by decide) (by decide)

def g274p1 : Rule (edge g274) :=
  labelled_rule g274 g6 g279 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg6) (by exact @boundg279) (by decide) (by decide)

theorem proofr88s1 : Universal (edge g274) 28 :=
  ScoreSeed.by_scores ([g274p0, g274p1] : List (Rule (edge g274))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g274) (E:=edge g275) (by decide) middle12 (by decide))

theorem fixed88s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 0 true) 28 :=
  SingleCatalog.placed _ g274 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr88s1) (by decide)

def cell88s1 : ShortWindow.Cell := ⟨88,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 5 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site088Labels ForkSavingsGroup4.site088Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed88s1)⟩

theorem fixed89s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 0 true) 28 :=
  SingleCatalog.placed _ g274 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr88s1) (by decide)

def cell89s1 : ShortWindow.Cell := ⟨89,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 9 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site089Labels ForkSavingsGroup4.site089Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed89s1)⟩

def g287 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (13,12), (14,13), (15,13)]

def g288 : Edges 16 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11), (12,13), (13,14), (13,15)]

noncomputable def middle14grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g288) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g288) middle14grade 28 8 15 {5}
    [(0,5,false,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (10,9,true,0), (11,9,true,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g288) (edge g4) middle14grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g289 : Edges 15 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (12,11), (13,12), (14,12)]

def g290 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (8,7), (9,8), (10,8)]

def g291 : Edges 7 := [(1,0), (2,0), (4,3), (5,4), (6,4)]

theorem boundg291 : Universal (edge g291) 8 :=
  combine_pieces g291 g22 g28 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 5 (by exact @boundg22) (by exact @boundg28) (by decide) (by decide)

theorem boundg290 : Universal (edge g290) 12 :=
  combine_pieces g290 g226 g291 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg226) (by exact @boundg291) (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 16 :=
  combine_pieces g289 g24 g290 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg24) (by exact @boundg290) (by decide) (by decide)

def g287p0 : Rule (edge g287) :=
  labelled_rule g287 g289 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg289) (by exact @boundg6) (by decide) (by decide)

def g292 : Edges 15 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8), (11,0), (12,11), (13,12), (14,12)]

def g293 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (9,8), (10,9), (11,9)]

def g293p1 : Rule (edge g293) :=
  labelled_rule g293 g2 g270 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg2) (by exact @boundg270) (by decide) (by decide)

def g294 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (8,7), (9,8), (10,8)]

def g294p1 : Rule (edge g294) :=
  labelled_rule g294 g2 g272 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg2) (by exact @boundg272) (by decide) (by decide)

def g295 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (8,7), (9,8)]

def g296 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (5,4)]

theorem boundg296 : Universal (edge g296) 6 :=
  LeafCertificates.relabel g296 g231 ([0, 4, 5, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg231) (by decide)

def g295p1 : Rule (edge g295) :=
  labelled_rule g295 g2 g296 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg2) (by exact @boundg296) (by decide) (by decide)

def g297 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6)]

def g297p1 : Rule (edge g297) :=
  labelled_rule g297 g2 g190 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg2) (by exact @boundg190) (by decide) (by decide)

def g298 : Edges 7 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5)]

def g298p1 : Rule (edge g298) :=
  labelled_rule g298 g8 g190 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg8) (by exact @boundg190) (by decide) (by decide)

def g298p2 : Rule (edge g298) :=
  labelled_rule g298 g6 g296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg6) (by exact @boundg296) (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 8 :=
  by_window ([g298p1, g298p2] : List (Rule (edge g298))).get 8 0 4 (by decide) (by decide)

def g297p2 : Rule (edge g297) :=
  labelled_rule g297 g6 g298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg6) (by exact @boundg298) (by decide) (by decide)

def g299 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg299 : Universal (edge g299) 7 :=
  LeafCertificates.relabel g299 g82 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg82) (by decide)

def g297p5 : Rule (edge g297) :=
  labelled_rule g297 g73 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg73) (by exact @boundg299) (by decide) (by decide)

theorem boundg297 : Universal (edge g297) 10 :=
  by_window ([g297p1, g297p2, g297p5] : List (Rule (edge g297))).get 10 0 4 (by decide) (by decide)

def g295p5 : Rule (edge g295) :=
  labelled_rule g295 g4 g297 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 10 (by exact @boundg4) (by exact @boundg297) (by decide) (by decide)

theorem boundg295 : Universal (edge g295) 13 :=
  by_window ([g295p1, g295p5] : List (Rule (edge g295))).get 13 1 6 (by decide) (by decide)

def g294p9 : Rule (edge g294) :=
  labelled_rule g294 g6 g295 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg6) (by exact @boundg295) (by decide) (by decide)

theorem boundg294 : Universal (edge g294) 16 :=
  by_window ([g294p1, g294p9] : List (Rule (edge g294))).get 16 0 8 (by decide) (by decide)

def g293p6 : Rule (edge g293) :=
  labelled_rule g293 g6 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg6) (by exact @boundg294) (by decide) (by decide)

theorem boundg293 : Universal (edge g293) 20 :=
  by_window ([g293p1, g293p6] : List (Rule (edge g293))).get 20 0 10 (by decide) (by decide)

theorem boundg292 : Universal (edge g292) 20 :=
  combine_pieces g292 g293 g2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg293) (by exact @boundg2) (by decide) (by decide)

def g287p1 : Rule (edge g287) :=
  labelled_rule g287 g6 g292 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg6) (by exact @boundg292) (by decide) (by decide)

theorem proofr90s0 : Universal (edge g287) 28 :=
  ScoreSeed.by_scores ([g287p0, g287p1] : List (Rule (edge g287))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g287) (E:=edge g288) (by decide) middle14 (by decide))

theorem fixed90s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 0 false) 28 :=
  SingleCatalog.placed _ g287 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr90s0) (by decide)

def cell90s0 : ShortWindow.Cell := ⟨90,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 5 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site090Labels ForkSavingsGroup5.site090Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed90s0)⟩

theorem fixed91s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 0 false) 28 :=
  SingleCatalog.placed _ g287 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr90s0) (by decide)

def cell91s0 : ShortWindow.Cell := ⟨91,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 9 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site091Labels ForkSavingsGroup5.site091Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed91s0)⟩

def g300 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (13,12), (13,14), (13,15)]

def g301 : Edges 16 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11), (12,13), (14,13), (15,13)]

noncomputable def middle15grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g301) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g301) middle15grade 28 8 15 {5}
    [(0,5,false,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (10,9,true,0), (11,9,true,0), (13,12,true,0), (4,1,false,0), (14,13,false,0), (15,13,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g301) (edge g4) middle15grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g302 : Edges 15 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (12,11), (12,13), (12,14)]

def g303 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (8,7), (8,9), (8,10)]

theorem boundg303 : Universal (edge g303) 12 :=
  LeafCertificates.relabel g303 g277 ([8, 7, 9, 10, 4, 5, 6, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg277) (by decide)

theorem boundg302 : Universal (edge g302) 16 :=
  combine_pieces g302 g24 g303 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg24) (by exact @boundg303) (by decide) (by decide)

def g300p0 : Rule (edge g300) :=
  labelled_rule g300 g302 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg302) (by exact @boundg6) (by decide) (by decide)

def g304 : Edges 15 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14)]

def g305 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (9,8), (9,10), (9,11)]

def g306 : Edges 12 := [(0,1), (0,5), (0,8), (1,2), (1,3), (1,4), (5,6), (5,7), (8,9), (10,9), (11,9)]

noncomputable def middle16grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g306) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g306) middle16grade 20 9 11 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (8,0,true,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (6,5,true,0), (7,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g306) (edge g4) middle16grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g305p0 : Rule (edge g305) :=
  labelled_rule g305 g303 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg303) (by exact @boundg6) (by decide) (by decide)

def g307 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0)]

def g308 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0)]

def g308p1 : Rule (edge g308) :=
  labelled_rule g308 g2 g271 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg2) (by exact @boundg271) (by decide) (by decide)

def g309 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,0)]

def g309p1 : Rule (edge g309) :=
  labelled_rule g309 g8 g271 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg8) (by exact @boundg271) (by decide) (by decide)

def g310 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,3), (6,0)]

theorem boundg310 : Universal (edge g310) 8 :=
  LeafCertificates.relabel g310 PortBatch.g765 ([1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg765) (by decide)

def g309p2 : Rule (edge g309) :=
  labelled_rule g309 g6 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg6) (by exact @boundg310) (by decide) (by decide)

theorem boundg309 : Universal (edge g309) 10 :=
  by_window ([g309p1, g309p2] : List (Rule (edge g309))).get 10 0 5 (by decide) (by decide)

def g308p2 : Rule (edge g308) :=
  labelled_rule g308 g6 g309 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg6) (by exact @boundg309) (by decide) (by decide)

def g308p5 : Rule (edge g308) :=
  labelled_rule g308 g8 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5)]).get
    2 8 (by exact @boundg8) (by exact @boundg273) (by decide) (by decide)

theorem boundg308 : Universal (edge g308) 12 :=
  by_window ([g308p1, g308p2, g308p5] : List (Rule (edge g308))).get 12 0 5 (by decide) (by decide)

theorem boundg307 : Universal (edge g307) 12 :=
  combine_pieces g307 g308 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg308) (by exact @boundg8) (by decide) (by decide)

def g305p9 : Rule (edge g305) :=
  labelled_rule g305 g6 g307 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg6) (by exact @boundg307) (by decide) (by decide)

def g311 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (5,6), (5,7)]

def g312 : Edges 7 := [(1,0), (2,1), (3,1), (4,0)]

theorem boundg312 : Universal (edge g312) 7 :=
  combine_pieces g312 g271 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg271) (by exact @boundg8) (by decide) (by decide)

def g311p5 : Rule (edge g311) :=
  labelled_rule g311 g6 g312 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg6) (by exact @boundg312) (by decide) (by decide)

def g311p4 : Rule (edge g311) :=
  labelled_rule g311 g12 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg12) (by exact @boundg28) (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 11 :=
  by_window ([g311p5, g311p4] : List (Rule (edge g311))).get 11 0 5 (by decide) (by decide)

def g305p1 : Rule (edge g305) :=
  labelled_rule g305 g2 g311 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 11 (by exact @boundg2) (by exact @boundg311) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 20 :=
  ScoreSeed.by_scores ([g305p0, g305p9, g305p1] : List (Rule (edge g305))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g305) (E:=edge g306) (by decide) middle16 (by decide))

theorem boundg304 : Universal (edge g304) 20 :=
  combine_pieces g304 g305 g2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg305) (by exact @boundg2) (by decide) (by decide)

def g300p1 : Rule (edge g300) :=
  labelled_rule g300 g6 g304 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg6) (by exact @boundg304) (by decide) (by decide)

theorem proofr90s1 : Universal (edge g300) 28 :=
  ScoreSeed.by_scores ([g300p0, g300p1] : List (Rule (edge g300))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g300) (E:=edge g301) (by decide) middle15 (by decide))

theorem fixed90s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 0 true) 28 :=
  SingleCatalog.placed _ g300 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr90s1) (by decide)

def cell90s1 : ShortWindow.Cell := ⟨90,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 5 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site090Labels ForkSavingsGroup5.site090Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed90s1)⟩

theorem fixed91s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 0 true) 28 :=
  SingleCatalog.placed _ g300 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr90s1) (by decide)

def cell91s1 : ShortWindow.Cell := ⟨91,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 9 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site091Labels ForkSavingsGroup5.site091Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed91s1)⟩

def g313 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (13,12), (13,14), (13,15)]

def g314 : Edges 16 := [(0,1), (0,5), (0,9), (0,12), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (12,13), (14,13), (15,13)]

noncomputable def middle17grade : Fin 16 → ℕ := ([0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g314) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g314) middle17grade 28 8 15 {1}
    [(0,1,false,0), (5,0,true,0), (9,0,true,0), (12,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,false,0), (13,12,true,0), (11,9,false,0), (14,13,false,0), (15,13,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g314) (edge g4) middle17grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g315 : Edges 15 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (12,11), (12,13), (12,14)]

theorem boundg315 : Universal (edge g315) 16 :=
  LeafCertificates.relabel g315 g302 ([0, 1, 2, 3, 12, 11, 13, 14, 8, 9, 10, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg302) (by decide)

def g313p0 : Rule (edge g313) :=
  labelled_rule g313 g315 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg315) (by exact @boundg6) (by decide) (by decide)

def g316 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (11,0), (12,11), (12,13), (12,14)]

def g317 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (10,11), (10,12)]

def g318 : Edges 13 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (9,10), (11,10), (12,10)]

noncomputable def middle18grade : Fin 13 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g318) 22 8 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g318) middle18grade 22 8 13 {1}
    [(0,1,false,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (10,9,true,0), (11,10,false,0), (12,10,false,0), (8,5,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g318) (edge g4) middle18grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g319 : Edges 12 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (9,8), (9,10), (9,11)]

def g320 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (5,6), (5,7)]

theorem boundg320 : Universal (edge g320) 10 :=
  LeafCertificates.relabel g320 PendantCorners06.g116 ([0, 5, 6, 7, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg116) (by decide)

theorem boundg319 : Universal (edge g319) 14 :=
  combine_pieces g319 g226 g320 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 10 (by exact @boundg226) (by exact @boundg320) (by decide) (by decide)

def g317p0 : Rule (edge g317) :=
  labelled_rule g317 g319 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg319) (by exact @boundg6) (by decide) (by decide)

def g321 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0)]

def g322 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0)]

def g322p1 : Rule (edge g322) :=
  labelled_rule g322 g2 g273 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg2) (by exact @boundg273) (by decide) (by decide)

def g323 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,0)]

theorem boundg323 : Universal (edge g323) 12 :=
  LeafCertificates.relabel g323 g308 ([0, 5, 6, 7, 1, 2, 3, 4, 8]).get false (by decide) (by decide) (by exact @boundg308) (by decide)

def g322p2 : Rule (edge g322) :=
  labelled_rule g322 g6 g323 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg6) (by exact @boundg323) (by decide) (by decide)

theorem boundg322 : Universal (edge g322) 16 :=
  by_window ([g322p1, g322p2] : List (Rule (edge g322))).get 16 0 8 (by decide) (by decide)

theorem boundg321 : Universal (edge g321) 16 :=
  combine_pieces g321 g322 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    16 2 (by exact @boundg322) (by exact @boundg8) (by decide) (by decide)

def g317p10 : Rule (edge g317) :=
  labelled_rule g317 g6 g321 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg6) (by exact @boundg321) (by decide) (by decide)

def g317p1 : Rule (edge g317) :=
  labelled_rule g317 g2 g283 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 14 (by exact @boundg2) (by exact @boundg283) (by decide) (by decide)

theorem boundg317 : Universal (edge g317) 22 :=
  ScoreSeed.by_scores ([g317p0, g317p10, g317p1] : List (Rule (edge g317))).get 22 8 13 (by decide) (PortOrder.turn_middle (D:=edge g317) (E:=edge g318) (by decide) middle18 (by decide))

theorem boundg316 : Universal (edge g316) 22 :=
  combine_pieces g316 g317 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg317) (by exact @boundg8) (by decide) (by decide)

def g313p9 : Rule (edge g313) :=
  labelled_rule g313 g6 g316 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg6) (by exact @boundg316) (by decide) (by decide)

def g313p1 : Rule (edge g313) :=
  labelled_rule g313 g2 g280 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 20 (by exact @boundg2) (by exact @boundg280) (by decide) (by decide)

theorem proofr92s1 : Universal (edge g313) 28 :=
  ScoreSeed.by_scores ([g313p0, g313p9, g313p1] : List (Rule (edge g313))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g313) (E:=edge g314) (by decide) middle17 (by decide))

theorem fixed92s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 0 true) 28 :=
  SingleCatalog.placed _ g313 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell92s1 : ShortWindow.Cell := ⟨92,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 1 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site092Labels ForkSavingsGroup5.site092Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed92s1)⟩

theorem fixed93s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 0 true) 28 :=
  SingleCatalog.placed _ g313 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell93s1 : ShortWindow.Cell := ⟨93,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 5 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site093Labels ForkSavingsGroup5.site093Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed93s1)⟩

theorem fixed94s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 0 true) 28 :=
  SingleCatalog.placed _ g313 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell94s1 : ShortWindow.Cell := ⟨94,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 9 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site094Labels ForkSavingsGroup5.site094Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed94s1)⟩

def g324 : Edges 16 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (13,12), (14,13), (15,13)]

def g325 : Edges 16 := [(0,1), (0,7), (2,1), (2,3), (2,12), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (8,11), (12,13), (13,14), (13,15)]

def targetg324at28grade : Fin 16 → ℕ := ([0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg324at28mid : PortOrder.Middle (edge g325) 28 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g325) targetg324at28grade 28 11 15 {3}
    [(2,3,false,0), (1,2,true,0), (12,2,true,0), (0,1,false,0), (13,12,true,0), (7,0,true,0), (14,13,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (15,13,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g325) (edge g4) targetg324at28grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg4) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g326 : Edges 15 := [(1,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,11), (13,12), (14,12)]

def g327 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

def g328 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (6,5), (7,5)]

theorem boundg327 : Universal (edge g327) 12 :=
  LeafCertificates.relabel g327 PortBatch.g613 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg328 : Universal (edge g328) 9 :=
  LeafCertificates.relabel g328 PortBatch.g374 ([1, 2, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

theorem boundg326 : Universal (edge g326) 16 :=
  combine_pieces g326 g327 g328 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 9 (by exact @boundg327) (by exact @boundg328) (by decide) (by decide)

def g324p2 : Rule (edge g324) :=
  labelled_rule g324 g326 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg326) (by exact @boundg6) (by decide) (by decide)

def g329 : Edges 15 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (11,2), (12,11), (13,12), (14,12)]

def g330 : Edges 11 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,2), (8,7), (9,8), (10,8)]

def g331 : Edges 7 := [(1,0), (1,2), (3,2), (4,3), (5,4), (6,4)]

theorem boundg331 : Universal (edge g331) 8 :=
  LeafCertificates.relabel g331 g5 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

def g330p3 : Rule (edge g330) :=
  labelled_rule g330 g2 g331 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg2) (by exact @boundg331) (by decide) (by decide)

def g332 : Edges 10 := [(2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,7), (9,7)]

theorem boundg332 : Universal (edge g332) 12 :=
  combine_pieces g332 g269 g4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg269) (by exact @boundg4) (by decide) (by decide)

def g330p1 : Rule (edge g330) :=
  labelled_rule g330 g6 g332 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg6) (by exact @boundg332) (by decide) (by decide)

theorem boundg330 : Universal (edge g330) 16 :=
  by_window ([g330p3, g330p1] : List (Rule (edge g330))).get 16 0 8 (by decide) (by decide)

theorem boundg329 : Universal (edge g329) 17 :=
  combine_pieces g329 g330 g226 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg330) (by exact @boundg226) (by decide) (by decide)

def g324p7 : Rule (edge g324) :=
  labelled_rule g324 g6 g329 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg6) (by exact @boundg329) (by decide) (by decide)

theorem targetg324at28 : Universal (edge g324) 28 :=
  ScoreSeed.by_scores ([g324p2, g324p7] : List (Rule (edge g324))).get 28 12 16 (by decide) (PortOrder.turn_middle (D:=edge g324) (E:=edge g325) (by decide) targetg324at28mid (by decide))

theorem fixed97s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g37) 2 0 false) 28 :=
  SingleCatalog.placed _ g324 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg324at28) (by decide)

def cell97s0 : ShortWindow.Cell := ⟨97,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g36) 3 true (edge ForkSavingsGroup5.g37) 2
    ForkSavingsGroup5.site097Labels ForkSavingsGroup5.site097Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed97s0)⟩

theorem fixed98s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g37) 2 0 false) 28 :=
  SingleCatalog.placed _ g324 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg324at28) (by decide)

def cell98s0 : ShortWindow.Cell := ⟨98,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g36) 7 true (edge ForkSavingsGroup5.g37) 2
    ForkSavingsGroup5.site098Labels ForkSavingsGroup5.site098Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed98s0)⟩

def cells : List ShortWindow.Cell := [cell80s1, cell80s0, cell81s0, cell81s1, cell82s0, cell82s1, cell83s1, cell83s0, cell84s0, cell84s1, cell85s0, cell85s1, cell88s0, cell89s0, cell88s1, cell89s1, cell90s0, cell91s0, cell90s1, cell91s1, cell92s1, cell93s1, cell94s1, cell97s0, cell98s0]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group4
