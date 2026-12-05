import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group4
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g1 : Edges 12 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (9,7), (10,9), (11,9)]

def g2 : Edges 4 := [(0,1), (0,2), (0,3)]

def g3 : Edges 7 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2)]

def g4 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg3 : Universal (edge g3) 9 :=
  LeafCertificates.relabel g3 PortBatch.g114 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg1 : Universal (edge g1) 13 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 6 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 6 :=
  LeafCertificates.relabel g2 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 6 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g5 : Edges 3 := [(1,0), (2,0)]

def g6 : Edges 13 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11)]

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g7 : Edges 12 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11)]

def g8 : Edges 1 := []

def g9 : Edges 8 := [(0,1), (0,3), (3,4), (4,5), (4,6), (4,7)]

def g10 : Edges 3 := []

def g11 : Edges 7 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6)]

def g12 : Edges 3 := [(0,1), (0,2)]

theorem boundg12 : Universal (edge g12) 4 :=
  LeafCertificates.relabel g12 g5 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg10 : Universal (edge g10) 3 :=
  LeafCertificates.relabel g10 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g11p3 : Rule (edge g11) :=
  labelled_rule g11 g12 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @boundg12) (by exact @boundg10) (by decide) (by decide)

def g13 : Edges 2 := [(0,1)]

theorem boundg13 : Universal (edge g13) 2 :=
  LeafCertificates.relabel g13 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g11p2 : Rule (edge g11) :=
  labelled_rule g11 g13 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 6 (by exact @boundg13) (by exact @boundg2) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 10 :=
  by_window ([g11p3, g11p2] : List (Rule (edge g11))).get 10 2 3 (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 1 :=
  LeafCertificates.relabel g8 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem boundg9 : Universal (edge g9) 10 :=
  combine_pieces g9 g11 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg11) (by exact @boundg8) (by decide) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g9 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g14 : Edges 11 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9), (7,10)]

def g15 : Edges 0 := []

def g16 : Edges 2 := []

theorem boundg16 : Universal (edge g16) 2 :=
  LeafCertificates.relabel g16 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g9 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg9) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 10 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9)]

def g18 : Edges 7 := [(0,1), (0,3), (3,4), (4,5), (4,6)]

def g19 : Edges 6 := [(0,1), (0,2), (2,3), (3,4), (3,5)]

def g20 : Edges 5 := [(1,2), (2,3), (2,4)]

theorem boundg15 : Universal (edge g15) 0 :=
  LeafCertificates.relabel g15 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg20 : Universal (edge g20) 5 :=
  LeafCertificates.relabel g20 PortBatch.g350 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g15 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg15) (by exact @boundg20) (by decide) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g13 g12 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg13) (by exact @boundg12) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 8 :=
  by_window ([g19p0, g19p2] : List (Rule (edge g19))).get 8 0 4 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  combine_pieces g18 g19 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg19) (by exact @boundg8) (by decide) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g18 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg18) (by exact @boundg16) (by decide) (by decide)

def g21 : Edges 9 := [(0,1), (0,5), (1,2), (2,4), (3,2), (5,6), (6,7), (6,8)]

def g22 : Edges 5 := [(0,1), (1,2), (2,3), (2,4)]

def g23 : Edges 3 := [(0,2), (1,0)]

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 g4 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg23 : Universal (edge g23) 3 :=
  LeafCertificates.relabel g23 PortPilot.g22 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g22 g23 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g18 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg18) (by exact @boundg8) (by decide) (by decide)

def g24 : Edges 5 := [(0,1), (1,2), (2,4), (3,2)]

theorem boundg24 : Universal (edge g24) 5 :=
  LeafCertificates.relabel g24 PortPilot.g20 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g21p5 : Rule (edge g21) :=
  labelled_rule g21 g24 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 4 (by exact @boundg24) (by exact @boundg12) (by decide) (by decide)

def g25 : Edges 6 := [(0,1), (0,5), (1,2), (2,4), (3,2)]

def g26 : Edges 5 := [(0,1), (1,3), (2,1)]

theorem boundg26 : Universal (edge g26) 5 :=
  LeafCertificates.relabel g26 g20 ([3, 2, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g15 g26 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg15) (by exact @boundg26) (by decide) (by decide)

def g25p1 : Rule (edge g25) :=
  labelled_rule g25 g13 g23 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg13) (by exact @boundg23) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 7 :=
  by_window ([g25p0, g25p1] : List (Rule (edge g25))).get 7 0 3 (by decide) (by decide)

def g21p6 : Rule (edge g21) :=
  labelled_rule g21 g25 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    7 2 (by exact @boundg25) (by exact @boundg16) (by decide) (by decide)

def g27 : Edges 8 := [(0,1), (0,5), (1,2), (2,4), (3,2), (5,6), (6,7)]

def g28 : Edges 4 := [(0,1), (1,2), (2,3)]

theorem boundg28 : Universal (edge g28) 4 :=
  LeafCertificates.relabel g28 PortPilot.g12 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g28 g23 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg28) (by exact @boundg23) (by decide) (by decide)

def g29 : Edges 6 := [(0,1), (0,3), (3,4), (4,5)]

def g30 : Edges 5 := [(0,1), (0,2), (2,3), (3,4)]

theorem boundg30 : Universal (edge g30) 5 :=
  PortSmall.certified g30 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([0, 4, 1, 2, 3]).get, ([1, 2, 3, 4, 0]).get, ([3, 4, 1, 2, 0]).get] (by decide) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 6 :=
  combine_pieces g29 g30 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg30) (by exact @boundg8) (by decide) (by decide)

def g27p2 : Rule (edge g27) :=
  labelled_rule g27 g29 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg29) (by exact @boundg8) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 9 :=
  by_window ([g27p1, g27p2] : List (Rule (edge g27))).get 9 4 1 (by decide) (by decide)

def g21p7 : Rule (edge g21) :=
  labelled_rule g21 g27 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7]).get
    9 0 (by exact @boundg27) (by exact @boundg15) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  by_window ([g21p1, g21p2, g21p5, g21p6, g21p7] : List (Rule (edge g21))).get 10 5 0 (by decide) (by decide)

def g17p4 : Rule (edge g17) :=
  labelled_rule g17 g21 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg21) (by exact @boundg15) (by decide) (by decide)

def g31 : Edges 4 := [(0,2), (0,3), (1,0)]

theorem boundg31 : Universal (edge g31) 5 :=
  LeafCertificates.relabel g31 PortPilot.g16 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g22 g31 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg22) (by exact @boundg31) (by decide) (by decide)

def g32 : Edges 6 := [(0,1), (1,2), (2,4), (2,5), (3,2)]

theorem boundg32 : Universal (edge g32) 7 :=
  LeafCertificates.relabel g32 PortBatch.g116 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

def g17p6 : Rule (edge g17) :=
  labelled_rule g17 g32 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    7 4 (by exact @boundg32) (by exact @boundg12) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 12 :=
  by_window ([g17p2, g17p4, g17p1, g17p6] : List (Rule (edge g17))).get 12 6 0 (by decide) (by decide)

def g14p8 : Rule (edge g14) :=
  labelled_rule g14 g17 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9]).get
    12 0 (by exact @boundg17) (by exact @boundg15) (by decide) (by decide)

def g33 : Edges 6 := [(0,1), (1,2), (2,3), (2,4), (2,5)]

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 PortBatch.g119 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g33 g31 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg33) (by exact @boundg31) (by decide) (by decide)

def g14p6 : Rule (edge g14) :=
  labelled_rule g14 g32 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @boundg32) (by exact @boundg2) (by decide) (by decide)

def g34 : Edges 7 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2)]

def g35 : Edges 4 := [(0,1), (0,3)]

theorem boundg35 : Universal (edge g35) 4 :=
  LeafCertificates.relabel g35 PortBatch.g550 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g35 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3]).get
    4 2 (by exact @boundg35) (by exact @boundg16) (by decide) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g13 g31 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg31) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 9 :=
  by_window ([g34p2, g34p1] : List (Rule (edge g34))).get 9 2 2 (by decide) (by decide)

def g14p7 : Rule (edge g14) :=
  labelled_rule g14 g34 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    9 3 (by exact @boundg34) (by exact @boundg10) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  by_window ([g14p2, g14p8, g14p1, g14p6, g14p7] : List (Rule (edge g14))).get 14 7 0 (by decide) (by decide)

def g7p4 : Rule (edge g7) :=
  labelled_rule g7 g14 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g36 : Edges 5 := [(0,2), (0,3), (0,4), (1,0)]

theorem boundg36 : Universal (edge g36) 7 :=
  LeafCertificates.relabel g36 PortPilot.g3 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g7p1 : Rule (edge g7) :=
  labelled_rule g7 g33 g36 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg33) (by exact @boundg36) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 17 :=
  by_window ([g7p2, g7p4, g7p1] : List (Rule (edge g7))).get 17 8 0 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 17 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    17 1 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g0p12 : Rule (edge g0) :=
  labelled_rule g0 g5 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 17 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  by_window ([g0p7, g0p12] : List (Rule (edge g0))).get 30 4 6 (by decide) (by decide)

theorem fixed80s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g83) 7 1 false) 30 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def cell80s1 : ShortWindow.Cell := ⟨80,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 8 false (edge ForkSavingsGroup4.g83) 7
    ForkSavingsGroup4.site080Labels ForkSavingsGroup4.site080Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed80s0)⟩

def g37 : Edges 17 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g38 : Edges 13 := [(0,1), (0,3), (3,4), (4,5), (4,6), (4,7), (8,3), (8,9), (10,8), (10,11), (10,12)]

def g39 : Edges 12 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8), (9,7), (9,10), (9,11)]

def g40 : Edges 7 := [(0,1), (2,3), (4,2), (4,5), (4,6)]

theorem boundg40 : Universal (edge g40) 7 :=
  LeafCertificates.relabel g40 PortPilot.g86 ([5, 6, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g39p2 : Rule (edge g39) :=
  labelled_rule g39 g40 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 6 (by exact @boundg40) (by exact @boundg2) (by decide) (by decide)

def g41 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g40 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg40) (by exact @boundg15) (by decide) (by decide)

def g42 : Edges 4 := [(0,1), (0,2)]

theorem boundg42 : Universal (edge g42) 4 :=
  LeafCertificates.relabel g42 g35 ([0, 1, 3, 2]).get false (by decide) (by decide) (by exact @boundg35) (by decide)

def g41p3 : Rule (edge g41) :=
  labelled_rule g41 g12 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg12) (by exact @boundg42) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 11 :=
  by_window ([g41p2, g41p3] : List (Rule (edge g41))).get 11 4 0 (by decide) (by decide)

def g39p3 : Rule (edge g39) :=
  labelled_rule g39 g41 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg41) (by exact @boundg10) (by decide) (by decide)

def g43 : Edges 8 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6)]

theorem boundg43 : Universal (edge g43) 10 :=
  LeafCertificates.relabel g43 g9 ([0, 1, 3, 4, 5, 6, 7, 2]).get false (by decide) (by decide) (by exact @boundg9) (by decide)

def g39p7 : Rule (edge g39) :=
  labelled_rule g39 g12 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg12) (by exact @boundg43) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 17 :=
  by_window ([g39p2, g39p3, g39p7] : List (Rule (edge g39))).get 17 4 3 (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 17 :=
  combine_pieces g38 g39 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg39) (by exact @boundg8) (by decide) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g38 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 3 (by exact @boundg38) (by exact @boundg10) (by decide) (by decide)

def g44 : Edges 16 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9), (7,10), (11,6), (11,12), (13,11), (13,14), (13,15)]

def g45 : Edges 11 := [(0,1), (1,2), (2,4), (2,5), (3,2), (6,7), (8,6), (8,9), (8,10)]

def g46 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg46 : Universal (edge g46) 7 :=
  LeafCertificates.relabel g46 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg45 : Universal (edge g45) 12 :=
  combine_pieces g45 g46 g32 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 7 (by exact @boundg46) (by exact @boundg32) (by decide) (by decide)

def g44p6 : Rule (edge g44) :=
  labelled_rule g44 g45 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g44p2 : Rule (edge g44) :=
  labelled_rule g44 g38 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 2 (by exact @boundg38) (by exact @boundg16) (by decide) (by decide)

def g47 : Edges 15 := [(0,1), (0,5), (1,2), (2,4), (3,2), (5,6), (6,7), (6,8), (6,9), (10,5), (10,11), (12,10), (12,13), (12,14)]

def g48 : Edges 10 := [(0,1), (1,2), (2,4), (3,2), (5,6), (7,5), (7,8), (7,9)]

theorem boundg48 : Universal (edge g48) 10 :=
  combine_pieces g48 g46 g24 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 5 (by exact @boundg46) (by exact @boundg24) (by decide) (by decide)

def g47p5 : Rule (edge g47) :=
  labelled_rule g47 g48 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 6 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

def g49 : Edges 11 := [(0,1), (0,5), (1,2), (2,4), (3,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g50 : Edges 10 := [(0,1), (0,5), (1,2), (2,4), (3,2), (6,5), (6,7)]

def g51 : Edges 8 := [(0,1), (0,5), (1,2), (2,4), (3,2), (6,5), (6,7)]

def g52 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg52 : Universal (edge g52) 4 :=
  LeafCertificates.relabel g52 PortBatch.g8 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g52 g23 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg52) (by exact @boundg23) (by decide) (by decide)

def g53 : Edges 7 := [(0,1), (1,2), (2,4), (3,2), (5,6)]

theorem boundg53 : Universal (edge g53) 7 :=
  LeafCertificates.relabel g53 PortPilot.g67 ([4, 0, 1, 2, 3, 6, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg67) (by decide)

def g51p5 : Rule (edge g51) :=
  labelled_rule g51 g53 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    7 0 (by exact @boundg53) (by exact @boundg15) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 10 :=
  by_window ([g51p1, g51p5] : List (Rule (edge g51))).get 10 4 0 (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 10 :=
  combine_pieces g50 g51 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg51) (by exact @boundg16) (by decide) (by decide)

def g49p8 : Rule (edge g49) :=
  labelled_rule g49 g15 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg15) (by exact @boundg50) (by decide) (by decide)

def g54 : Edges 7 := [(0,1), (0,5), (1,2), (2,4), (3,2)]

theorem boundg54 : Universal (edge g54) 7 :=
  combine_pieces g54 g25 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg25) (by exact @boundg8) (by decide) (by decide)

def g49p6 : Rule (edge g49) :=
  labelled_rule g49 g12 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg12) (by exact @boundg54) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 14 :=
  by_window ([g49p8, g49p6] : List (Rule (edge g49))).get 14 0 7 (by decide) (by decide)

def g47p6 : Rule (edge g47) :=
  labelled_rule g47 g49 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @boundg49) (by exact @boundg10) (by decide) (by decide)

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g38 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 1 (by exact @boundg38) (by exact @boundg8) (by decide) (by decide)

def g55 : Edges 14 := [(0,1), (0,4), (1,2), (3,2), (4,5), (5,6), (5,7), (5,8), (9,4), (9,10), (11,9), (11,12), (11,13)]

def g56 : Edges 9 := [(0,1), (1,2), (3,2), (4,5), (6,4), (6,7), (6,8)]

def g57 : Edges 4 := [(0,1), (1,2), (3,2)]

theorem boundg57 : Universal (edge g57) 4 :=
  LeafCertificates.relabel g57 PortPilot.g29 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem boundg56 : Universal (edge g56) 9 :=
  combine_pieces g56 g46 g57 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg46) (by exact @boundg57) (by decide) (by decide)

def g55p4 : Rule (edge g55) :=
  labelled_rule g55 g56 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 6 (by exact @boundg56) (by exact @boundg2) (by decide) (by decide)

def g58 : Edges 10 := [(0,1), (0,4), (1,2), (3,2), (5,4), (5,6), (7,5), (7,8), (7,9)]

def g59 : Edges 9 := [(0,1), (0,4), (1,2), (3,2), (5,4), (5,6)]

def g60 : Edges 7 := [(0,1), (0,4), (1,2), (3,2), (5,4), (5,6)]

def g61 : Edges 2 := [(1,0)]

theorem boundg61 : Universal (edge g61) 2 :=
  LeafCertificates.relabel g61 g13 ([1, 0]).get false (by decide) (by decide) (by exact @boundg13) (by decide)

def g60p1 : Rule (edge g60) :=
  labelled_rule g60 g52 g61 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg52) (by exact @boundg61) (by decide) (by decide)

def g62 : Edges 6 := [(0,1), (1,2), (3,2), (4,5)]

theorem boundg62 : Universal (edge g62) 6 :=
  LeafCertificates.relabel g62 PortPilot.g82 ([3, 0, 1, 2, 5, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g60p4 : Rule (edge g60) :=
  labelled_rule g60 g62 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg62) (by exact @boundg15) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 8 :=
  by_window ([g60p1, g60p4] : List (Rule (edge g60))).get 8 4 0 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 9 :=
  combine_pieces g59 g60 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @boundg60) (by exact @boundg16) (by decide) (by decide)

def g58p7 : Rule (edge g58) :=
  labelled_rule g58 g15 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg15) (by exact @boundg59) (by decide) (by decide)

def g63 : Edges 6 := [(0,1), (0,4), (1,2), (3,2)]

def g64 : Edges 5 := [(0,1), (0,4), (1,2), (3,2)]

theorem boundg64 : Universal (edge g64) 5 :=
  PortSmall.certified g64 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 4, 3]).get, ([0, 2, 4, 3, 1]).get, ([3, 4, 2, 1, 0]).get, ([0, 3, 4, 2, 1]).get, ([1, 2, 0, 3, 4]).get, ([2, 0, 1, 4, 3]).get] (by decide) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 6 :=
  combine_pieces g63 g64 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg64) (by exact @boundg8) (by decide) (by decide)

def g58p5 : Rule (edge g58) :=
  labelled_rule g58 g12 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg12) (by exact @boundg63) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 13 :=
  by_window ([g58p7, g58p5] : List (Rule (edge g58))).get 13 0 6 (by decide) (by decide)

def g55p5 : Rule (edge g55) :=
  labelled_rule g55 g58 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg58) (by exact @boundg10) (by decide) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g38 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 0 (by exact @boundg38) (by exact @boundg15) (by decide) (by decide)

def g65 : Edges 11 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,1), (6,7), (8,6), (8,9), (8,10)]

def g66 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,1), (6,7)]

def g67 : Edges 8 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,1), (6,7)]

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g52 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg52) (by exact @boundg10) (by decide) (by decide)

def g68 : Edges 3 := [(1,2)]

theorem boundg68 : Universal (edge g68) 3 :=
  LeafCertificates.relabel g68 PortBatch.g117 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g68 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 6 (by exact @boundg68) (by exact @boundg2) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 11 :=
  by_window ([g67p2, g67p1] : List (Rule (edge g67))).get 11 3 3 (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 11 :=
  combine_pieces g66 g67 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg67) (by exact @boundg16) (by decide) (by decide)

def g65p8 : Rule (edge g65) :=
  labelled_rule g65 g15 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg15) (by exact @boundg66) (by decide) (by decide)

def g69 : Edges 7 := [(0,1), (1,2), (2,3), (2,4), (2,5)]

theorem boundg69 : Universal (edge g69) 8 :=
  LeafCertificates.relabel g69 PortBatch.g304 ([5, 0, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g65p6 : Rule (edge g65) :=
  labelled_rule g65 g12 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg12) (by exact @boundg69) (by decide) (by decide)

def g70 : Edges 6 := [(1,2), (3,1), (3,4), (3,5)]

theorem boundg70 : Universal (edge g70) 7 :=
  LeafCertificates.relabel g70 PendantCases.g656 ([3, 1, 2, 0, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg656) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g70 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 6 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 15 :=
  by_window ([g65p8, g65p6, g65p1] : List (Rule (edge g65))).get 15 0 6 (by decide) (by decide)

def g55p1 : Rule (edge g55) :=
  labelled_rule g55 g65 g61 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg65) (by exact @boundg61) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 19 :=
  by_window ([g55p4, g55p5, g55p2, g55p1] : List (Rule (edge g55))).get 19 9 0 (by decide) (by decide)

def g47p4 : Rule (edge g47) :=
  labelled_rule g47 g55 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 0 (by exact @boundg55) (by exact @boundg15) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 20 :=
  by_window ([g47p5, g47p6, g47p2, g47p4] : List (Rule (edge g47))).get 20 10 0 (by decide) (by decide)

def g44p4 : Rule (edge g44) :=
  labelled_rule g44 g47 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    20 0 (by exact @boundg47) (by exact @boundg15) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 24 :=
  by_window ([g44p6, g44p2, g44p4] : List (Rule (edge g44))).get 24 12 0 (by decide) (by decide)

def g37p4 : Rule (edge g37) :=
  labelled_rule g37 g44 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg44) (by exact @boundg15) (by decide) (by decide)

def g71 : Edges 12 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (9,7), (9,10), (9,11)]

theorem boundg71 : Universal (edge g71) 14 :=
  combine_pieces g71 g3 g46 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

def g37p7 : Rule (edge g37) :=
  labelled_rule g37 g71 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 6 (by exact @boundg71) (by exact @boundg2) (by decide) (by decide)

theorem proofr80s1 : Universal (edge g37) 30 :=
  by_window ([g37p2, g37p4, g37p7] : List (Rule (edge g37))).get 30 14 0 (by decide) (by decide)

theorem fixed80s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g83) 7 1 true) 30 :=
  SingleCatalog.placed _ g37 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr80s1) (by decide)

def cell80s0 : ShortWindow.Cell := ⟨80,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 8 false (edge ForkSavingsGroup4.g83) 7
    ForkSavingsGroup4.site080Labels ForkSavingsGroup4.site080Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed80s1)⟩

def g72 : Edges 17 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g73 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g74 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2)]

theorem boundg74 : Universal (edge g74) 9 :=
  LeafCertificates.relabel g74 g3 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg73 : Universal (edge g73) 13 :=
  combine_pieces g73 g74 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg74) (by exact @boundg2) (by decide) (by decide)

def g72p7 : Rule (edge g72) :=
  labelled_rule g72 g4 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg4) (by exact @boundg73) (by decide) (by decide)

def g75 : Edges 13 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (8,7), (8,9), (10,8), (11,10), (12,10)]

def g76 : Edges 9 := [(1,0), (3,0), (4,3), (4,5), (6,4), (7,6), (8,6)]

def g77 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g78 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg78 : Universal (edge g78) 5 :=
  LeafCertificates.relabel g78 g64 ([2, 3, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg64) (by decide)

def g77p5 : Rule (edge g77) :=
  labelled_rule g77 g16 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg16) (by exact @boundg78) (by decide) (by decide)

def g79 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g80 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg80 : Universal (edge g80) 4 :=
  LeafCertificates.relabel g80 g57 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg57) (by decide)

def g79p4 : Rule (edge g79) :=
  labelled_rule g79 g16 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg16) (by exact @boundg80) (by decide) (by decide)

def g81 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

def g82 : Edges 3 := [(1,0)]

theorem boundg82 : Universal (edge g82) 3 :=
  LeafCertificates.relabel g82 g68 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg68) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g61 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg61) (by exact @boundg82) (by decide) (by decide)

def g81p4 : Rule (edge g81) :=
  labelled_rule g81 g8 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg8) (by exact @boundg80) (by decide) (by decide)

def g83 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg83 : Universal (edge g83) 5 :=
  LeafCertificates.relabel g83 g24 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

def g81p5 : Rule (edge g81) :=
  labelled_rule g81 g15 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg15) (by exact @boundg83) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 6 :=
  by_window ([g81p2, g81p4, g81p5] : List (Rule (edge g81))).get 6 0 3 (by decide) (by decide)

def g79p5 : Rule (edge g79) :=
  labelled_rule g79 g15 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg15) (by exact @boundg81) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 8 :=
  by_window ([g79p4, g79p5] : List (Rule (edge g79))).get 8 0 4 (by decide) (by decide)

def g77p1 : Rule (edge g77) :=
  labelled_rule g77 g15 g79 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg15) (by exact @boundg79) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 10 :=
  by_window ([g77p5, g77p1] : List (Rule (edge g77))).get 10 0 5 (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 10 :=
  combine_pieces g76 g77 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg77) (by exact @boundg8) (by decide) (by decide)

def g75p2 : Rule (edge g75) :=
  labelled_rule g75 g10 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg10) (by exact @boundg76) (by decide) (by decide)

def g84 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

theorem boundg84 : Universal (edge g84) 7 :=
  LeafCertificates.relabel g84 g36 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

def g75p1 : Rule (edge g75) :=
  labelled_rule g75 g84 g79 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    7 8 (by exact @boundg84) (by exact @boundg79) (by decide) (by decide)

def g85 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g16 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 10 (by exact @boundg16) (by exact @boundg76) (by decide) (by decide)

def g86 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg86 : Universal (edge g86) 5 :=
  LeafCertificates.relabel g86 g31 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g86 g79 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @boundg86) (by exact @boundg79) (by decide) (by decide)

def g87 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g88 : Edges 8 := [(1,0), (2,1), (2,3), (4,2), (5,0), (6,5), (6,7)]

def g89 : Edges 3 := [(0,1), (2,0)]

theorem boundg89 : Universal (edge g89) 3 :=
  LeafCertificates.relabel g89 g23 ([0, 2, 1]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g89 g80 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg89) (by exact @boundg80) (by decide) (by decide)

def g90 : Edges 6 := [(1,0), (3,0), (4,3), (4,5)]

theorem boundg90 : Universal (edge g90) 6 :=
  LeafCertificates.relabel g90 g63 ([2, 3, 5, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg63) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g8 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg8) (by exact @boundg90) (by decide) (by decide)

def g88p5 : Rule (edge g88) :=
  labelled_rule g88 g13 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg83) (by decide) (by decide)

def g91 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,0)]

theorem boundg91 : Universal (edge g91) 7 :=
  LeafCertificates.relabel g91 g54 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg54) (by decide)

def g88p6 : Rule (edge g88) :=
  labelled_rule g88 g15 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg15) (by exact @boundg91) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 8 :=
  by_window ([g88p1, g88p2, g88p5, g88p6] : List (Rule (edge g88))).get 8 0 4 (by decide) (by decide)

def g87p8 : Rule (edge g87) :=
  labelled_rule g87 g16 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg16) (by exact @boundg88) (by decide) (by decide)

def g87p5 : Rule (edge g87) :=
  labelled_rule g87 g4 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg4) (by exact @boundg83) (by decide) (by decide)

def g87p6 : Rule (edge g87) :=
  labelled_rule g87 g5 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg5) (by exact @boundg91) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 13 :=
  by_window ([g87p8, g87p5, g87p6] : List (Rule (edge g87))).get 13 2 5 (by decide) (by decide)

def g85p4 : Rule (edge g85) :=
  labelled_rule g85 g15 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg15) (by exact @boundg87) (by decide) (by decide)

def g92 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,2)]

theorem boundg92 : Universal (edge g92) 7 :=
  LeafCertificates.relabel g92 g32 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg32) (by decide)

def g85p6 : Rule (edge g85) :=
  labelled_rule g85 g4 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 7 (by exact @boundg4) (by exact @boundg92) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 15 :=
  by_window ([g85p2, g85p1, g85p4, g85p6] : List (Rule (edge g85))).get 15 0 7 (by decide) (by decide)

def g75p4 : Rule (edge g75) :=
  labelled_rule g75 g15 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg15) (by exact @boundg85) (by decide) (by decide)

def g93 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (8,7), (8,9)]

def g93p2 : Rule (edge g93) :=
  labelled_rule g93 g10 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg10) (by exact @boundg90) (by decide) (by decide)

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g84 g80 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 4 (by exact @boundg84) (by exact @boundg80) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 13 :=
  by_window ([g93p2, g93p1] : List (Rule (edge g93))).get 13 3 4 (by decide) (by decide)

def g75p10 : Rule (edge g75) :=
  labelled_rule g75 g16 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1]).get
    2 13 (by exact @boundg16) (by exact @boundg93) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 17 :=
  by_window ([g75p2, g75p1, g75p4, g75p10] : List (Rule (edge g75))).get 17 0 8 (by decide) (by decide)

def g72p8 : Rule (edge g72) :=
  labelled_rule g72 g75 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 3 (by exact @boundg75) (by exact @boundg10) (by decide) (by decide)

theorem targetg72at30 : Universal (edge g72) 30 :=
  by_window ([g72p7, g72p8] : List (Rule (edge g72))).get 30 6 3 (by decide) (by decide)

theorem fixed81s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g108) 7 1 false) 30 :=
  SingleCatalog.placed _ g72 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg72at30) (by decide)

def cell81s0 : ShortWindow.Cell := ⟨81,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 12 true (edge ForkSavingsGroup4.g108) 7
    ForkSavingsGroup4.site081Labels ForkSavingsGroup4.site081Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed81s0)⟩

def g94 : Edges 17 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g95 : Edges 13 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7), (8,3), (8,9), (10,8), (10,11), (10,12)]

def g96 : Edges 12 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8), (9,7), (9,10), (9,11)]

def g97 : Edges 11 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8)]

def g98 : Edges 9 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8)]

def g99 : Edges 6 := [(1,0), (2,3), (2,4), (2,5)]

theorem boundg99 : Universal (edge g99) 6 :=
  LeafCertificates.relabel g99 PortPilot.g39 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g98p2 : Rule (edge g98) :=
  labelled_rule g98 g13 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg13) (by exact @boundg99) (by decide) (by decide)

def g98p3 : Rule (edge g98) :=
  labelled_rule g98 g78 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4]).get
    5 3 (by exact @boundg78) (by exact @boundg10) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 11 :=
  by_window ([g98p2, g98p3] : List (Rule (edge g98))).get 11 2 3 (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 11 :=
  combine_pieces g97 g98 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg98) (by exact @boundg16) (by decide) (by decide)

def g96p9 : Rule (edge g96) :=
  labelled_rule g96 g15 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg15) (by exact @boundg97) (by decide) (by decide)

def g96p2 : Rule (edge g96) :=
  labelled_rule g96 g46 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg46) (by exact @boundg99) (by decide) (by decide)

def g100 : Edges 8 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6)]

def g101 : Edges 7 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6)]

theorem boundg101 : Universal (edge g101) 10 :=
  LeafCertificates.relabel g101 PendantCases.g35 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

theorem boundg100 : Universal (edge g100) 10 :=
  combine_pieces g100 g101 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg101) (by exact @boundg8) (by decide) (by decide)

def g96p7 : Rule (edge g96) :=
  labelled_rule g96 g12 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg12) (by exact @boundg100) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 17 :=
  by_window ([g96p9, g96p2, g96p7] : List (Rule (edge g96))).get 17 0 6 (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 17 :=
  combine_pieces g95 g96 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg96) (by exact @boundg8) (by decide) (by decide)

def g94p2 : Rule (edge g94) :=
  labelled_rule g94 g10 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 17 (by exact @boundg10) (by exact @boundg95) (by decide) (by decide)

def g94p7 : Rule (edge g94) :=
  labelled_rule g94 g46 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg46) (by exact @boundg73) (by decide) (by decide)

def g102 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13)]

def g103 : Edges 14 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13)]

def g104 : Edges 10 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7), (8,3), (8,9)]

theorem boundg104 : Universal (edge g104) 11 :=
  combine_pieces g104 g98 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @boundg98) (by exact @boundg8) (by decide) (by decide)

def g103p2 : Rule (edge g103) :=
  labelled_rule g103 g10 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 11 (by exact @boundg10) (by exact @boundg104) (by decide) (by decide)

def g105 : Edges 13 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g106 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g107 : Edges 8 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7)]

theorem boundg107 : Universal (edge g107) 10 :=
  LeafCertificates.relabel g107 g100 ([0, 1, 7, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg100) (by decide)

def g106p2 : Rule (edge g106) :=
  labelled_rule g106 g10 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg10) (by exact @boundg107) (by decide) (by decide)

def g106p7 : Rule (edge g106) :=
  labelled_rule g106 g15 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg15) (by exact @boundg73) (by decide) (by decide)

def g108 : Edges 6 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g61 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg61) (by exact @boundg10) (by decide) (by decide)

def g109 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg109 : Universal (edge g109) 6 :=
  LeafCertificates.relabel g109 PortBatch.g446 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g108p1 : Rule (edge g108) :=
  labelled_rule g108 g15 g109 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg15) (by exact @boundg109) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 8 :=
  by_window ([g108p2, g108p1] : List (Rule (edge g108))).get 8 0 3 (by decide) (by decide)

def g106p1 : Rule (edge g106) :=
  labelled_rule g106 g84 g108 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 8 (by exact @boundg84) (by exact @boundg108) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 17 :=
  by_window ([g106p2, g106p7, g106p1] : List (Rule (edge g106))).get 17 0 8 (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 17 :=
  combine_pieces g105 g106 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    17 1 (by exact @boundg106) (by exact @boundg8) (by decide) (by decide)

def g103p12 : Rule (edge g103) :=
  labelled_rule g103 g15 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 17 (by exact @boundg15) (by exact @boundg105) (by decide) (by decide)

def g110 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (6,7)]

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g80 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg80) (by exact @boundg10) (by decide) (by decide)

def g110p1 : Rule (edge g110) :=
  labelled_rule g110 g13 g109 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg13) (by exact @boundg109) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 10 :=
  by_window ([g110p2, g110p1] : List (Rule (edge g110))).get 10 2 3 (by decide) (by decide)

def g103p1 : Rule (edge g103) :=
  labelled_rule g103 g84 g110 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    7 10 (by exact @boundg84) (by exact @boundg110) (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 20 :=
  by_window ([g103p2, g103p12, g103p1] : List (Rule (edge g103))).get 20 0 10 (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 20 :=
  combine_pieces g102 g103 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg103) (by exact @boundg16) (by decide) (by decide)

def g94p14 : Rule (edge g94) :=
  labelled_rule g94 g15 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg15) (by exact @boundg102) (by decide) (by decide)

theorem targetg94at30 : Universal (edge g94) 30 :=
  by_window ([g94p2, g94p7, g94p14] : List (Rule (edge g94))).get 30 0 13 (by decide) (by decide)

theorem fixed81s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g108) 7 1 true) 30 :=
  SingleCatalog.placed _ g94 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg94at30) (by decide)

def cell81s1 : ShortWindow.Cell := ⟨81,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 12 true (edge ForkSavingsGroup4.g108) 7
    ForkSavingsGroup4.site081Labels ForkSavingsGroup4.site081Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed81s1)⟩

def g111 : Edges 17 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g112 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

def g113 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg113 : Universal (edge g113) 6 :=
  LeafCertificates.relabel g113 g2 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg2) (by decide)

theorem boundg112 : Universal (edge g112) 13 :=
  combine_pieces g112 g74 g113 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg74) (by exact @boundg113) (by decide) (by decide)

def g111p7 : Rule (edge g111) :=
  labelled_rule g111 g4 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg4) (by exact @boundg112) (by decide) (by decide)

def g114 : Edges 14 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13)]

def g115 : Edges 14 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,12), (8,7), (8,9), (8,10), (8,11), (13,12)]

noncomputable def middle0grade : Fin 14 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g115) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g115) middle0grade 22 10 12 {2}
    [(1,2,false,0), (3,2,false,0), (0,1,false,0), (7,0,true,0), (12,7,true,0), (8,7,false,0), (13,12,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g115) (edge g8) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g116 : Edges 13 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (11,7), (11,12)]

theorem boundg116 : Universal (edge g116) 13 :=
  combine_pieces g116 g93 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9]).get
    13 3 (by exact @boundg93) (by exact @boundg10) (by decide) (by decide)

def g114p8 : Rule (edge g114) :=
  labelled_rule g114 g116 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg116) (by exact @boundg15) (by decide) (by decide)

def g114p7 : Rule (edge g114) :=
  labelled_rule g114 g13 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg13) (by exact @boundg112) (by decide) (by decide)

def g117 : Edges 13 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,7), (11,12)]

def g118 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7)]

theorem boundg118 : Universal (edge g118) 11 :=
  combine_pieces g118 g74 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @boundg74) (by exact @boundg5) (by decide) (by decide)

def g117p7 : Rule (edge g117) :=
  labelled_rule g117 g13 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 11 (by exact @boundg13) (by exact @boundg118) (by decide) (by decide)

def g119 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,1), (5,6)]

def g120 : Edges 4 := [(2,1), (3,1)]

theorem boundg120 : Universal (edge g120) 4 :=
  LeafCertificates.relabel g120 g42 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg42) (by decide)

def g119p1 : Rule (edge g119) :=
  labelled_rule g119 g13 g120 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg13) (by exact @boundg120) (by decide) (by decide)

def g121 : Edges 6 := [(1,0), (1,2), (3,2), (4,1), (4,5)]

def g122 : Edges 3 := [(2,1)]

theorem boundg122 : Universal (edge g122) 3 :=
  LeafCertificates.relabel g122 g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @boundg82) (by decide)

def g121p1 : Rule (edge g121) :=
  labelled_rule g121 g13 g122 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg13) (by exact @boundg122) (by decide) (by decide)

def g123 : Edges 5 := [(1,0), (1,2), (3,1), (3,4)]

theorem boundg123 : Universal (edge g123) 5 :=
  LeafCertificates.relabel g123 PortBatch.g358 ([3, 0, 4, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g121p3 : Rule (edge g121) :=
  labelled_rule g121 g15 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg15) (by exact @boundg123) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 7 :=
  by_window ([g121p1, g121p3] : List (Rule (edge g121))).get 7 0 3 (by decide) (by decide)

def g119p3 : Rule (edge g119) :=
  labelled_rule g119 g15 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg15) (by exact @boundg121) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 9 :=
  by_window ([g119p1, g119p3] : List (Rule (edge g119))).get 9 0 4 (by decide) (by decide)

def g117p1 : Rule (edge g117) :=
  labelled_rule g117 g84 g119 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    7 9 (by exact @boundg84) (by exact @boundg119) (by decide) (by decide)

def g124 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,7), (10,11)]

def g125 : Edges 9 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7)]

theorem boundg125 : Universal (edge g125) 9 :=
  LeafCertificates.relabel g125 PortBatch.g123 ([8, 2, 3, 4, 5, 6, 7, 1, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg123) (by decide)

def g124p7 : Rule (edge g124) :=
  labelled_rule g124 g13 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg13) (by exact @boundg125) (by decide) (by decide)

def g124p1 : Rule (edge g124) :=
  labelled_rule g124 g84 g121 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 7 (by exact @boundg84) (by exact @boundg121) (by decide) (by decide)

def g126 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (6,7), (8,7), (9,6), (9,10)]

def g127 : Edges 8 := [(1,0), (2,1), (2,3), (4,2), (5,2), (7,6)]

theorem boundg127 : Universal (edge g127) 8 :=
  combine_pieces g127 g92 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    7 2 (by exact @boundg92) (by exact @boundg61) (by decide) (by decide)

def g126p6 : Rule (edge g126) :=
  labelled_rule g126 g13 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg13) (by exact @boundg127) (by decide) (by decide)

def g128 : Edges 10 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,0), (6,7), (8,6), (8,9)]

def g129 : Edges 7 := [(1,0), (3,0), (3,4), (5,3), (5,6)]

def g130 : Edges 6 := [(1,0), (2,0), (2,3), (4,2), (4,5)]

theorem boundg130 : Universal (edge g130) 7 :=
  LeafCertificates.relabel g130 g121 ([2, 3, 1, 0, 4, 5]).get false (by decide) (by decide) (by exact @boundg121) (by decide)

theorem boundg129 : Universal (edge g129) 7 :=
  combine_pieces g129 g130 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg130) (by exact @boundg8) (by decide) (by decide)

def g128p2 : Rule (edge g128) :=
  labelled_rule g128 g16 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg16) (by exact @boundg129) (by decide) (by decide)

def g128p1 : Rule (edge g128) :=
  labelled_rule g128 g86 g123 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @boundg86) (by exact @boundg123) (by decide) (by decide)

def g131 : Edges 9 := [(1,0), (2,1), (2,3), (4,2), (5,0), (5,6), (7,5), (7,8)]

def g131p1 : Rule (edge g131) :=
  labelled_rule g131 g89 g123 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg89) (by exact @boundg123) (by decide) (by decide)

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g8 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg8) (by exact @boundg129) (by decide) (by decide)

def g132 : Edges 8 := [(1,0), (2,1), (2,3), (4,2), (5,0), (5,6)]

def g133 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,0), (5,6)]

def g134 : Edges 5 := [(1,0), (3,0), (3,4)]

def g135 : Edges 4 := [(1,0), (2,0), (2,3)]

theorem boundg135 : Universal (edge g135) 4 :=
  LeafCertificates.relabel g135 g52 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg52) (by decide)

theorem boundg134 : Universal (edge g134) 5 :=
  combine_pieces g134 g135 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3]).get
    4 1 (by exact @boundg135) (by exact @boundg8) (by decide) (by decide)

def g133p2 : Rule (edge g133) :=
  labelled_rule g133 g8 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg8) (by exact @boundg134) (by decide) (by decide)

def g136 : Edges 3 := [(1,0), (1,2)]

theorem boundg136 : Universal (edge g136) 4 :=
  LeafCertificates.relabel g136 g12 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

def g133p1 : Rule (edge g133) :=
  labelled_rule g133 g89 g136 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2)]).get
    3 4 (by exact @boundg89) (by exact @boundg136) (by decide) (by decide)

def g137 : Edges 6 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg137 : Universal (edge g137) 6 :=
  LeafCertificates.relabel g137 PortBatch.g231 ([4, 2, 0, 1, 5, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg231) (by decide)

def g133p5 : Rule (edge g133) :=
  labelled_rule g133 g15 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg15) (by exact @boundg137) (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 8 :=
  by_window ([g133p2, g133p1, g133p5] : List (Rule (edge g133))).get 8 0 4 (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 8 :=
  combine_pieces g132 g133 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @boundg133) (by exact @boundg8) (by decide) (by decide)

def g131p7 : Rule (edge g131) :=
  labelled_rule g131 g15 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 8 (by exact @boundg15) (by exact @boundg132) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 10 :=
  by_window ([g131p1, g131p2, g131p7] : List (Rule (edge g131))).get 10 0 5 (by decide) (by decide)

def g128p4 : Rule (edge g128) :=
  labelled_rule g128 g15 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg15) (by exact @boundg131) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 12 :=
  by_window ([g128p2, g128p1, g128p4] : List (Rule (edge g128))).get 12 0 5 (by decide) (by decide)

def g126p8 : Rule (edge g126) :=
  labelled_rule g126 g15 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg15) (by exact @boundg128) (by decide) (by decide)

def g126p1 : Rule (edge g126) :=
  labelled_rule g126 g86 g121 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg86) (by exact @boundg121) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 14 :=
  by_window ([g126p6, g126p8, g126p1] : List (Rule (edge g126))).get 14 0 7 (by decide) (by decide)

def g124p4 : Rule (edge g124) :=
  labelled_rule g124 g15 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg15) (by exact @boundg126) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 16 :=
  by_window ([g124p7, g124p1, g124p4] : List (Rule (edge g124))).get 16 0 7 (by decide) (by decide)

def g117p9 : Rule (edge g117) :=
  labelled_rule g117 g15 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg15) (by exact @boundg124) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 18 :=
  by_window ([g117p7, g117p1, g117p9] : List (Rule (edge g117))).get 18 0 9 (by decide) (by decide)

def g114p9 : Rule (edge g114) :=
  labelled_rule g114 g15 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg15) (by exact @boundg117) (by decide) (by decide)

def g138 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (6,7)]

def g139 : Edges 5 := [(2,1), (3,1), (4,1)]

theorem boundg139 : Universal (edge g139) 6 :=
  LeafCertificates.relabel g139 g109 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg109) (by decide)

def g138p1 : Rule (edge g138) :=
  labelled_rule g138 g13 g139 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg13) (by exact @boundg139) (by decide) (by decide)

def g138p3 : Rule (edge g138) :=
  labelled_rule g138 g15 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg15) (by exact @boundg119) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 12 :=
  by_window ([g138p1, g138p3] : List (Rule (edge g138))).get 12 0 6 (by decide) (by decide)

def g114p1 : Rule (edge g114) :=
  labelled_rule g114 g84 g138 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    7 12 (by exact @boundg84) (by exact @boundg138) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 22 :=
  ScoreSeed.by_scores ([g114p8, g114p7, g114p9, g114p1] : List (Rule (edge g114))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge g114) (E:=edge g115) (by decide) middle0 (by decide))

def g111p14 : Rule (edge g111) :=
  labelled_rule g111 g16 g114 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 22 (by exact @boundg16) (by exact @boundg114) (by decide) (by decide)

theorem targetg111at30 : Universal (edge g111) 30 :=
  by_window ([g111p7, g111p14] : List (Rule (edge g111))).get 30 2 13 (by decide) (by decide)

theorem fixed82s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g122) 7 1 false) 30 :=
  SingleCatalog.placed _ g111 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg111at30) (by decide)

def cell82s0 : ShortWindow.Cell := ⟨82,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g121) 12 true (edge ForkSavingsGroup4.g122) 7
    ForkSavingsGroup4.site082Labels ForkSavingsGroup4.site082Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed82s0)⟩

def g140 : Edges 17 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g141 : Edges 13 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3), (8,9), (10,8), (10,11), (10,12)]

def g142 : Edges 12 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2), (7,8), (9,7), (9,10), (9,11)]

def g143 : Edges 11 := [(1,0), (2,0), (6,2), (6,7), (8,6), (8,9), (8,10)]

def g144 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g145 : Edges 7 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg145 : Universal (edge g145) 7 :=
  combine_pieces g145 g78 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg78) (by exact @boundg16) (by decide) (by decide)

def g144p5 : Rule (edge g144) :=
  labelled_rule g144 g15 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg15) (by exact @boundg145) (by decide) (by decide)

def g146 : Edges 4 := [(1,0), (2,0)]

theorem boundg146 : Universal (edge g146) 4 :=
  LeafCertificates.relabel g146 g120 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @boundg120) (by decide)

def g144p3 : Rule (edge g144) :=
  labelled_rule g144 g12 g146 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg12) (by exact @boundg146) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 11 :=
  by_window ([g144p5, g144p3] : List (Rule (edge g144))).get 11 0 4 (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 11 :=
  combine_pieces g143 g144 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg144) (by exact @boundg10) (by decide) (by decide)

def g142p3 : Rule (edge g142) :=
  labelled_rule g142 g143 g15 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg143) (by exact @boundg15) (by decide) (by decide)

def g147 : Edges 6 := [(1,0), (3,2), (4,2), (5,2)]

theorem boundg147 : Universal (edge g147) 6 :=
  LeafCertificates.relabel g147 g99 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg99) (by decide)

def g142p2 : Rule (edge g142) :=
  labelled_rule g142 g46 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg46) (by exact @boundg147) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 17 :=
  by_window ([g142p3, g142p2] : List (Rule (edge g142))).get 17 7 0 (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 17 :=
  combine_pieces g141 g142 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg142) (by exact @boundg8) (by decide) (by decide)

def g140p2 : Rule (edge g140) :=
  labelled_rule g140 g10 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 17 (by exact @boundg10) (by exact @boundg141) (by decide) (by decide)

def g140p7 : Rule (edge g140) :=
  labelled_rule g140 g46 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg46) (by exact @boundg112) (by decide) (by decide)

def g148 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13)]

theorem boundg148 : Universal (edge g148) 22 :=
  combine_pieces g148 g114 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    22 2 (by exact @boundg114) (by exact @boundg16) (by decide) (by decide)

def g140p14 : Rule (edge g140) :=
  labelled_rule g140 g15 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg15) (by exact @boundg148) (by decide) (by decide)

theorem targetg140at30 : Universal (edge g140) 30 :=
  by_window ([g140p2, g140p7, g140p14] : List (Rule (edge g140))).get 30 0 13 (by decide) (by decide)

theorem fixed82s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g122) 7 1 true) 30 :=
  SingleCatalog.placed _ g140 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg140at30) (by decide)

def cell82s1 : ShortWindow.Cell := ⟨82,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g121) 12 true (edge ForkSavingsGroup4.g122) 7
    ForkSavingsGroup4.site082Labels ForkSavingsGroup4.site082Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed82s1)⟩

def g149 : Edges 17 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g150 : Edges 12 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (9,7), (10,9), (11,9)]

def g151 : Edges 7 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6)]

theorem boundg151 : Universal (edge g151) 10 :=
  LeafCertificates.relabel g151 PortBatch.g298 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem boundg150 : Universal (edge g150) 13 :=
  combine_pieces g150 g151 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 6 (by exact @boundg151) (by exact @boundg4) (by decide) (by decide)

def g149p7 : Rule (edge g149) :=
  labelled_rule g149 g150 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 6 (by exact @boundg150) (by exact @boundg2) (by decide) (by decide)

def g152 : Edges 16 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (11,7), (11,12), (13,11), (14,13), (15,13)]

def g152p7 : Rule (edge g152) :=
  labelled_rule g152 g150 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 4 (by exact @boundg150) (by exact @boundg12) (by decide) (by decide)

def g153 : Edges 13 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9), (10,8), (11,10), (12,10)]

def g153p7 : Rule (edge g153) :=
  labelled_rule g153 g150 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg150) (by exact @boundg15) (by decide) (by decide)

def g154 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g155 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g154p4 : Rule (edge g154) :=
  labelled_rule g154 g16 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg16) (by exact @boundg52) (by decide) (by decide)

def g156 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (5,4)]

def g157 : Edges 3 := [(0,1)]

theorem boundg157 : Universal (edge g157) 3 :=
  LeafCertificates.relabel g157 g122 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg122) (by decide)

def g156p2 : Rule (edge g156) :=
  labelled_rule g156 g61 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg61) (by exact @boundg157) (by decide) (by decide)

def g156p4 : Rule (edge g156) :=
  labelled_rule g156 g8 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg8) (by exact @boundg52) (by decide) (by decide)

def g158 : Edges 5 := [(0,1), (2,1), (2,3), (4,2)]

theorem boundg158 : Universal (edge g158) 5 :=
  LeafCertificates.relabel g158 PortBatch.g314 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g156p5 : Rule (edge g156) :=
  labelled_rule g156 g15 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg15) (by exact @boundg158) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 6 :=
  by_window ([g156p2, g156p4, g156p5] : List (Rule (edge g156))).get 6 0 3 (by decide) (by decide)

def g154p5 : Rule (edge g154) :=
  labelled_rule g154 g15 g156 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg15) (by exact @boundg156) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 8 :=
  by_window ([g154p4, g154p5] : List (Rule (edge g154))).get 8 0 4 (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 8 :=
  LeafCertificates.relabel g155 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g153p1 : Rule (edge g153) :=
  labelled_rule g153 g154 g155 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 8 (by exact @boundg154) (by exact @boundg155) (by decide) (by decide)

def g159 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g160 : Edges 4 := []

def g161 : Edges 7 := [(0,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg161 : Universal (edge g161) 7 :=
  LeafCertificates.relabel g161 PortBatch.g257 ([5, 6, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

def g159p2 : Rule (edge g159) :=
  labelled_rule g159 g161 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg161) (by exact @boundg15) (by decide) (by decide)

def g159p3 : Rule (edge g159) :=
  labelled_rule g159 g5 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg5) (by exact @boundg42) (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 11 :=
  by_window ([g159p2, g159p3] : List (Rule (edge g159))).get 11 4 0 (by decide) (by decide)

theorem boundg160 : Universal (edge g160) 4 :=
  LeafCertificates.relabel g160 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g153p2 : Rule (edge g153) :=
  labelled_rule g153 g159 g160 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg159) (by exact @boundg160) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 19 :=
  by_window ([g153p7, g153p1, g153p2] : List (Rule (edge g153))).get 19 8 0 (by decide) (by decide)

def g152p8 : Rule (edge g152) :=
  labelled_rule g152 g153 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 2 (by exact @boundg153) (by exact @boundg16) (by decide) (by decide)

def g162 : Edges 15 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (10,7), (10,11), (12,10), (13,12), (14,12)]

def g162p7 : Rule (edge g162) :=
  labelled_rule g162 g150 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 2 (by exact @boundg150) (by exact @boundg13) (by decide) (by decide)

def g163 : Edges 9 := [(0,1), (1,2), (2,3), (4,1), (4,5), (6,4), (7,6), (8,6)]

def g164 : Edges 6 := [(1,2), (3,1), (4,3), (5,3)]

theorem boundg164 : Universal (edge g164) 6 :=
  LeafCertificates.relabel g164 PortBatch.g306 ([5, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g163p1 : Rule (edge g163) :=
  labelled_rule g163 g164 g13 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 2 (by exact @boundg164) (by exact @boundg13) (by decide) (by decide)

def g165 : Edges 5 := [(0,1), (1,2), (2,3)]

theorem boundg165 : Universal (edge g165) 5 :=
  LeafCertificates.relabel g165 PortPilot.g32 ([4, 0, 1, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg32) (by decide)

def g163p4 : Rule (edge g163) :=
  labelled_rule g163 g5 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg165) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 11 :=
  by_window ([g163p1, g163p4] : List (Rule (edge g163))).get 11 4 2 (by decide) (by decide)

def g162p1 : Rule (edge g162) :=
  labelled_rule g162 g163 g155 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 8 (by exact @boundg163) (by exact @boundg155) (by decide) (by decide)

def g166 : Edges 14 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (9,7), (9,10), (11,9), (12,11), (13,11)]

def g166p7 : Rule (edge g166) :=
  labelled_rule g166 g150 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg150) (by exact @boundg8) (by decide) (by decide)

def g167 : Edges 8 := [(0,1), (1,2), (3,1), (3,4), (5,3), (6,5), (7,5)]

def g168 : Edges 5 := [(0,1), (1,2), (3,1), (3,4)]

theorem boundg168 : Universal (edge g168) 5 :=
  LeafCertificates.relabel g168 g158 ([3, 2, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg158) (by decide)

def g167p5 : Rule (edge g167) :=
  labelled_rule g167 g16 g168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg16) (by exact @boundg168) (by decide) (by decide)

def g169 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg169 : Universal (edge g169) 8 :=
  LeafCertificates.relabel g169 g79 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg79) (by decide)

def g167p0 : Rule (edge g167) :=
  labelled_rule g167 g15 g169 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg15) (by exact @boundg169) (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 10 :=
  by_window ([g167p5, g167p0] : List (Rule (edge g167))).get 10 0 5 (by decide) (by decide)

def g166p1 : Rule (edge g166) :=
  labelled_rule g166 g167 g155 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 8 (by exact @boundg167) (by exact @boundg155) (by decide) (by decide)

def g170 : Edges 9 := [(0,1), (0,2), (2,3), (4,2), (4,5), (6,4), (7,6), (8,6)]

def g171 : Edges 8 := [(1,2), (3,1), (3,4), (5,3), (6,5), (7,5)]

theorem boundg171 : Universal (edge g171) 8 :=
  combine_pieces g171 g169 g8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg169) (by exact @boundg8) (by decide) (by decide)

def g170p0 : Rule (edge g170) :=
  labelled_rule g170 g15 g171 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg15) (by exact @boundg171) (by decide) (by decide)

def g172 : Edges 5 := [(0,1), (0,2), (2,3)]

theorem boundg172 : Universal (edge g172) 5 :=
  LeafCertificates.relabel g172 PortBatch.g518 ([1, 2, 0, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g170p4 : Rule (edge g170) :=
  labelled_rule g170 g5 g172 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg172) (by decide) (by decide)

theorem boundg170 : Universal (edge g170) 12 :=
  by_window ([g170p0, g170p4] : List (Rule (edge g170))).get 12 0 5 (by decide) (by decide)

def g166p2 : Rule (edge g166) :=
  labelled_rule g166 g170 g160 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg170) (by exact @boundg160) (by decide) (by decide)

def g166p8 : Rule (edge g166) :=
  labelled_rule g166 g153 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg153) (by exact @boundg15) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 20 :=
  by_window ([g166p7, g166p1, g166p2, g166p8] : List (Rule (edge g166))).get 20 10 0 (by decide) (by decide)

def g162p9 : Rule (edge g162) :=
  labelled_rule g162 g166 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg166) (by exact @boundg15) (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 22 :=
  by_window ([g162p7, g162p1, g162p9] : List (Rule (edge g162))).get 22 11 0 (by decide) (by decide)

def g152p9 : Rule (edge g152) :=
  labelled_rule g152 g162 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg162) (by exact @boundg15) (by decide) (by decide)

def g173 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (5,1), (5,6), (7,5), (8,7), (9,7)]

def g173p1 : Rule (edge g173) :=
  labelled_rule g173 g164 g12 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg164) (by exact @boundg12) (by decide) (by decide)

def g174 : Edges 6 := [(0,1), (1,2), (2,3), (2,4)]

theorem boundg174 : Universal (edge g174) 6 :=
  LeafCertificates.relabel g174 g164 ([2, 1, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg164) (by decide)

def g173p5 : Rule (edge g173) :=
  labelled_rule g173 g5 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg5) (by exact @boundg174) (by decide) (by decide)

def g175 : Edges 7 := [(0,1), (1,2), (2,3), (2,4), (5,1), (5,6)]

theorem boundg175 : Universal (edge g175) 8 :=
  LeafCertificates.relabel g175 g154 ([3, 2, 4, 5, 6, 1, 0]).get true (by decide) (by decide) (by exact @boundg154) (by decide)

def g173p7 : Rule (edge g173) :=
  labelled_rule g173 g16 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg16) (by exact @boundg175) (by decide) (by decide)

theorem boundg173 : Universal (edge g173) 12 :=
  by_window ([g173p1, g173p5, g173p7] : List (Rule (edge g173))).get 12 2 4 (by decide) (by decide)

def g152p1 : Rule (edge g152) :=
  labelled_rule g152 g173 g155 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 8 (by exact @boundg173) (by exact @boundg155) (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 24 :=
  by_window ([g152p7, g152p8, g152p9, g152p1] : List (Rule (edge g152))).get 24 12 0 (by decide) (by decide)

def g149p9 : Rule (edge g149) :=
  labelled_rule g149 g152 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg152) (by exact @boundg15) (by decide) (by decide)

theorem proofr83s0 : Universal (edge g149) 30 :=
  by_window ([g149p7, g149p9] : List (Rule (edge g149))).get 30 13 0 (by decide) (by decide)

theorem fixed83s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g137) 7 1 false) 30 :=
  SingleCatalog.placed _ g149 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr83s0) (by decide)

def cell83s1 : ShortWindow.Cell := ⟨83,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 8 false (edge ForkSavingsGroup4.g137) 7
    ForkSavingsGroup4.site083Labels ForkSavingsGroup4.site083Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed83s0)⟩

def g176 : Edges 17 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g177 : Edges 12 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (9,7), (9,10), (9,11)]

theorem boundg177 : Universal (edge g177) 14 :=
  combine_pieces g177 g151 g46 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 7 (by exact @boundg151) (by exact @boundg46) (by decide) (by decide)

def g176p7 : Rule (edge g176) :=
  labelled_rule g176 g177 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 6 (by exact @boundg177) (by exact @boundg2) (by decide) (by decide)

def g178 : Edges 16 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (14,15)]

def g179 : Edges 11 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (9,7), (9,10)]

def g180 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg180 : Universal (edge g180) 4 :=
  LeafCertificates.relabel g180 g80 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg80) (by decide)

theorem boundg179 : Universal (edge g179) 11 :=
  combine_pieces g179 g151 g180 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg151) (by exact @boundg180) (by decide) (by decide)

def g178p7 : Rule (edge g178) :=
  labelled_rule g178 g179 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 6 (by exact @boundg179) (by exact @boundg2) (by decide) (by decide)

def g181 : Edges 12 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9), (10,8), (10,11)]

def g181p7 : Rule (edge g181) :=
  labelled_rule g181 g179 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg179) (by exact @boundg15) (by decide) (by decide)

def g182 : Edges 7 := [(0,1), (0,2), (3,2), (3,4), (5,3), (5,6)]

def g183 : Edges 6 := [(2,1), (2,3), (4,2), (4,5)]

theorem boundg183 : Universal (edge g183) 6 :=
  LeafCertificates.relabel g183 PendantCorners61.g89 ([3, 4, 0, 5, 1, 2]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg89) (by decide)

def g182p0 : Rule (edge g182) :=
  labelled_rule g182 g15 g183 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg15) (by exact @boundg183) (by decide) (by decide)

def g182p3 : Rule (edge g182) :=
  labelled_rule g182 g13 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg13) (by exact @boundg42) (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 8 :=
  by_window ([g182p0, g182p3] : List (Rule (edge g182))).get 8 0 4 (by decide) (by decide)

def g181p2 : Rule (edge g181) :=
  labelled_rule g181 g182 g160 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg182) (by exact @boundg160) (by decide) (by decide)

theorem boundg181 : Universal (edge g181) 16 :=
  by_window ([g181p7, g181p2] : List (Rule (edge g181))).get 16 8 0 (by decide) (by decide)

def g178p8 : Rule (edge g178) :=
  labelled_rule g178 g181 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg181) (by exact @boundg10) (by decide) (by decide)

def g184 : Edges 15 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (11,7), (11,12), (13,11), (13,14)]

def g184p7 : Rule (edge g184) :=
  labelled_rule g184 g179 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 4 (by exact @boundg179) (by exact @boundg12) (by decide) (by decide)

def g185 : Edges 14 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (6,7), (7,8), (7,9), (10,6), (10,11), (12,10), (12,13)]

def g186 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,7), (8,6), (8,9)]

theorem boundg186 : Universal (edge g186) 10 :=
  combine_pieces g186 g33 g180 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg33) (by exact @boundg180) (by decide) (by decide)

def g185p6 : Rule (edge g185) :=
  labelled_rule g185 g186 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 4 (by exact @boundg186) (by exact @boundg12) (by decide) (by decide)

def g187 : Edges 13 := [(0,1), (0,5), (1,2), (2,3), (2,4), (5,6), (6,7), (6,8), (9,5), (9,10), (11,9), (11,12)]

def g188 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (5,6), (7,5), (7,8)]

theorem boundg188 : Universal (edge g188) 9 :=
  combine_pieces g188 g22 g180 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg22) (by exact @boundg180) (by decide) (by decide)

def g187p5 : Rule (edge g187) :=
  labelled_rule g187 g188 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg188) (by exact @boundg12) (by decide) (by decide)

def g189 : Edges 10 := [(0,1), (0,2), (2,3), (3,4), (3,5), (6,2), (6,7), (8,6), (8,9)]

def g190 : Edges 6 := [(0,1), (2,3), (4,2), (4,5)]

theorem boundg190 : Universal (edge g190) 6 :=
  LeafCertificates.relabel g190 g62 ([5, 4, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg62) (by decide)

def g189p2 : Rule (edge g189) :=
  labelled_rule g189 g190 g12 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg190) (by exact @boundg12) (by decide) (by decide)

def g191 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (5,1), (5,6), (7,5), (7,8)]

def g191p5 : Rule (edge g191) :=
  labelled_rule g191 g13 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg13) (by exact @boundg174) (by decide) (by decide)

def g192 : Edges 5 := [(1,2), (3,1), (3,4)]

theorem boundg192 : Universal (edge g192) 5 :=
  LeafCertificates.relabel g192 g172 ([4, 2, 3, 0, 1]).get false (by decide) (by decide) (by exact @boundg172) (by decide)

def g191p1 : Rule (edge g191) :=
  labelled_rule g191 g192 g12 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg192) (by exact @boundg12) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 11 :=
  by_window ([g191p5, g191p1] : List (Rule (edge g191))).get 11 2 4 (by decide) (by decide)

def g189p1 : Rule (edge g189) :=
  labelled_rule g189 g191 g15 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg191) (by exact @boundg15) (by decide) (by decide)

def g189p3 : Rule (edge g189) :=
  labelled_rule g189 g182 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg182) (by exact @boundg16) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 13 :=
  by_window ([g189p2, g189p1, g189p3] : List (Rule (edge g189))).get 13 6 0 (by decide) (by decide)

def g187p2 : Rule (edge g187) :=
  labelled_rule g187 g189 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg189) (by exact @boundg16) (by decide) (by decide)

def g193 : Edges 12 := [(0,1), (0,4), (1,2), (2,3), (4,5), (5,6), (5,7), (8,4), (8,9), (10,8), (10,11)]

def g194 : Edges 8 := [(0,1), (1,2), (2,3), (4,5), (6,4), (6,7)]

theorem boundg194 : Universal (edge g194) 8 :=
  combine_pieces g194 g28 g180 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg28) (by exact @boundg180) (by decide) (by decide)

def g193p4 : Rule (edge g193) :=
  labelled_rule g193 g194 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 4 (by exact @boundg194) (by exact @boundg12) (by decide) (by decide)

def g193p1 : Rule (edge g193) :=
  labelled_rule g193 g191 g13 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 2 (by exact @boundg191) (by exact @boundg13) (by decide) (by decide)

def g195 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (4,5), (4,6), (7,3), (7,8), (9,7), (9,10)]

def g196 : Edges 7 := [(0,1), (1,2), (3,4), (5,3), (5,6)]

def g197 : Edges 3 := [(0,1), (1,2)]

theorem boundg197 : Universal (edge g197) 3 :=
  LeafCertificates.relabel g197 g89 ([2, 0, 1]).get false (by decide) (by decide) (by exact @boundg89) (by decide)

theorem boundg196 : Universal (edge g196) 7 :=
  combine_pieces g196 g197 g180 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    3 4 (by exact @boundg197) (by exact @boundg180) (by decide) (by decide)

def g195p3 : Rule (edge g195) :=
  labelled_rule g195 g196 g12 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @boundg196) (by exact @boundg12) (by decide) (by decide)

def g195p1 : Rule (edge g195) :=
  labelled_rule g195 g191 g8 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @boundg191) (by exact @boundg8) (by decide) (by decide)

def g195p2 : Rule (edge g195) :=
  labelled_rule g195 g189 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg189) (by exact @boundg15) (by decide) (by decide)

def g198 : Edges 8 := [(0,1), (0,3), (1,2), (4,3), (4,5), (6,4), (6,7)]

def g199 : Edges 7 := [(0,1), (3,2), (3,4), (5,3), (5,6)]

theorem boundg199 : Universal (edge g199) 7 :=
  combine_pieces g199 g13 g123 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    2 5 (by exact @boundg13) (by exact @boundg123) (by decide) (by decide)

def g198p0 : Rule (edge g198) :=
  labelled_rule g198 g15 g199 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg15) (by exact @boundg199) (by decide) (by decide)

def g200 : Edges 5 := [(0,1), (0,3), (1,2)]

theorem boundg200 : Universal (edge g200) 5 :=
  LeafCertificates.relabel g200 g192 ([3, 1, 2, 4, 0]).get false (by decide) (by decide) (by exact @boundg192) (by decide)

def g198p4 : Rule (edge g198) :=
  labelled_rule g198 g13 g200 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg200) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 10 :=
  by_window ([g198p0, g198p4] : List (Rule (edge g198))).get 10 0 5 (by decide) (by decide)

def g195p4 : Rule (edge g195) :=
  labelled_rule g195 g198 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg198) (by exact @boundg16) (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 14 :=
  by_window ([g195p3, g195p1, g195p2, g195p4] : List (Rule (edge g195))).get 14 7 0 (by decide) (by decide)

def g193p3 : Rule (edge g193) :=
  labelled_rule g193 g195 g15 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg195) (by exact @boundg15) (by decide) (by decide)

theorem boundg193 : Universal (edge g193) 16 :=
  by_window ([g193p4, g193p1, g193p3] : List (Rule (edge g193))).get 16 8 0 (by decide) (by decide)

def g187p3 : Rule (edge g187) :=
  labelled_rule g187 g193 g15 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg193) (by exact @boundg15) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 18 :=
  by_window ([g187p5, g187p2, g187p3] : List (Rule (edge g187))).get 18 9 0 (by decide) (by decide)

def g185p3 : Rule (edge g185) :=
  labelled_rule g185 g187 g15 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg187) (by exact @boundg15) (by decide) (by decide)

def g201 : Edges 11 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (9,7), (9,10)]

def g201p6 : Rule (edge g201) :=
  labelled_rule g201 g186 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg186) (by exact @boundg15) (by decide) (by decide)

def g201p2 : Rule (edge g201) :=
  labelled_rule g201 g182 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg182) (by exact @boundg10) (by decide) (by decide)

def g202 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (4,5)]

theorem boundg202 : Universal (edge g202) 7 :=
  LeafCertificates.relabel g202 g130 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg130) (by decide)

def g201p1 : Rule (edge g201) :=
  labelled_rule g201 g202 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 6 (by exact @boundg202) (by exact @boundg2) (by decide) (by decide)

theorem boundg201 : Universal (edge g201) 14 :=
  by_window ([g201p6, g201p2, g201p1] : List (Rule (edge g201))).get 14 7 0 (by decide) (by decide)

def g185p7 : Rule (edge g185) :=
  labelled_rule g185 g201 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg201) (by exact @boundg16) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 20 :=
  by_window ([g185p6, g185p3, g185p7] : List (Rule (edge g185))).get 20 10 0 (by decide) (by decide)

def g184p3 : Rule (edge g184) :=
  labelled_rule g184 g185 g15 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg185) (by exact @boundg15) (by decide) (by decide)

def g184p8 : Rule (edge g184) :=
  labelled_rule g184 g181 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg181) (by exact @boundg16) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 22 :=
  by_window ([g184p7, g184p3, g184p8] : List (Rule (edge g184))).get 22 11 0 (by decide) (by decide)

def g178p9 : Rule (edge g178) :=
  labelled_rule g178 g184 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg184) (by exact @boundg15) (by decide) (by decide)

theorem boundg178 : Universal (edge g178) 25 :=
  by_window ([g178p7, g178p8, g178p9] : List (Rule (edge g178))).get 25 11 0 (by decide) (by decide)

def g176p15 : Rule (edge g176) :=
  labelled_rule g176 g178 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr (.inr ()), .inl 15]).get
    25 0 (by exact @boundg178) (by exact @boundg15) (by decide) (by decide)

def g176p2 : Rule (edge g176) :=
  labelled_rule g176 g39 g160 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 4 (by exact @boundg39) (by exact @boundg160) (by decide) (by decide)

theorem proofr83s1 : Universal (edge g176) 30 :=
  by_window ([g176p7, g176p15, g176p2] : List (Rule (edge g176))).get 30 14 0 (by decide) (by decide)

theorem fixed83s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g137) 7 1 true) 30 :=
  SingleCatalog.placed _ g176 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr83s1) (by decide)

def cell83s0 : ShortWindow.Cell := ⟨83,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 8 false (edge ForkSavingsGroup4.g137) 7
    ForkSavingsGroup4.site083Labels ForkSavingsGroup4.site083Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed83s1)⟩

def g203 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g204 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g205 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2)]

theorem boundg205 : Universal (edge g205) 10 :=
  LeafCertificates.relabel g205 g151 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg151) (by decide)

theorem boundg204 : Universal (edge g204) 13 :=
  combine_pieces g204 g205 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg205) (by exact @boundg2) (by decide) (by decide)

def g203p7 : Rule (edge g203) :=
  labelled_rule g203 g4 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg4) (by exact @boundg204) (by decide) (by decide)

def g206 : Edges 14 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13)]

def g206p2 : Rule (edge g206) :=
  labelled_rule g206 g160 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 11 (by exact @boundg160) (by exact @boundg98) (by decide) (by decide)

def g206p7 : Rule (edge g206) :=
  labelled_rule g206 g13 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg13) (by exact @boundg204) (by decide) (by decide)

def g207 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g208 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g208p7 : Rule (edge g208) :=
  labelled_rule g208 g15 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg15) (by exact @boundg204) (by decide) (by decide)

def g208p2 : Rule (edge g208) :=
  labelled_rule g208 g160 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg160) (by exact @boundg101) (by decide) (by decide)

def g209 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg209 : Universal (edge g209) 8 :=
  LeafCertificates.relabel g209 g155 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg155) (by decide)

def g208p1 : Rule (edge g208) :=
  labelled_rule g208 g209 g108 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 8 (by exact @boundg209) (by exact @boundg108) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 18 :=
  by_window ([g208p7, g208p2, g208p1] : List (Rule (edge g208))).get 18 0 8 (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 18 :=
  combine_pieces g207 g208 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @boundg208) (by exact @boundg8) (by decide) (by decide)

def g206p12 : Rule (edge g206) :=
  labelled_rule g206 g15 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 18 (by exact @boundg15) (by exact @boundg207) (by decide) (by decide)

def g206p1 : Rule (edge g206) :=
  labelled_rule g206 g209 g110 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    8 10 (by exact @boundg209) (by exact @boundg110) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 20 :=
  by_window ([g206p2, g206p7, g206p12, g206p1] : List (Rule (edge g206))).get 20 0 10 (by decide) (by decide)

def g203p14 : Rule (edge g203) :=
  labelled_rule g203 g16 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg16) (by exact @boundg206) (by decide) (by decide)

theorem targetg203at30 : Universal (edge g203) 30 :=
  by_window ([g203p7, g203p14] : List (Rule (edge g203))).get 30 2 13 (by decide) (by decide)

theorem fixed84s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g143) 7 1 false) 30 :=
  SingleCatalog.placed _ g203 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg203at30) (by decide)

def cell84s0 : ShortWindow.Cell := ⟨84,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 12 true (edge ForkSavingsGroup4.g143) 7
    ForkSavingsGroup4.site084Labels ForkSavingsGroup4.site084Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed84s0)⟩

def g210 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g210p7 : Rule (edge g210) :=
  labelled_rule g210 g46 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg46) (by exact @boundg204) (by decide) (by decide)

def g211 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13)]

theorem boundg211 : Universal (edge g211) 20 :=
  combine_pieces g211 g206 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg206) (by exact @boundg16) (by decide) (by decide)

def g210p14 : Rule (edge g210) :=
  labelled_rule g210 g15 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg15) (by exact @boundg211) (by decide) (by decide)

theorem targetg210at30 : Universal (edge g210) 30 :=
  by_window ([g210p7, g210p14] : List (Rule (edge g210))).get 30 0 13 (by decide) (by decide)

theorem fixed84s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g143) 7 1 true) 30 :=
  SingleCatalog.placed _ g210 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg210at30) (by decide)

def cell84s1 : ShortWindow.Cell := ⟨84,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 12 true (edge ForkSavingsGroup4.g143) 7
    ForkSavingsGroup4.site084Labels ForkSavingsGroup4.site084Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed84s1)⟩

def g212 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g213 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg213 : Universal (edge g213) 13 :=
  combine_pieces g213 g205 g113 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg205) (by exact @boundg113) (by decide) (by decide)

def g212p7 : Rule (edge g212) :=
  labelled_rule g212 g4 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg4) (by exact @boundg213) (by decide) (by decide)

def g214 : Edges 14 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13)]

def g214p7 : Rule (edge g214) :=
  labelled_rule g214 g13 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg13) (by exact @boundg213) (by decide) (by decide)

def g215 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,6), (11,12)]

def g216 : Edges 13 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (6,11), (7,6), (7,8), (7,9), (7,10), (12,11)]

noncomputable def middle1grade : Fin 13 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g216) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g216) middle1grade 22 10 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (11,6,true,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g216) (edge g8) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g217 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (10,6), (10,11)]

def g218 : Edges 9 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8)]

def g218p2 : Rule (edge g218) :=
  labelled_rule g218 g10 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg10) (by exact @boundg78) (by decide) (by decide)

def g218p1 : Rule (edge g218) :=
  labelled_rule g218 g113 g80 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @boundg113) (by exact @boundg80) (by decide) (by decide)

def g219 : Edges 6 := [(1,0), (2,1), (3,2), (4,2), (5,2)]

theorem boundg219 : Universal (edge g219) 8 :=
  LeafCertificates.relabel g219 g33 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg33) (by decide)

def g218p6 : Rule (edge g218) :=
  labelled_rule g218 g13 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg13) (by exact @boundg219) (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 11 :=
  by_window ([g218p2, g218p1, g218p6] : List (Rule (edge g218))).get 11 2 4 (by decide) (by decide)

theorem boundg217 : Universal (edge g217) 12 :=
  combine_pieces g217 g218 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    11 3 (by exact @boundg218) (by exact @boundg10) (by decide) (by decide)

def g215p7 : Rule (edge g215) :=
  labelled_rule g215 g217 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg217) (by exact @boundg15) (by decide) (by decide)

def g220 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6)]

theorem boundg220 : Universal (edge g220) 12 :=
  combine_pieces g220 g219 g113 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg219) (by exact @boundg113) (by decide) (by decide)

def g215p6 : Rule (edge g215) :=
  labelled_rule g215 g13 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 12 (by exact @boundg13) (by exact @boundg220) (by decide) (by decide)

def g221 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,6), (10,5), (10,11)]

def g222 : Edges 9 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,5), (8,5)]

def g223 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg223 : Universal (edge g223) 6 :=
  LeafCertificates.relabel g223 g22 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg22) (by decide)

theorem boundg222 : Universal (edge g222) 10 :=
  combine_pieces g222 g113 g223 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg113) (by exact @boundg223) (by decide) (by decide)

def g221p5 : Rule (edge g221) :=
  labelled_rule g221 g13 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 10 (by exact @boundg13) (by exact @boundg222) (by decide) (by decide)

def g224 : Edges 11 := [(1,0), (2,1), (3,2), (4,0), (4,5), (6,5), (7,5), (8,5), (9,4), (9,10)]

def g225 : Edges 8 := [(1,0), (2,1), (3,2), (5,4), (6,4), (7,4)]

theorem boundg225 : Universal (edge g225) 8 :=
  LeafCertificates.relabel g225 PortPilot.g56 ([7, 0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortPilot.boundg56) (by decide)

def g224p4 : Rule (edge g224) :=
  labelled_rule g224 g13 g225 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg13) (by exact @boundg225) (by decide) (by decide)

def g226 : Edges 10 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3), (8,9)]

def g227 : Edges 7 := [(1,0), (2,1), (4,3), (5,3), (6,3)]

theorem boundg227 : Universal (edge g227) 7 :=
  LeafCertificates.relabel g227 PortPilot.g53 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg53) (by decide)

def g226p3 : Rule (edge g226) :=
  labelled_rule g226 g13 g227 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg13) (by exact @boundg227) (by decide) (by decide)

def g228 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,3), (7,8)]

def g229 : Edges 6 := [(1,0), (2,1), (4,3), (5,3)]

theorem boundg229 : Universal (edge g229) 6 :=
  LeafCertificates.relabel g229 PortBatch.g105 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

def g228p3 : Rule (edge g228) :=
  labelled_rule g228 g13 g229 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg13) (by exact @boundg229) (by decide) (by decide)

def g230 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,3), (6,7)]

def g231 : Edges 5 := [(1,0), (2,1), (4,3)]

theorem boundg231 : Universal (edge g231) 5 :=
  LeafCertificates.relabel g231 PortPilot.g21 ([2, 1, 3, 0, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g230p3 : Rule (edge g230) :=
  labelled_rule g230 g13 g231 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg231) (by decide) (by decide)

def g232 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (5,3), (5,6)]

def g232p1 : Rule (edge g232) :=
  labelled_rule g232 g8 g123 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg8) (by exact @boundg123) (by decide) (by decide)

def g232p2 : Rule (edge g232) :=
  labelled_rule g232 g15 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg15) (by exact @boundg130) (by decide) (by decide)

def g233 : Edges 4 := [(1,0), (2,1)]

theorem boundg233 : Universal (edge g233) 4 :=
  LeafCertificates.relabel g233 PortBatch.g312 ([2, 0, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

def g232p3 : Rule (edge g232) :=
  labelled_rule g232 g13 g233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg13) (by exact @boundg233) (by decide) (by decide)

theorem boundg232 : Universal (edge g232) 8 :=
  by_window ([g232p1, g232p2, g232p3] : List (Rule (edge g232))).get 8 0 4 (by decide) (by decide)

def g230p5 : Rule (edge g230) :=
  labelled_rule g230 g15 g232 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg15) (by exact @boundg232) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 10 :=
  by_window ([g230p3, g230p5] : List (Rule (edge g230))).get 10 0 5 (by decide) (by decide)

def g228p5 : Rule (edge g228) :=
  labelled_rule g228 g15 g230 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg15) (by exact @boundg230) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 12 :=
  by_window ([g228p3, g228p5] : List (Rule (edge g228))).get 12 0 6 (by decide) (by decide)

def g226p5 : Rule (edge g226) :=
  labelled_rule g226 g15 g228 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg15) (by exact @boundg228) (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 14 :=
  by_window ([g226p3, g226p5] : List (Rule (edge g226))).get 14 0 7 (by decide) (by decide)

def g224p3 : Rule (edge g224) :=
  labelled_rule g224 g15 g226 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg15) (by exact @boundg226) (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 16 :=
  by_window ([g224p4, g224p3] : List (Rule (edge g224))).get 16 0 8 (by decide) (by decide)

def g221p3 : Rule (edge g221) :=
  labelled_rule g221 g15 g224 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg15) (by exact @boundg224) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 20 :=
  by_window ([g221p5, g221p3] : List (Rule (edge g221))).get 20 0 10 (by decide) (by decide)

def g215p3 : Rule (edge g215) :=
  labelled_rule g215 g15 g221 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 20 (by exact @boundg15) (by exact @boundg221) (by decide) (by decide)

theorem boundg215 : Universal (edge g215) 22 :=
  ScoreSeed.by_scores ([g215p7, g215p6, g215p3] : List (Rule (edge g215))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge g215) (E:=edge g216) (by decide) middle1 (by decide))

def g214p3 : Rule (edge g214) :=
  labelled_rule g214 g15 g215 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 22 (by exact @boundg15) (by exact @boundg215) (by decide) (by decide)

def g214p1 : Rule (edge g214) :=
  labelled_rule g214 g209 g138 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    8 12 (by exact @boundg209) (by exact @boundg138) (by decide) (by decide)

theorem boundg214 : Universal (edge g214) 24 :=
  by_window ([g214p7, g214p3, g214p1] : List (Rule (edge g214))).get 24 0 12 (by decide) (by decide)

def g212p14 : Rule (edge g212) :=
  labelled_rule g212 g16 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 24 (by exact @boundg16) (by exact @boundg214) (by decide) (by decide)

theorem targetg212at30 : Universal (edge g212) 30 :=
  by_window ([g212p7, g212p14] : List (Rule (edge g212))).get 30 2 13 (by decide) (by decide)

theorem fixed85s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g151) 7 1 false) 30 :=
  SingleCatalog.placed _ g212 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg212at30) (by decide)

def cell85s0 : ShortWindow.Cell := ⟨85,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g150) 12 true (edge ForkSavingsGroup4.g151) 7
    ForkSavingsGroup4.site085Labels ForkSavingsGroup4.site085Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed85s0)⟩

def g234 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g234p7 : Rule (edge g234) :=
  labelled_rule g234 g46 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg46) (by exact @boundg213) (by decide) (by decide)

def g235 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13)]

theorem boundg235 : Universal (edge g235) 24 :=
  combine_pieces g235 g214 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    24 2 (by exact @boundg214) (by exact @boundg16) (by decide) (by decide)

def g234p14 : Rule (edge g234) :=
  labelled_rule g234 g15 g235 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg15) (by exact @boundg235) (by decide) (by decide)

def g234p2 : Rule (edge g234) :=
  labelled_rule g234 g160 g142 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @boundg160) (by exact @boundg142) (by decide) (by decide)

theorem targetg234at30 : Universal (edge g234) 30 :=
  by_window ([g234p7, g234p14, g234p2] : List (Rule (edge g234))).get 30 0 13 (by decide) (by decide)

theorem fixed85s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g151) 7 1 true) 30 :=
  SingleCatalog.placed _ g234 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg234at30) (by decide)

def cell85s1 : ShortWindow.Cell := ⟨85,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g150) 12 true (edge ForkSavingsGroup4.g151) 7
    ForkSavingsGroup4.site085Labels ForkSavingsGroup4.site085Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed85s1)⟩

def g236 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g237 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle2grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g237) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g237) middle2grade 30 8 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g237) (edge g8) middle2grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g238 : Edges 16 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10), (11,12), (13,11), (14,13), (15,13)]

def g239 : Edges 12 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

def g240 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (6,5), (7,5)]

theorem boundg240 : Universal (edge g240) 9 :=
  combine_pieces g240 g12 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg12) (by exact @boundg4) (by decide) (by decide)

theorem boundg239 : Universal (edge g239) 13 :=
  combine_pieces g239 g2 g240 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg2) (by exact @boundg240) (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 17 :=
  combine_pieces g238 g2 g239 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg2) (by exact @boundg239) (by decide) (by decide)

def g236p0 : Rule (edge g236) :=
  labelled_rule g236 g238 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg238) (by exact @boundg15) (by decide) (by decide)

def g241 : Edges 16 := [(4,0), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g242 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle3grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g242) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g242) middle3grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,true,0), (7,5,true,0), (11,10,false,0), (12,10,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g242) (edge g8) middle3grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g243 : Edges 12 := [(4,0), (4,5), (4,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g244 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g245 : Edges 8 := [(3,0), (3,4), (5,3), (6,5), (7,5)]

def g246 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg246 : Universal (edge g246) 8 :=
  LeafCertificates.relabel g246 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg245 : Universal (edge g245) 8 :=
  combine_pieces g245 g246 g16 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg246) (by exact @boundg16) (by decide) (by decide)

def g244p1 : Rule (edge g244) :=
  labelled_rule g244 g15 g245 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg15) (by exact @boundg245) (by decide) (by decide)

def g247 : Edges 5 := [(1,0), (1,2), (1,3)]

theorem boundg247 : Universal (edge g247) 6 :=
  LeafCertificates.relabel g247 g139 ([2, 1, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg139) (by decide)

def g244p4 : Rule (edge g244) :=
  labelled_rule g244 g5 g247 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg5) (by exact @boundg247) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 12 :=
  by_window ([g244p1, g244p4] : List (Rule (edge g244))).get 12 0 6 (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 12 :=
  combine_pieces g243 g244 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg244) (by exact @boundg10) (by decide) (by decide)

def g242p1 : Rule (edge g242) :=
  labelled_rule g242 g15 g243 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg15) (by exact @boundg243) (by decide) (by decide)

def g242p0 : Rule (edge g242) :=
  labelled_rule g242 g239 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg239) (by exact @boundg15) (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 22 :=
  ScoreSeed.by_scores ([g242p1, g242p0] : List (Rule (edge g242))).get 22 9 11 (by decide) middle3

theorem boundg241 : Universal (edge g241) 22 :=
  combine_pieces g241 g242 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg242) (by exact @boundg10) (by decide) (by decide)

def g236p1 : Rule (edge g236) :=
  labelled_rule g236 g15 g241 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg15) (by exact @boundg241) (by decide) (by decide)

theorem proofr86s0 : Universal (edge g236) 30 :=
  ScoreSeed.by_scores ([g236p0, g236p1] : List (Rule (edge g236))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g236) (E:=edge g237) (by decide) middle2 (by decide))

theorem fixed86s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g159) 0 1 false) 30 :=
  SingleCatalog.placed _ g236 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr86s0) (by decide)

def cell86s0 : ShortWindow.Cell := ⟨86,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g158) 9 true (edge ForkSavingsGroup4.g159) 0
    ForkSavingsGroup4.site086Labels ForkSavingsGroup4.site086Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed86s0)⟩

def g248 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g249 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle4grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g249) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g249) middle4grade 30 9 16 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g249) (edge g8) middle4grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g250 : Edges 16 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,12), (13,11), (14,13), (15,13)]

def g251 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

def g252 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg252 : Universal (edge g252) 9 :=
  combine_pieces g252 g5 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg5) (by exact @boundg4) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 13 :=
  combine_pieces g251 g2 g252 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg2) (by exact @boundg252) (by decide) (by decide)

theorem boundg250 : Universal (edge g250) 17 :=
  combine_pieces g250 g2 g251 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg2) (by exact @boundg251) (by decide) (by decide)

def g248p0 : Rule (edge g248) :=
  labelled_rule g248 g250 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg250) (by exact @boundg15) (by decide) (by decide)

def g253 : Edges 16 := [(4,0), (4,5), (4,6), (4,7), (8,0), (9,8), (10,8), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g254 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle5grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g254) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g254) middle5grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (11,10,false,0), (12,10,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g254) (edge g8) middle5grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g255 : Edges 12 := [(4,0), (5,4), (6,4), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g256 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g257 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg257 : Universal (edge g257) 5 :=
  LeafCertificates.relabel g257 g26 ([3, 1, 0, 2, 4]).get false (by decide) (by decide) (by exact @boundg26) (by decide)

def g256p4 : Rule (edge g256) :=
  labelled_rule g256 g5 g257 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg257) (by decide) (by decide)

def g256p1 : Rule (edge g256) :=
  labelled_rule g256 g16 g246 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg16) (by exact @boundg246) (by decide) (by decide)

def g258 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g259 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg259 : Universal (edge g259) 5 :=
  PortSmall.certified g259 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([4, 3, 2, 0, 1]).get, ([0, 2, 1, 3, 4]).get, ([1, 4, 3, 0, 2]).get, ([4, 3, 0, 1, 2]).get, ([2, 0, 3, 1, 4]).get, ([1, 0, 2, 3, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g258p5 : Rule (edge g258) :=
  labelled_rule g258 g16 g259 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg16) (by exact @boundg259) (by decide) (by decide)

def g260 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg260 : Universal (edge g260) 8 :=
  LeafCertificates.relabel g260 g175 ([5, 6, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg175) (by decide)

def g258p2 : Rule (edge g258) :=
  labelled_rule g258 g15 g260 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg15) (by exact @boundg260) (by decide) (by decide)

theorem boundg258 : Universal (edge g258) 10 :=
  by_window ([g258p5, g258p2] : List (Rule (edge g258))).get 10 0 5 (by decide) (by decide)

def g256p2 : Rule (edge g256) :=
  labelled_rule g256 g15 g258 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg15) (by exact @boundg258) (by decide) (by decide)

theorem boundg256 : Universal (edge g256) 12 :=
  by_window ([g256p4, g256p1, g256p2] : List (Rule (edge g256))).get 12 0 5 (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 12 :=
  combine_pieces g255 g256 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg256) (by exact @boundg10) (by decide) (by decide)

def g254p1 : Rule (edge g254) :=
  labelled_rule g254 g15 g255 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg15) (by exact @boundg255) (by decide) (by decide)

def g254p0 : Rule (edge g254) :=
  labelled_rule g254 g251 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg251) (by exact @boundg15) (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 22 :=
  ScoreSeed.by_scores ([g254p1, g254p0] : List (Rule (edge g254))).get 22 9 11 (by decide) middle5

theorem boundg253 : Universal (edge g253) 22 :=
  combine_pieces g253 g254 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg254) (by exact @boundg10) (by decide) (by decide)

def g248p1 : Rule (edge g248) :=
  labelled_rule g248 g15 g253 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg15) (by exact @boundg253) (by decide) (by decide)

def g261 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9)]

def g262 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9)]

def g263 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g263) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g263) middle6grade 21 8 11 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g263) (edge g8) middle6grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g264 : Edges 11 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8)]

def g265 : Edges 7 := [(0,1), (0,2), (0,3), (5,4), (6,4)]

theorem boundg265 : Universal (edge g265) 8 :=
  LeafCertificates.relabel g265 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg264 : Universal (edge g264) 12 :=
  combine_pieces g264 g2 g265 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg2) (by exact @boundg265) (by decide) (by decide)

def g262p0 : Rule (edge g262) :=
  labelled_rule g262 g264 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg264) (by exact @boundg15) (by decide) (by decide)

def g266 : Edges 11 := [(4,0), (4,5), (4,6), (4,7), (8,0), (9,8), (10,8)]

def g267 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5)]

noncomputable def middle7grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g267) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g267) middle7grade 13 5 6 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g267) (edge g8) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g268 : Edges 7 := [(4,0), (5,4), (6,4)]

theorem boundg268 : Universal (edge g268) 7 :=
  LeafCertificates.relabel g268 PortBatch.g319 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg319) (by decide)

def g267p1 : Rule (edge g267) :=
  labelled_rule g267 g15 g268 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg15) (by exact @boundg268) (by decide) (by decide)

def g267p0 : Rule (edge g267) :=
  labelled_rule g267 g265 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg265) (by exact @boundg15) (by decide) (by decide)

theorem boundg267 : Universal (edge g267) 13 :=
  ScoreSeed.by_scores ([g267p1, g267p0] : List (Rule (edge g267))).get 13 5 6 (by decide) middle7

theorem boundg266 : Universal (edge g266) 13 :=
  combine_pieces g266 g267 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @boundg267) (by exact @boundg10) (by decide) (by decide)

def g262p1 : Rule (edge g262) :=
  labelled_rule g262 g15 g266 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg15) (by exact @boundg266) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 21 :=
  ScoreSeed.by_scores ([g262p0, g262p1] : List (Rule (edge g262))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge g262) (E:=edge g263) (by decide) middle6 (by decide))

theorem boundg261 : Universal (edge g261) 21 :=
  combine_pieces g261 g262 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    21 1 (by exact @boundg262) (by exact @boundg8) (by decide) (by decide)

def g248p12 : Rule (edge g248) :=
  labelled_rule g248 g5 g261 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg5) (by exact @boundg261) (by decide) (by decide)

theorem proofr87s0 : Universal (edge g248) 30 :=
  ScoreSeed.by_scores ([g248p0, g248p1, g248p12] : List (Rule (edge g248))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g248) (E:=edge g249) (by decide) middle4 (by decide))

theorem fixed87s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g164) 0 1 false) 30 :=
  SingleCatalog.placed _ g248 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr87s0) (by decide)

def cell87s0 : ShortWindow.Cell := ⟨87,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g163) 9 true (edge ForkSavingsGroup4.g164) 0
    ForkSavingsGroup4.site087Labels ForkSavingsGroup4.site087Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed87s0)⟩

def g269 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g270 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle8grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g270) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g270) middle8grade 30 9 16 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (14,12,true,0), (8,5,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g270) (edge g8) middle8grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g271 : Edges 16 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,12), (13,11), (13,14), (13,15)]

def g272 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

def g273 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg273 : Universal (edge g273) 9 :=
  combine_pieces g273 g46 g5 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg46) (by exact @boundg5) (by decide) (by decide)

theorem boundg272 : Universal (edge g272) 13 :=
  combine_pieces g272 g2 g273 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg2) (by exact @boundg273) (by decide) (by decide)

theorem boundg271 : Universal (edge g271) 17 :=
  combine_pieces g271 g2 g272 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg2) (by exact @boundg272) (by decide) (by decide)

def g269p0 : Rule (edge g269) :=
  labelled_rule g269 g271 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg271) (by exact @boundg15) (by decide) (by decide)

def g274 : Edges 16 := [(4,0), (4,5), (4,6), (4,7), (8,0), (9,8), (10,8), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g275 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (10,11), (10,12)]

noncomputable def middle9grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g275) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g275) middle9grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (11,10,true,0), (12,10,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g275) (edge g8) middle9grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g276 : Edges 12 := [(4,0), (5,4), (6,4), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g277 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (6,7), (6,8)]

def g278 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (4,5)]

def g279 : Edges 6 := [(1,0), (2,1), (3,1), (4,0), (4,5)]

def g279p2 : Rule (edge g279) :=
  labelled_rule g279 g15 g259 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg15) (by exact @boundg259) (by decide) (by decide)

def g279p1 : Rule (edge g279) :=
  labelled_rule g279 g16 g136 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg16) (by exact @boundg136) (by decide) (by decide)

theorem boundg279 : Universal (edge g279) 8 :=
  by_window ([g279p2, g279p1] : List (Rule (edge g279))).get 8 0 4 (by decide) (by decide)

theorem boundg278 : Universal (edge g278) 8 :=
  combine_pieces g278 g279 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg279) (by exact @boundg16) (by decide) (by decide)

def g277p6 : Rule (edge g277) :=
  labelled_rule g277 g15 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg15) (by exact @boundg278) (by decide) (by decide)

def g277p4 : Rule (edge g277) :=
  labelled_rule g277 g12 g257 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg12) (by exact @boundg257) (by decide) (by decide)

theorem boundg277 : Universal (edge g277) 12 :=
  by_window ([g277p6, g277p4] : List (Rule (edge g277))).get 12 0 5 (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 12 :=
  combine_pieces g276 g277 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg277) (by exact @boundg10) (by decide) (by decide)

def g275p1 : Rule (edge g275) :=
  labelled_rule g275 g15 g276 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg15) (by exact @boundg276) (by decide) (by decide)

def g275p0 : Rule (edge g275) :=
  labelled_rule g275 g272 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg272) (by exact @boundg15) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 22 :=
  ScoreSeed.by_scores ([g275p1, g275p0] : List (Rule (edge g275))).get 22 9 11 (by decide) middle9

theorem boundg274 : Universal (edge g274) 22 :=
  combine_pieces g274 g275 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg275) (by exact @boundg10) (by decide) (by decide)

def g269p1 : Rule (edge g269) :=
  labelled_rule g269 g15 g274 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg15) (by exact @boundg274) (by decide) (by decide)

def g269p12 : Rule (edge g269) :=
  labelled_rule g269 g12 g261 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg12) (by exact @boundg261) (by decide) (by decide)

theorem proofr87s1 : Universal (edge g269) 30 :=
  ScoreSeed.by_scores ([g269p0, g269p1, g269p12] : List (Rule (edge g269))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g269) (E:=edge g270) (by decide) middle8 (by decide))

theorem fixed87s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g164) 0 1 true) 30 :=
  SingleCatalog.placed _ g269 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr87s1) (by decide)

def cell87s1 : ShortWindow.Cell := ⟨87,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g163) 9 true (edge ForkSavingsGroup4.g164) 0
    ForkSavingsGroup4.site087Labels ForkSavingsGroup4.site087Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed87s1)⟩

def g280 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g281 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle10grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g281) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g281) middle10grade 30 10 16 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g281) (edge g8) middle10grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g282 : Edges 16 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10), (11,12), (13,11), (14,13), (15,13)]

def g283 : Edges 12 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

theorem boundg283 : Universal (edge g283) 13 :=
  combine_pieces g283 g113 g240 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg113) (by exact @boundg240) (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 17 :=
  combine_pieces g282 g2 g283 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg2) (by exact @boundg283) (by decide) (by decide)

def g280p0 : Rule (edge g280) :=
  labelled_rule g280 g282 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg282) (by exact @boundg15) (by decide) (by decide)

def g284 : Edges 16 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g285 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle11grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g285) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g285) middle11grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (11,10,false,0), (12,10,false,0), (2,1,false,0), (6,5,true,0), (7,5,true,0), (3,1,false,0), (4,1,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g285) (edge g8) middle11grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g285p0 : Rule (edge g285) :=
  labelled_rule g285 g283 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg283) (by exact @boundg15) (by decide) (by decide)

def g286 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g287 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g287p1 : Rule (edge g287) :=
  labelled_rule g287 g10 g246 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg10) (by exact @boundg246) (by decide) (by decide)

def g287p2 : Rule (edge g287) :=
  labelled_rule g287 g15 g256 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg15) (by exact @boundg256) (by decide) (by decide)

def g288 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg288 : Universal (edge g288) 7 :=
  LeafCertificates.relabel g288 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g287p5 : Rule (edge g287) :=
  labelled_rule g287 g5 g288 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg5) (by exact @boundg288) (by decide) (by decide)

def g289 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg289 : Universal (edge g289) 10 :=
  LeafCertificates.relabel g289 g101 ([2, 3, 4, 5, 6, 0, 1]).get true (by decide) (by decide) (by exact @boundg101) (by decide)

def g287p7 : Rule (edge g287) :=
  labelled_rule g287 g16 g289 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg16) (by exact @boundg289) (by decide) (by decide)

theorem boundg287 : Universal (edge g287) 14 :=
  by_window ([g287p1, g287p2, g287p5, g287p7] : List (Rule (edge g287))).get 14 0 7 (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 14 :=
  combine_pieces g286 g287 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg287) (by exact @boundg16) (by decide) (by decide)

def g285p5 : Rule (edge g285) :=
  labelled_rule g285 g15 g286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg15) (by exact @boundg286) (by decide) (by decide)

def g285p1 : Rule (edge g285) :=
  labelled_rule g285 g10 g244 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg10) (by exact @boundg244) (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 22 :=
  ScoreSeed.by_scores ([g285p0, g285p5, g285p1] : List (Rule (edge g285))).get 22 9 11 (by decide) middle11

theorem boundg284 : Universal (edge g284) 22 :=
  combine_pieces g284 g285 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg285) (by exact @boundg10) (by decide) (by decide)

def g280p1 : Rule (edge g280) :=
  labelled_rule g280 g15 g284 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg15) (by exact @boundg284) (by decide) (by decide)

def g290 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g291 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g292 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9)]

noncomputable def middle12grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g292) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g292) middle12grade 20 8 11 {5}
    [(0,5,false,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,false,0), (11,9,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g292) (edge g8) middle12grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g293 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10)]

def g294 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg294 : Universal (edge g294) 8 :=
  LeafCertificates.relabel g294 g265 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg265) (by decide)

theorem boundg293 : Universal (edge g293) 12 :=
  combine_pieces g293 g2 g294 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg2) (by exact @boundg294) (by decide) (by decide)

def g291p0 : Rule (edge g291) :=
  labelled_rule g291 g293 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg293) (by exact @boundg15) (by decide) (by decide)

def g295 : Edges 11 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10)]

def g296 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g297 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg297 : Universal (edge g297) 7 :=
  LeafCertificates.relabel g297 PendantCases.g477 ([4, 1, 0, 2, 3, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg477) (by decide)

def g296p5 : Rule (edge g296) :=
  labelled_rule g296 g15 g297 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg15) (by exact @boundg297) (by decide) (by decide)

def g298 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg298 : Universal (edge g298) 6 :=
  LeafCertificates.relabel g298 g113 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg113) (by decide)

def g296p1 : Rule (edge g296) :=
  labelled_rule g296 g10 g298 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg10) (by exact @boundg298) (by decide) (by decide)

theorem boundg296 : Universal (edge g296) 12 :=
  by_window ([g296p5, g296p1] : List (Rule (edge g296))).get 12 0 6 (by decide) (by decide)

theorem boundg295 : Universal (edge g295) 12 :=
  combine_pieces g295 g296 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg296) (by exact @boundg10) (by decide) (by decide)

def g291p1 : Rule (edge g291) :=
  labelled_rule g291 g15 g295 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg15) (by exact @boundg295) (by decide) (by decide)

theorem boundg291 : Universal (edge g291) 20 :=
  ScoreSeed.by_scores ([g291p0, g291p1] : List (Rule (edge g291))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g291) (E:=edge g292) (by decide) middle12 (by decide))

theorem boundg290 : Universal (edge g290) 20 :=
  combine_pieces g290 g291 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @boundg291) (by exact @boundg8) (by decide) (by decide)

def g280p12 : Rule (edge g280) :=
  labelled_rule g280 g5 g290 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg5) (by exact @boundg290) (by decide) (by decide)

theorem proofr88s0 : Universal (edge g280) 30 :=
  ScoreSeed.by_scores ([g280p0, g280p1, g280p12] : List (Rule (edge g280))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g280) (E:=edge g281) (by decide) middle10 (by decide))

theorem fixed88s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 1 false) 30 :=
  SingleCatalog.placed _ g280 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr88s0) (by decide)

def cell88s0 : ShortWindow.Cell := ⟨88,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 5 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site088Labels ForkSavingsGroup4.site088Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed88s0)⟩

theorem fixed89s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 1 false) 30 :=
  SingleCatalog.placed _ g280 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr88s0) (by decide)

def cell89s0 : ShortWindow.Cell := ⟨89,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 9 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site089Labels ForkSavingsGroup4.site089Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed89s0)⟩

def g299 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g300 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle13grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g300) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g300) middle13grade 30 10 16 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,false,0), (11,9,false,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g300) (edge g8) middle13grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g301 : Edges 16 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10), (11,12), (13,11), (13,14), (13,15)]

def g302 : Edges 12 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,8), (9,7), (9,10), (9,11)]

def g303 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg303 : Universal (edge g303) 9 :=
  combine_pieces g303 g46 g12 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg46) (by exact @boundg12) (by decide) (by decide)

theorem boundg302 : Universal (edge g302) 13 :=
  combine_pieces g302 g113 g303 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg113) (by exact @boundg303) (by decide) (by decide)

theorem boundg301 : Universal (edge g301) 17 :=
  combine_pieces g301 g2 g302 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg2) (by exact @boundg302) (by decide) (by decide)

def g299p0 : Rule (edge g299) :=
  labelled_rule g299 g301 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg301) (by exact @boundg15) (by decide) (by decide)

def g304 : Edges 16 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g305 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (8,9), (10,8), (10,11), (10,12)]

noncomputable def middle14grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g305) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g305) middle14grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (11,10,true,0), (12,10,true,0), (2,1,false,0), (6,5,true,0), (7,5,true,0), (3,1,false,0), (4,1,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g305) (edge g8) middle14grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g305p0 : Rule (edge g305) :=
  labelled_rule g305 g302 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg302) (by exact @boundg15) (by decide) (by decide)

def g306 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g307 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g308 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg308 : Universal (edge g308) 10 :=
  combine_pieces g308 g289 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg289) (by exact @boundg16) (by decide) (by decide)

def g307p7 : Rule (edge g307) :=
  labelled_rule g307 g15 g308 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg15) (by exact @boundg308) (by decide) (by decide)

def g307p5 : Rule (edge g307) :=
  labelled_rule g307 g12 g288 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg12) (by exact @boundg288) (by decide) (by decide)

theorem boundg307 : Universal (edge g307) 14 :=
  by_window ([g307p7, g307p5] : List (Rule (edge g307))).get 14 0 7 (by decide) (by decide)

theorem boundg306 : Universal (edge g306) 14 :=
  combine_pieces g306 g307 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg307) (by exact @boundg16) (by decide) (by decide)

def g305p5 : Rule (edge g305) :=
  labelled_rule g305 g15 g306 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg15) (by exact @boundg306) (by decide) (by decide)

def g309 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,5), (6,4), (6,7), (6,8)]

def g310 : Edges 8 := [(3,0), (3,4), (5,3), (5,6), (5,7)]

def g311 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg311 : Universal (edge g311) 8 :=
  LeafCertificates.relabel g311 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg310 : Universal (edge g310) 8 :=
  combine_pieces g310 g311 g16 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg311) (by exact @boundg16) (by decide) (by decide)

def g309p1 : Rule (edge g309) :=
  labelled_rule g309 g15 g310 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg15) (by exact @boundg310) (by decide) (by decide)

def g309p4 : Rule (edge g309) :=
  labelled_rule g309 g12 g247 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg12) (by exact @boundg247) (by decide) (by decide)

theorem boundg309 : Universal (edge g309) 12 :=
  by_window ([g309p1, g309p4] : List (Rule (edge g309))).get 12 0 6 (by decide) (by decide)

def g305p1 : Rule (edge g305) :=
  labelled_rule g305 g10 g309 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg10) (by exact @boundg309) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 22 :=
  ScoreSeed.by_scores ([g305p0, g305p5, g305p1] : List (Rule (edge g305))).get 22 9 11 (by decide) middle14

theorem boundg304 : Universal (edge g304) 22 :=
  combine_pieces g304 g305 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg305) (by exact @boundg10) (by decide) (by decide)

def g299p1 : Rule (edge g299) :=
  labelled_rule g299 g15 g304 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg15) (by exact @boundg304) (by decide) (by decide)

def g299p12 : Rule (edge g299) :=
  labelled_rule g299 g12 g290 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg12) (by exact @boundg290) (by decide) (by decide)

theorem proofr88s1 : Universal (edge g299) 30 :=
  ScoreSeed.by_scores ([g299p0, g299p1, g299p12] : List (Rule (edge g299))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g299) (E:=edge g300) (by decide) middle13 (by decide))

theorem fixed88s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 1 true) 30 :=
  SingleCatalog.placed _ g299 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr88s1) (by decide)

def cell88s1 : ShortWindow.Cell := ⟨88,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 5 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site088Labels ForkSavingsGroup4.site088Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed88s1)⟩

theorem fixed89s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 1 true) 30 :=
  SingleCatalog.placed _ g299 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr88s1) (by decide)

def cell89s1 : ShortWindow.Cell := ⟨89,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 9 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site089Labels ForkSavingsGroup4.site089Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed89s1)⟩

def g312 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g313 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle15grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g313) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g313) middle15grade 30 10 16 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (10,9,true,0), (11,9,true,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (3,1,false,0), (4,1,false,0), (13,12,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g313) (edge g8) middle15grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g314 : Edges 16 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (11,12), (13,11), (14,13), (15,13)]

def g315 : Edges 12 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

theorem boundg315 : Universal (edge g315) 13 :=
  combine_pieces g315 g113 g252 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg113) (by exact @boundg252) (by decide) (by decide)

theorem boundg314 : Universal (edge g314) 17 :=
  combine_pieces g314 g2 g315 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg2) (by exact @boundg315) (by decide) (by decide)

def g312p0 : Rule (edge g312) :=
  labelled_rule g312 g314 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg314) (by exact @boundg15) (by decide) (by decide)

def g316 : Edges 16 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g317 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g317p1 : Rule (edge g317) :=
  labelled_rule g317 g10 g256 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg10) (by exact @boundg256) (by decide) (by decide)

def g318 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g318p1 : Rule (edge g318) :=
  labelled_rule g318 g10 g258 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg10) (by exact @boundg258) (by decide) (by decide)

def g319 : Edges 11 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g320 : Edges 7 := [(1,0), (2,1), (3,1), (4,0), (5,4)]

def g321 : Edges 6 := [(1,0), (2,1), (3,1), (4,0), (5,4)]

theorem boundg321 : Universal (edge g321) 7 :=
  LeafCertificates.relabel g321 PortBatch.g254 ([1, 2, 3, 4, 0, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg254) (by decide)

theorem boundg320 : Universal (edge g320) 7 :=
  combine_pieces g320 g321 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg321) (by exact @boundg8) (by decide) (by decide)

def g319p6 : Rule (edge g319) :=
  labelled_rule g319 g5 g320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg5) (by exact @boundg320) (by decide) (by decide)

def g319p1 : Rule (edge g319) :=
  labelled_rule g319 g16 g258 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 10 (by exact @boundg16) (by exact @boundg258) (by decide) (by decide)

def g319p4 : Rule (edge g319) :=
  labelled_rule g319 g8 g256 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 12 (by exact @boundg8) (by exact @boundg256) (by decide) (by decide)

theorem boundg319 : Universal (edge g319) 15 :=
  by_window ([g319p6, g319p1, g319p4] : List (Rule (edge g319))).get 15 1 7 (by decide) (by decide)

def g318p2 : Rule (edge g318) :=
  labelled_rule g318 g15 g319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg15) (by exact @boundg319) (by decide) (by decide)

def g322 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

def g323 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

theorem boundg323 : Universal (edge g323) 9 :=
  LeafCertificates.relabel g323 PortBatch.g287 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg322 : Universal (edge g322) 9 :=
  combine_pieces g322 g323 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg323) (by exact @boundg8) (by decide) (by decide)

def g318p7 : Rule (edge g318) :=
  labelled_rule g318 g5 g322 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg5) (by exact @boundg322) (by decide) (by decide)

theorem boundg318 : Universal (edge g318) 18 :=
  by_window ([g318p1, g318p2, g318p7] : List (Rule (edge g318))).get 18 0 9 (by decide) (by decide)

def g317p6 : Rule (edge g317) :=
  labelled_rule g317 g15 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg15) (by exact @boundg318) (by decide) (by decide)

def g324 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

def g325 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

theorem boundg325 : Universal (edge g325) 11 :=
  LeafCertificates.relabel g325 PortBatch.g775 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem boundg324 : Universal (edge g324) 11 :=
  combine_pieces g324 g325 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg325) (by exact @boundg8) (by decide) (by decide)

def g317p8 : Rule (edge g317) :=
  labelled_rule g317 g5 g324 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg5) (by exact @boundg324) (by decide) (by decide)

theorem boundg317 : Universal (edge g317) 22 :=
  by_window ([g317p1, g317p6, g317p8] : List (Rule (edge g317))).get 22 0 11 (by decide) (by decide)

theorem boundg316 : Universal (edge g316) 22 :=
  combine_pieces g316 g317 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg317) (by exact @boundg10) (by decide) (by decide)

def g312p1 : Rule (edge g312) :=
  labelled_rule g312 g15 g316 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg15) (by exact @boundg316) (by decide) (by decide)

def g326 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9)]

def g327 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9)]

def g328 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11)]

noncomputable def middle16grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g328) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g328) middle16grade 20 9 11 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,true,0), (11,9,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g328) (edge g8) middle16grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g329 : Edges 11 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8)]

theorem boundg329 : Universal (edge g329) 11 :=
  combine_pieces g329 g325 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg325) (by exact @boundg10) (by decide) (by decide)

def g327p1 : Rule (edge g327) :=
  labelled_rule g327 g15 g329 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg15) (by exact @boundg329) (by decide) (by decide)

def g330 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8)]

theorem boundg330 : Universal (edge g330) 12 :=
  LeafCertificates.relabel g330 g293 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg293) (by decide)

def g327p0 : Rule (edge g327) :=
  labelled_rule g327 g330 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg330) (by exact @boundg15) (by decide) (by decide)

theorem boundg327 : Universal (edge g327) 20 :=
  ScoreSeed.by_scores ([g327p1, g327p0] : List (Rule (edge g327))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g327) (E:=edge g328) (by decide) middle16 (by decide))

theorem boundg326 : Universal (edge g326) 20 :=
  combine_pieces g326 g327 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @boundg327) (by exact @boundg8) (by decide) (by decide)

def g312p12 : Rule (edge g312) :=
  labelled_rule g312 g5 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg5) (by exact @boundg326) (by decide) (by decide)

theorem proofr90s0 : Universal (edge g312) 30 :=
  ScoreSeed.by_scores ([g312p0, g312p1, g312p12] : List (Rule (edge g312))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g312) (E:=edge g313) (by decide) middle15 (by decide))

theorem fixed90s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 1 false) 30 :=
  SingleCatalog.placed _ g312 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr90s0) (by decide)

def cell90s0 : ShortWindow.Cell := ⟨90,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 5 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site090Labels ForkSavingsGroup5.site090Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed90s0)⟩

theorem fixed91s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 1 false) 30 :=
  SingleCatalog.placed _ g312 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr90s0) (by decide)

def cell91s0 : ShortWindow.Cell := ⟨91,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 9 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site091Labels ForkSavingsGroup5.site091Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed91s0)⟩

def g331 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g332 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle17grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g332) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g332) middle17grade 30 10 16 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,true,0), (11,9,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g332) (edge g8) middle17grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g333 : Edges 16 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (11,12), (13,11), (13,14), (13,15)]

def g334 : Edges 12 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

theorem boundg334 : Universal (edge g334) 13 :=
  combine_pieces g334 g113 g273 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg113) (by exact @boundg273) (by decide) (by decide)

theorem boundg333 : Universal (edge g333) 17 :=
  combine_pieces g333 g2 g334 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg2) (by exact @boundg334) (by decide) (by decide)

def g331p0 : Rule (edge g331) :=
  labelled_rule g331 g333 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg333) (by exact @boundg15) (by decide) (by decide)

def g335 : Edges 16 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g336 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g336p1 : Rule (edge g336) :=
  labelled_rule g336 g10 g277 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg10) (by exact @boundg277) (by decide) (by decide)

def g337 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g338 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8)]

def g339 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8)]

def g339p1 : Rule (edge g339) :=
  labelled_rule g339 g10 g259 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg10) (by exact @boundg259) (by decide) (by decide)

def g339p7 : Rule (edge g339) :=
  labelled_rule g339 g15 g322 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg15) (by exact @boundg322) (by decide) (by decide)

theorem boundg339 : Universal (edge g339) 12 :=
  by_window ([g339p1, g339p7] : List (Rule (edge g339))).get 12 0 5 (by decide) (by decide)

theorem boundg338 : Universal (edge g338) 12 :=
  combine_pieces g338 g339 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg339) (by exact @boundg16) (by decide) (by decide)

def g337p9 : Rule (edge g337) :=
  labelled_rule g337 g15 g338 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg15) (by exact @boundg338) (by decide) (by decide)

def g337p7 : Rule (edge g337) :=
  labelled_rule g337 g12 g322 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg12) (by exact @boundg322) (by decide) (by decide)

theorem boundg337 : Universal (edge g337) 18 :=
  by_window ([g337p9, g337p7] : List (Rule (edge g337))).get 18 0 9 (by decide) (by decide)

def g336p6 : Rule (edge g336) :=
  labelled_rule g336 g15 g337 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg15) (by exact @boundg337) (by decide) (by decide)

def g336p8 : Rule (edge g336) :=
  labelled_rule g336 g12 g324 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg12) (by exact @boundg324) (by decide) (by decide)

theorem boundg336 : Universal (edge g336) 22 :=
  by_window ([g336p1, g336p6, g336p8] : List (Rule (edge g336))).get 22 0 11 (by decide) (by decide)

theorem boundg335 : Universal (edge g335) 22 :=
  combine_pieces g335 g336 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg336) (by exact @boundg10) (by decide) (by decide)

def g331p1 : Rule (edge g331) :=
  labelled_rule g331 g15 g335 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg15) (by exact @boundg335) (by decide) (by decide)

def g331p12 : Rule (edge g331) :=
  labelled_rule g331 g12 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg12) (by exact @boundg326) (by decide) (by decide)

theorem proofr90s1 : Universal (edge g331) 30 :=
  ScoreSeed.by_scores ([g331p0, g331p1, g331p12] : List (Rule (edge g331))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g331) (E:=edge g332) (by decide) middle17 (by decide))

theorem fixed90s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 1 true) 30 :=
  SingleCatalog.placed _ g331 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr90s1) (by decide)

def cell90s1 : ShortWindow.Cell := ⟨90,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 5 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site090Labels ForkSavingsGroup5.site090Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed90s1)⟩

theorem fixed91s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 1 true) 30 :=
  SingleCatalog.placed _ g331 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr90s1) (by decide)

def cell91s1 : ShortWindow.Cell := ⟨91,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 9 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site091Labels ForkSavingsGroup5.site091Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed91s1)⟩

def g340 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g341 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle18grade : Fin 17 → ℕ := ([0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g341) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g341) middle18grade 30 10 16 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (12,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g341) (edge g8) middle18grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g342 : Edges 16 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg342 : Universal (edge g342) 17 :=
  combine_pieces g342 g113 g283 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg113) (by exact @boundg283) (by decide) (by decide)

def g340p0 : Rule (edge g340) :=
  labelled_rule g340 g342 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg342) (by exact @boundg15) (by decide) (by decide)

def g343 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g344 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g345 : Edges 14 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (9,11), (10,9), (11,12), (11,13)]

noncomputable def middle19grade : Fin 14 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g345) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g345) middle19grade 24 10 13 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,9,true,0), (10,9,false,0), (12,11,true,0), (13,11,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g345) (edge g8) middle19grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g346 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (10,8), (11,10), (12,10)]

def g347 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg347 : Universal (edge g347) 10 :=
  LeafCertificates.relabel g347 g222 ([5, 6, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg222) (by decide)

theorem boundg346 : Universal (edge g346) 14 :=
  combine_pieces g346 g113 g347 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg113) (by exact @boundg347) (by decide) (by decide)

def g344p0 : Rule (edge g344) :=
  labelled_rule g344 g346 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg346) (by exact @boundg15) (by decide) (by decide)

def g344p1 : Rule (edge g344) :=
  labelled_rule g344 g10 g287 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @boundg10) (by exact @boundg287) (by decide) (by decide)

def g348 : Edges 13 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (10,8), (11,10), (12,10)]

theorem boundg348 : Universal (edge g348) 22 :=
  LeafCertificates.relabel g348 g317 ([0, 5, 6, 7, 1, 2, 3, 4, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg317) (by decide)

def g344p2 : Rule (edge g344) :=
  labelled_rule g344 g15 g348 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 22 (by exact @boundg15) (by exact @boundg348) (by decide) (by decide)

def g349 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10)]

def g350 : Edges 11 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9)]

noncomputable def middle20grade : Fin 11 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g350) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g350) middle20grade 18 8 9 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (10,9,false,0), (8,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g350) (edge g8) middle20grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g351 : Edges 10 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9)]

def g352 : Edges 6 := [(1,0), (2,0), (3,0), (4,5)]

theorem boundg352 : Universal (edge g352) 6 :=
  LeafCertificates.relabel g352 g147 ([2, 3, 4, 5, 1, 0]).get false (by decide) (by decide) (by exact @boundg147) (by decide)

theorem boundg351 : Universal (edge g351) 10 :=
  combine_pieces g351 g113 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg113) (by exact @boundg352) (by decide) (by decide)

def g349p0 : Rule (edge g349) :=
  labelled_rule g349 g351 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg351) (by exact @boundg15) (by decide) (by decide)

def g349p1 : Rule (edge g349) :=
  labelled_rule g349 g10 g289 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg10) (by exact @boundg289) (by decide) (by decide)

def g353 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

def g354 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg354 : Universal (edge g354) 14 :=
  LeafCertificates.relabel g354 PendantCorners08.g53 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg53) (by decide)

theorem boundg353 : Universal (edge g353) 14 :=
  combine_pieces g353 g354 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    14 1 (by exact @boundg354) (by exact @boundg8) (by decide) (by decide)

def g349p9 : Rule (edge g349) :=
  labelled_rule g349 g15 g353 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 14 (by exact @boundg15) (by exact @boundg353) (by decide) (by decide)

theorem boundg349 : Universal (edge g349) 18 :=
  ScoreSeed.by_scores ([g349p0, g349p1, g349p9] : List (Rule (edge g349))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g349) (E:=edge g350) (by decide) middle20 (by decide))

def g344p11 : Rule (edge g344) :=
  labelled_rule g344 g16 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @boundg16) (by exact @boundg349) (by decide) (by decide)

theorem boundg344 : Universal (edge g344) 24 :=
  ScoreSeed.by_scores ([g344p0, g344p1, g344p2, g344p11] : List (Rule (edge g344))).get 24 10 13 (by decide) (PortOrder.turn_middle (D:=edge g344) (E:=edge g345) (by decide) middle19 (by decide))

theorem boundg343 : Universal (edge g343) 24 :=
  combine_pieces g343 g344 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg344) (by exact @boundg16) (by decide) (by decide)

def g340p9 : Rule (edge g340) :=
  labelled_rule g340 g15 g343 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg15) (by exact @boundg343) (by decide) (by decide)

def g355 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g356 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g357 : Edges 12 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9)]

noncomputable def middle21grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g357) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g357) middle21grade 20 8 11 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (10,9,false,0), (11,9,false,0), (8,5,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g357) (edge g8) middle21grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g358 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10)]

theorem boundg358 : Universal (edge g358) 12 :=
  LeafCertificates.relabel g358 g264 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg264) (by decide)

def g356p0 : Rule (edge g356) :=
  labelled_rule g356 g358 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg358) (by exact @boundg15) (by decide) (by decide)

def g359 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg359 : Universal (edge g359) 14 :=
  LeafCertificates.relabel g359 PendantCorners08.g52 ([0, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg52) (by decide)

def g356p9 : Rule (edge g356) :=
  labelled_rule g356 g15 g359 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg15) (by exact @boundg359) (by decide) (by decide)

def g356p1 : Rule (edge g356) :=
  labelled_rule g356 g10 g296 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg10) (by exact @boundg296) (by decide) (by decide)

theorem boundg356 : Universal (edge g356) 20 :=
  ScoreSeed.by_scores ([g356p0, g356p9, g356p1] : List (Rule (edge g356))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g356) (E:=edge g357) (by decide) middle21 (by decide))

theorem boundg355 : Universal (edge g355) 20 :=
  combine_pieces g355 g356 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @boundg356) (by exact @boundg8) (by decide) (by decide)

def g340p12 : Rule (edge g340) :=
  labelled_rule g340 g5 g355 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg5) (by exact @boundg355) (by decide) (by decide)

theorem proofr92s0 : Universal (edge g340) 30 :=
  ScoreSeed.by_scores ([g340p0, g340p9, g340p12] : List (Rule (edge g340))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g340) (E:=edge g341) (by decide) middle18 (by decide))

theorem fixed92s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 1 false) 30 :=
  SingleCatalog.placed _ g340 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr92s0) (by decide)

def cell92s0 : ShortWindow.Cell := ⟨92,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 1 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site092Labels ForkSavingsGroup5.site092Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed92s0)⟩

theorem fixed93s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 1 false) 30 :=
  SingleCatalog.placed _ g340 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr92s0) (by decide)

def cell93s0 : ShortWindow.Cell := ⟨93,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 5 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site093Labels ForkSavingsGroup5.site093Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed93s0)⟩

theorem fixed94s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 1 false) 30 :=
  SingleCatalog.placed _ g340 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr92s0) (by decide)

def cell94s0 : ShortWindow.Cell := ⟨94,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 9 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site094Labels ForkSavingsGroup5.site094Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed94s0)⟩

def g360 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g361 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle22grade : Fin 17 → ℕ := ([0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g361) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g361) middle22grade 30 10 16 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (12,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,false,0), (11,9,false,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g361) (edge g8) middle22grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g362 : Edges 16 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg362 : Universal (edge g362) 17 :=
  combine_pieces g362 g113 g302 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg113) (by exact @boundg302) (by decide) (by decide)

def g360p0 : Rule (edge g360) :=
  labelled_rule g360 g362 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg362) (by exact @boundg15) (by decide) (by decide)

def g363 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g364 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (11,9), (11,12), (11,13)]

def g365 : Edges 14 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (9,11), (10,9), (12,11), (13,11)]

noncomputable def middle23grade : Fin 14 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g365) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g365) middle23grade 24 10 14 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (11,9,true,0), (12,11,false,0), (13,11,false,0), (10,9,false,0), (8,5,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g365) (edge g8) middle23grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g366 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (10,8), (10,11), (10,12)]

def g367 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg367 : Universal (edge g367) 11 :=
  combine_pieces g367 g113 g46 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 7 (by exact @boundg113) (by exact @boundg46) (by decide) (by decide)

theorem boundg366 : Universal (edge g366) 15 :=
  combine_pieces g366 g113 g367 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg113) (by exact @boundg367) (by decide) (by decide)

def g364p0 : Rule (edge g364) :=
  labelled_rule g364 g366 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg366) (by exact @boundg15) (by decide) (by decide)

def g364p1 : Rule (edge g364) :=
  labelled_rule g364 g10 g307 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @boundg10) (by exact @boundg307) (by decide) (by decide)

def g368 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10)]

theorem boundg368 : Universal (edge g368) 18 :=
  combine_pieces g368 g349 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    18 2 (by exact @boundg349) (by exact @boundg16) (by decide) (by decide)

def g364p11 : Rule (edge g364) :=
  labelled_rule g364 g15 g368 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg15) (by exact @boundg368) (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 24 :=
  ScoreSeed.by_scores ([g364p0, g364p1, g364p11] : List (Rule (edge g364))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g364) (E:=edge g365) (by decide) middle23 (by decide))

theorem boundg363 : Universal (edge g363) 24 :=
  combine_pieces g363 g364 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg364) (by exact @boundg16) (by decide) (by decide)

def g360p9 : Rule (edge g360) :=
  labelled_rule g360 g15 g363 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg15) (by exact @boundg363) (by decide) (by decide)

def g360p12 : Rule (edge g360) :=
  labelled_rule g360 g12 g355 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg12) (by exact @boundg355) (by decide) (by decide)

theorem proofr92s1 : Universal (edge g360) 30 :=
  ScoreSeed.by_scores ([g360p0, g360p9, g360p12] : List (Rule (edge g360))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g360) (E:=edge g361) (by decide) middle22 (by decide))

theorem fixed92s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 1 true) 30 :=
  SingleCatalog.placed _ g360 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell92s1 : ShortWindow.Cell := ⟨92,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 1 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site092Labels ForkSavingsGroup5.site092Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed92s1)⟩

theorem fixed93s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 1 true) 30 :=
  SingleCatalog.placed _ g360 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell93s1 : ShortWindow.Cell := ⟨93,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 5 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site093Labels ForkSavingsGroup5.site093Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed93s1)⟩

theorem fixed94s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 1 true) 30 :=
  SingleCatalog.placed _ g360 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell94s1 : ShortWindow.Cell := ⟨94,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 9 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site094Labels ForkSavingsGroup5.site094Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed94s1)⟩

def g369 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g370 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (2,12), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle24grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g370) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g370) middle24grade 30 10 16 {14}
    [(12,14,false,0), (2,12,false,0), (1,2,true,0), (3,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g370) (edge g8) middle24grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g371 : Edges 16 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (14,13), (15,13)]

def g372 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

def g373 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg372 : Universal (edge g372) 12 :=
  LeafCertificates.relabel g372 PortBatch.g613 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg373 : Universal (edge g373) 10 :=
  LeafCertificates.relabel g373 PortBatch.g341 ([3, 4, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg371 : Universal (edge g371) 17 :=
  combine_pieces g371 g372 g373 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 10 (by exact @boundg372) (by exact @boundg373) (by decide) (by decide)

def g369p2 : Rule (edge g369) :=
  labelled_rule g369 g371 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg371) (by exact @boundg15) (by decide) (by decide)

def g374 : Edges 16 := [(2,1), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g375 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g376 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

def g377 : Edges 9 := [(4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg377 : Universal (edge g377) 9 :=
  combine_pieces g377 g246 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg246) (by exact @boundg10) (by decide) (by decide)

def g375p1 : Rule (edge g375) :=
  labelled_rule g375 g15 g377 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg15) (by exact @boundg377) (by decide) (by decide)

def g378 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg378 : Universal (edge g378) 8 :=
  LeafCertificates.relabel g378 PortBatch.g618 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

def g375p5 : Rule (edge g375) :=
  labelled_rule g375 g5 g378 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg5) (by exact @boundg378) (by decide) (by decide)

theorem boundg375 : Universal (edge g375) 16 :=
  by_window ([g375p1, g375p5] : List (Rule (edge g375))).get 16 0 8 (by decide) (by decide)

theorem boundg376 : Universal (edge g376) 10 :=
  LeafCertificates.relabel g376 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg374 : Universal (edge g374) 20 :=
  combine_pieces g374 g375 g376 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 10 (by exact @boundg375) (by exact @boundg376) (by decide) (by decide)

def g369p1 : Rule (edge g369) :=
  labelled_rule g369 g15 g374 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg15) (by exact @boundg374) (by decide) (by decide)

theorem proofr96s0 : Universal (edge g369) 30 :=
  ScoreSeed.by_scores ([g369p2, g369p1] : List (Rule (edge g369))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g369) (E:=edge g370) (by decide) middle24 (by decide))

theorem fixed96s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g32) 2 1 false) 30 :=
  SingleCatalog.placed _ g369 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr96s0) (by decide)

def cell96s0 : ShortWindow.Cell := ⟨96,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g31) 7 true (edge ForkSavingsGroup5.g32) 2
    ForkSavingsGroup5.site096Labels ForkSavingsGroup5.site096Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed96s0)⟩

def g379 : Edges 17 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g380 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (2,12), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (8,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle25grade : Fin 17 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle25 : PortOrder.Middle (edge g380) 30 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g380) middle25grade 30 10 17 {3}
    [(2,3,false,0), (1,2,true,0), (12,2,true,0), (0,1,false,0), (14,12,true,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g380) (edge g8) middle25grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g381 : Edges 16 := [(1,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

theorem boundg381 : Universal (edge g381) 18 :=
  combine_pieces g381 g372 g367 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg372) (by exact @boundg367) (by decide) (by decide)

def g379p2 : Rule (edge g379) :=
  labelled_rule g379 g381 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg381) (by exact @boundg15) (by decide) (by decide)

def g382 : Edges 16 := [(2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,1), (11,12), (13,11), (13,14), (13,15)]

theorem boundg382 : Universal (edge g382) 20 :=
  combine_pieces g382 g376 g307 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 14 (by exact @boundg376) (by exact @boundg307) (by decide) (by decide)

def g379p1 : Rule (edge g379) :=
  labelled_rule g379 g15 g382 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg15) (by exact @boundg382) (by decide) (by decide)

theorem proofr97s1 : Universal (edge g379) 30 :=
  ScoreSeed.by_scores ([g379p2, g379p1] : List (Rule (edge g379))).get 30 12 19 (by decide) (PortOrder.turn_middle (D:=edge g379) (E:=edge g380) (by decide) middle25 (by decide))

theorem fixed97s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g37) 2 1 true) 30 :=
  SingleCatalog.placed _ g379 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr97s1) (by decide)

def cell97s1 : ShortWindow.Cell := ⟨97,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g36) 3 true (edge ForkSavingsGroup5.g37) 2
    ForkSavingsGroup5.site097Labels ForkSavingsGroup5.site097Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed97s1)⟩

theorem fixed98s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g37) 2 1 true) 30 :=
  SingleCatalog.placed _ g379 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr97s1) (by decide)

def cell98s1 : ShortWindow.Cell := ⟨98,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g36) 7 true (edge ForkSavingsGroup5.g37) 2
    ForkSavingsGroup5.site098Labels ForkSavingsGroup5.site098Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed98s1)⟩

def g383 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10), (8,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g384 : Edges 17 := [(1,0), (1,2), (1,12), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (9,8), (10,8), (11,8), (12,14), (13,12), (14,15), (14,16)]

def targetg383at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg383at30mid : PortOrder.Middle (edge g384) 30 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g384) targetg383at30grade 30 11 16 {14}
    [(12,14,false,0), (1,12,false,0), (0,1,true,0), (2,1,true,0), (7,0,false,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g384) (edge g8) targetg383at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g385 : Edges 16 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,12), (13,11), (14,13), (15,13)]

def g386 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

def g387 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,5), (8,7), (9,7)]

theorem boundg386 : Universal (edge g386) 10 :=
  LeafCertificates.relabel g386 g376 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg376) (by decide)

def g388 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

theorem boundg388 : Universal (edge g388) 8 :=
  LeafCertificates.relabel g388 g209 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg209) (by decide)

theorem boundg387 : Universal (edge g387) 11 :=
  combine_pieces g387 g388 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg388) (by exact @boundg4) (by decide) (by decide)

theorem boundg385 : Universal (edge g385) 17 :=
  combine_pieces g385 g386 g387 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 11 (by exact @boundg386) (by exact @boundg387) (by decide) (by decide)

def g383p1 : Rule (edge g383) :=
  labelled_rule g383 g385 g15 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg385) (by exact @boundg15) (by decide) (by decide)

def g389 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g390 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g391 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

noncomputable def middle26grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle26 : PortOrder.Middle (edge g390) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g390) middle26grade 18 8 9 {6}
    [(0,6,true,0), (8,6,false,0), (1,0,false,0), (9,8,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (10,8,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g390) (edge g8) middle26grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g392 : Edges 10 := [(1,0), (5,0), (5,6), (7,5), (8,7), (9,7)]

theorem boundg392 : Universal (edge g392) 10 :=
  combine_pieces g392 g260 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg260) (by exact @boundg10) (by decide) (by decide)

def g390p2 : Rule (edge g390) :=
  labelled_rule g390 g392 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg392) (by exact @boundg15) (by decide) (by decide)

def g393 : Edges 10 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

theorem boundg393 : Universal (edge g393) 12 :=
  combine_pieces g393 g246 g113 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg246) (by exact @boundg113) (by decide) (by decide)

def g390p1 : Rule (edge g390) :=
  labelled_rule g390 g15 g393 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg15) (by exact @boundg393) (by decide) (by decide)

def g394 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg394 : Universal (edge g394) 10 :=
  combine_pieces g394 g376 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    10 1 (by exact @boundg376) (by exact @boundg8) (by decide) (by decide)

def g390p6 : Rule (edge g390) :=
  labelled_rule g390 g5 g394 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg5) (by exact @boundg394) (by decide) (by decide)

theorem boundg390 : Universal (edge g390) 18 :=
  ScoreSeed.by_scores ([g390p2, g390p1, g390p6] : List (Rule (edge g390))).get 18 8 9 (by decide) middle26

theorem boundg391 : Universal (edge g391) 8 :=
  LeafCertificates.relabel g391 g388 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg388) (by decide)

theorem boundg389 : Universal (edge g389) 19 :=
  combine_pieces g389 g390 g391 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 8 (by exact @boundg390) (by exact @boundg391) (by decide) (by decide)

def g383p0 : Rule (edge g383) :=
  labelled_rule g383 g15 g389 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg15) (by exact @boundg389) (by decide) (by decide)

theorem targetg383at30 : Universal (edge g383) 30 :=
  ScoreSeed.by_scores ([g383p1, g383p0] : List (Rule (edge g383))).get 30 13 18 (by decide) (PortOrder.turn_middle (D:=edge g383) (E:=edge g384) (by decide) targetg383at30mid (by decide))

theorem fixed99s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g46) 1 1 false) 30 :=
  SingleCatalog.placed _ g383 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg383at30) (by decide)

def cell99s0 : ShortWindow.Cell := ⟨99,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g45) 7 true (edge ForkSavingsGroup5.g46) 1
    ForkSavingsGroup5.site099Labels ForkSavingsGroup5.site099Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed99s0)⟩

def cells : List ShortWindow.Cell := [cell80s1, cell80s0, cell81s0, cell81s1, cell82s0, cell82s1, cell83s1, cell83s0, cell84s0, cell84s1, cell85s0, cell85s1, cell86s0, cell87s0, cell87s1, cell88s0, cell89s0, cell88s1, cell89s1, cell90s0, cell91s0, cell90s1, cell91s1, cell92s0, cell93s0, cell94s0, cell92s1, cell93s1, cell94s1, cell96s0, cell97s1, cell98s1, cell99s0]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group4
