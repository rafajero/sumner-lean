import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group4
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 13 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g2 : Edges 4 := [(0,1), (0,2), (0,3)]

def g3 : Edges 7 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2)]

def g4 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg3 : Universal (edge g3) 9 :=
  LeafCertificates.relabel g3 PortBatch.g114 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg4 : Universal (edge g4) 8 :=
  LeafCertificates.relabel g4 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg1 : Universal (edge g1) 15 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 8 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 6 :=
  LeafCertificates.relabel g2 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 6 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g5 : Edges 3 := [(1,0), (2,0)]

def g6 : Edges 14 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11)]

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g7 : Edges 12 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11)]

def g8 : Edges 2 := []

def g9 : Edges 8 := [(0,1), (0,3), (3,4), (4,5), (4,6), (4,7)]

def g10 : Edges 3 := []

def g11 : Edges 7 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6)]

def g12 : Edges 1 := []

def g13 : Edges 3 := [(0,1), (0,2)]

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 g5 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg10 : Universal (edge g10) 3 :=
  LeafCertificates.relabel g10 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g11p3 : Rule (edge g11) :=
  labelled_rule g11 g13 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @boundg13) (by exact @boundg10) (by decide) (by decide)

def g14 : Edges 2 := [(0,1)]

theorem boundg14 : Universal (edge g14) 2 :=
  LeafCertificates.relabel g14 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g11p2 : Rule (edge g11) :=
  labelled_rule g11 g14 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    2 6 (by exact @boundg14) (by exact @boundg2) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 10 :=
  by_window ([g11p3, g11p2] : List (Rule (edge g11))).get 10 2 3 (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 1 :=
  LeafCertificates.relabel g12 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem boundg9 : Universal (edge g9) 10 :=
  combine_pieces g9 g11 g12 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g9 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g15 : Edges 11 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9), (7,10)]

def g16 : Edges 0 := []

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g9 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg9) (by exact @boundg8) (by decide) (by decide)

def g17 : Edges 10 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2), (6,7), (7,8), (7,9)]

def g18 : Edges 7 := [(0,1), (0,3), (3,4), (4,5), (4,6)]

def g19 : Edges 6 := [(0,1), (0,2), (2,3), (3,4), (3,5)]

def g20 : Edges 5 := [(1,2), (2,3), (2,4)]

theorem boundg16 : Universal (edge g16) 0 :=
  LeafCertificates.relabel g16 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg20 : Universal (edge g20) 5 :=
  LeafCertificates.relabel g20 PortBatch.g350 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g16 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg16) (by exact @boundg20) (by decide) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g14 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg14) (by exact @boundg13) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 8 :=
  by_window ([g19p0, g19p2] : List (Rule (edge g19))).get 8 0 4 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  combine_pieces g18 g19 g12 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg19) (by exact @boundg12) (by decide) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g18 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg18) (by exact @boundg8) (by decide) (by decide)

def g21 : Edges 9 := [(0,1), (0,5), (1,2), (2,4), (3,2), (5,6), (6,7), (6,8)]

def g22 : Edges 5 := [(0,1), (1,2), (2,3), (2,4)]

def g23 : Edges 3 := [(0,2), (1,0)]

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 PortBatch.g245 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg23 : Universal (edge g23) 3 :=
  LeafCertificates.relabel g23 PortPilot.g22 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g22 g23 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g18 g12 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg18) (by exact @boundg12) (by decide) (by decide)

def g24 : Edges 5 := [(0,1), (1,2), (2,4), (3,2)]

theorem boundg24 : Universal (edge g24) 5 :=
  LeafCertificates.relabel g24 PortPilot.g20 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g21p5 : Rule (edge g21) :=
  labelled_rule g21 g24 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 4 (by exact @boundg24) (by exact @boundg13) (by decide) (by decide)

def g25 : Edges 6 := [(0,1), (0,5), (1,2), (2,4), (3,2)]

def g26 : Edges 5 := [(0,1), (1,3), (2,1)]

theorem boundg26 : Universal (edge g26) 5 :=
  LeafCertificates.relabel g26 g20 ([3, 2, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g16 g26 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg16) (by exact @boundg26) (by decide) (by decide)

def g25p1 : Rule (edge g25) :=
  labelled_rule g25 g14 g23 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg23) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 7 :=
  by_window ([g25p0, g25p1] : List (Rule (edge g25))).get 7 0 3 (by decide) (by decide)

def g21p6 : Rule (edge g21) :=
  labelled_rule g21 g25 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    7 2 (by exact @boundg25) (by exact @boundg8) (by decide) (by decide)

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
  combine_pieces g29 g30 g12 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg30) (by exact @boundg12) (by decide) (by decide)

def g27p2 : Rule (edge g27) :=
  labelled_rule g27 g29 g12 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg29) (by exact @boundg12) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 9 :=
  by_window ([g27p1, g27p2] : List (Rule (edge g27))).get 9 4 1 (by decide) (by decide)

def g21p7 : Rule (edge g21) :=
  labelled_rule g21 g27 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7]).get
    9 0 (by exact @boundg27) (by exact @boundg16) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  by_window ([g21p1, g21p2, g21p5, g21p6, g21p7] : List (Rule (edge g21))).get 10 5 0 (by decide) (by decide)

def g17p4 : Rule (edge g17) :=
  labelled_rule g17 g21 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg21) (by exact @boundg16) (by decide) (by decide)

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
  labelled_rule g17 g32 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    7 4 (by exact @boundg32) (by exact @boundg13) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 12 :=
  by_window ([g17p2, g17p4, g17p1, g17p6] : List (Rule (edge g17))).get 12 6 0 (by decide) (by decide)

def g15p8 : Rule (edge g15) :=
  labelled_rule g15 g17 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9]).get
    12 0 (by exact @boundg17) (by exact @boundg16) (by decide) (by decide)

def g33 : Edges 6 := [(0,1), (1,2), (2,3), (2,4), (2,5)]

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 PortBatch.g119 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g33 g31 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg33) (by exact @boundg31) (by decide) (by decide)

def g15p6 : Rule (edge g15) :=
  labelled_rule g15 g32 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @boundg32) (by exact @boundg2) (by decide) (by decide)

def g34 : Edges 7 := [(0,1), (0,6), (1,2), (2,4), (2,5), (3,2)]

def g35 : Edges 4 := [(0,1), (0,3)]

theorem boundg35 : Universal (edge g35) 4 :=
  LeafCertificates.relabel g35 PortBatch.g550 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g35 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3]).get
    4 2 (by exact @boundg35) (by exact @boundg8) (by decide) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g14 g31 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg31) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 9 :=
  by_window ([g34p2, g34p1] : List (Rule (edge g34))).get 9 2 2 (by decide) (by decide)

def g15p7 : Rule (edge g15) :=
  labelled_rule g15 g34 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    9 3 (by exact @boundg34) (by exact @boundg10) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 14 :=
  by_window ([g15p2, g15p8, g15p1, g15p6, g15p7] : List (Rule (edge g15))).get 14 7 0 (by decide) (by decide)

def g7p4 : Rule (edge g7) :=
  labelled_rule g7 g15 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g36 : Edges 5 := [(0,2), (0,3), (0,4), (1,0)]

theorem boundg36 : Universal (edge g36) 7 :=
  LeafCertificates.relabel g36 PortPilot.g3 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g7p1 : Rule (edge g7) :=
  labelled_rule g7 g33 g36 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg33) (by exact @boundg36) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 17 :=
  by_window ([g7p2, g7p4, g7p1] : List (Rule (edge g7))).get 17 8 0 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 17 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    17 2 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g0p12 : Rule (edge g0) :=
  labelled_rule g0 g5 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 17 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  by_window ([g0p7, g0p12] : List (Rule (edge g0))).get 32 4 6 (by decide) (by decide)

theorem fixed80s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g83) 7 2 false) 32 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def cell80s1 : ShortWindow.Cell := ⟨80,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 8 false (edge ForkSavingsGroup4.g83) 7
    ForkSavingsGroup4.site080Labels ForkSavingsGroup4.site080Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed80s0)⟩

def g37 : Edges 18 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g38 : Edges 13 := [(0,1), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g39 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg39 : Universal (edge g39) 8 :=
  LeafCertificates.relabel g39 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg38 : Universal (edge g38) 15 :=
  combine_pieces g38 g3 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 8 (by exact @boundg3) (by exact @boundg39) (by decide) (by decide)

def g37p7 : Rule (edge g37) :=
  labelled_rule g37 g38 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 6 (by exact @boundg38) (by exact @boundg2) (by decide) (by decide)

def g37p12 : Rule (edge g37) :=
  labelled_rule g37 g13 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 17 (by exact @boundg13) (by exact @boundg6) (by decide) (by decide)

theorem targetg37at32 : Universal (edge g37) 32 :=
  by_window ([g37p7, g37p12] : List (Rule (edge g37))).get 32 4 6 (by decide) (by decide)

theorem fixed80s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g83) 7 2 true) 32 :=
  SingleCatalog.placed _ g37 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg37at32) (by decide)

def cell80s0 : ShortWindow.Cell := ⟨80,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 8 false (edge ForkSavingsGroup4.g83) 7
    ForkSavingsGroup4.site080Labels ForkSavingsGroup4.site080Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed80s1)⟩

def g40 : Edges 18 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g41 : Edges 14 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7), (8,3), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g42 : Edges 13 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g43 : Edges 6 := [(1,0), (2,3), (2,4), (2,5)]

theorem boundg43 : Universal (edge g43) 6 :=
  LeafCertificates.relabel g43 PortPilot.g39 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g4 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg4) (by exact @boundg43) (by decide) (by decide)

def g44 : Edges 9 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6)]

def g45 : Edges 7 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6)]

theorem boundg45 : Universal (edge g45) 10 :=
  LeafCertificates.relabel g45 PendantCases.g35 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

theorem boundg44 : Universal (edge g44) 10 :=
  combine_pieces g44 g45 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg45) (by exact @boundg8) (by decide) (by decide)

def g42p7 : Rule (edge g42) :=
  labelled_rule g42 g5 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg5) (by exact @boundg44) (by decide) (by decide)

def g46 : Edges 10 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9)]

def g46p2 : Rule (edge g46) :=
  labelled_rule g46 g13 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg43) (by decide) (by decide)

def g46p7 : Rule (edge g46) :=
  labelled_rule g46 g16 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg16) (by exact @boundg44) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 14 :=
  by_window ([g46p2, g46p7] : List (Rule (edge g46))).get 14 0 6 (by decide) (by decide)

def g42p10 : Rule (edge g42) :=
  labelled_rule g42 g8 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg8) (by exact @boundg46) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 18 :=
  by_window ([g42p2, g42p7, g42p10] : List (Rule (edge g42))).get 18 2 6 (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 18 :=
  combine_pieces g41 g42 g12 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 1 (by exact @boundg42) (by exact @boundg12) (by decide) (by decide)

def g40p2 : Rule (edge g40) :=
  labelled_rule g40 g10 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 18 (by exact @boundg10) (by exact @boundg41) (by decide) (by decide)

def g47 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g48 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2)]

theorem boundg48 : Universal (edge g48) 9 :=
  LeafCertificates.relabel g48 g3 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg47 : Universal (edge g47) 13 :=
  combine_pieces g47 g48 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

def g40p7 : Rule (edge g40) :=
  labelled_rule g40 g4 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg4) (by exact @boundg47) (by decide) (by decide)

theorem targetg40at32 : Universal (edge g40) 32 :=
  by_window ([g40p2, g40p7] : List (Rule (edge g40))).get 32 3 13 (by decide) (by decide)

theorem fixed81s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g108) 7 2 false) 32 :=
  SingleCatalog.placed _ g40 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg40at32) (by decide)

def cell81s0 : ShortWindow.Cell := ⟨81,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 12 true (edge ForkSavingsGroup4.g108) 7
    ForkSavingsGroup4.site081Labels ForkSavingsGroup4.site081Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed81s0)⟩

def g49 : Edges 18 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g50 : Edges 14 := [(1,0), (3,0), (3,4), (4,5), (4,6), (4,7), (8,3), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g51 : Edges 13 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g39 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg39) (by exact @boundg43) (by decide) (by decide)

def g51p7 : Rule (edge g51) :=
  labelled_rule g51 g13 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg13) (by exact @boundg44) (by decide) (by decide)

def g52 : Edges 12 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9)]

theorem boundg52 : Universal (edge g52) 14 :=
  combine_pieces g52 g46 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    14 2 (by exact @boundg46) (by exact @boundg8) (by decide) (by decide)

def g51p10 : Rule (edge g51) :=
  labelled_rule g51 g16 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg16) (by exact @boundg52) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 18 :=
  by_window ([g51p2, g51p7, g51p10] : List (Rule (edge g51))).get 18 0 6 (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 18 :=
  combine_pieces g50 g51 g12 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 1 (by exact @boundg51) (by exact @boundg12) (by decide) (by decide)

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g10 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 18 (by exact @boundg10) (by exact @boundg50) (by decide) (by decide)

def g49p7 : Rule (edge g49) :=
  labelled_rule g49 g39 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg39) (by exact @boundg47) (by decide) (by decide)

theorem targetg49at32 : Universal (edge g49) 32 :=
  by_window ([g49p2, g49p7] : List (Rule (edge g49))).get 32 3 13 (by decide) (by decide)

theorem fixed81s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g108) 7 2 true) 32 :=
  SingleCatalog.placed _ g49 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg49at32) (by decide)

def cell81s1 : ShortWindow.Cell := ⟨81,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g82) 12 true (edge ForkSavingsGroup4.g108) 7
    ForkSavingsGroup4.site081Labels ForkSavingsGroup4.site081Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed81s1)⟩

def g53 : Edges 18 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g54 : Edges 14 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g55 : Edges 13 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g56 : Edges 12 := [(1,0), (2,0), (6,2), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g57 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g58 : Edges 5 := [(1,0), (2,0)]

theorem boundg58 : Universal (edge g58) 5 :=
  LeafCertificates.relabel g58 PendantCases.g701 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PendantCases.boundg701) (by decide)

def g57p3 : Rule (edge g57) :=
  labelled_rule g57 g5 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg58) (by decide) (by decide)

def g59 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g60 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg60 : Universal (edge g60) 5 :=
  PortSmall.certified g60 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g59p4 : Rule (edge g59) :=
  labelled_rule g59 g60 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg60) (by exact @boundg16) (by decide) (by decide)

def g61 : Edges 2 := [(1,0)]

theorem boundg61 : Universal (edge g61) 2 :=
  LeafCertificates.relabel g61 g14 ([1, 0]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

def g59p2 : Rule (edge g59) :=
  labelled_rule g59 g13 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg13) (by exact @boundg61) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 8 :=
  by_window ([g59p4, g59p2] : List (Rule (edge g59))).get 8 4 0 (by decide) (by decide)

def g57p6 : Rule (edge g57) :=
  labelled_rule g57 g8 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg8) (by exact @boundg59) (by decide) (by decide)

def g62 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (7,6)]

def g62p3 : Rule (edge g62) :=
  labelled_rule g62 g61 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg61) (by exact @boundg58) (by decide) (by decide)

def g63 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (5,2), (6,5)]

def g64 : Edges 4 := [(1,0)]

theorem boundg64 : Universal (edge g64) 4 :=
  LeafCertificates.relabel g64 PortPilot.g63 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g63p2 : Rule (edge g63) :=
  labelled_rule g63 g61 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg61) (by exact @boundg64) (by decide) (by decide)

def g65 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg65 : Universal (edge g65) 7 :=
  LeafCertificates.relabel g65 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g63p5 : Rule (edge g63) :=
  labelled_rule g63 g12 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0]).get
    1 7 (by exact @boundg12) (by exact @boundg65) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 9 :=
  by_window ([g63p2, g63p5] : List (Rule (edge g63))).get 9 1 4 (by decide) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g16 g63 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg16) (by exact @boundg63) (by decide) (by decide)

def g62p6 : Rule (edge g62) :=
  labelled_rule g62 g12 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg12) (by exact @boundg59) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 10 :=
  by_window ([g62p3, g62p1, g62p6] : List (Rule (edge g62))).get 10 0 5 (by decide) (by decide)

def g57p7 : Rule (edge g57) :=
  labelled_rule g57 g16 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg16) (by exact @boundg62) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 12 :=
  by_window ([g57p3, g57p6, g57p7] : List (Rule (edge g57))).get 12 0 5 (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 12 :=
  combine_pieces g56 g57 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg57) (by exact @boundg10) (by decide) (by decide)

def g55p3 : Rule (edge g55) :=
  labelled_rule g55 g56 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg56) (by exact @boundg16) (by decide) (by decide)

def g66 : Edges 6 := [(1,0), (3,2), (4,2), (5,2)]

theorem boundg66 : Universal (edge g66) 6 :=
  LeafCertificates.relabel g66 g43 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg43) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g4 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg4) (by exact @boundg66) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 18 :=
  by_window ([g55p3, g55p2] : List (Rule (edge g55))).get 18 8 0 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 18 :=
  combine_pieces g54 g55 g12 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 1 (by exact @boundg55) (by exact @boundg12) (by decide) (by decide)

def g53p2 : Rule (edge g53) :=
  labelled_rule g53 g10 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 18 (by exact @boundg10) (by exact @boundg54) (by decide) (by decide)

def g67 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

def g68 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg68 : Universal (edge g68) 6 :=
  LeafCertificates.relabel g68 g2 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg2) (by decide)

theorem boundg67 : Universal (edge g67) 13 :=
  combine_pieces g67 g48 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg48) (by exact @boundg68) (by decide) (by decide)

def g53p7 : Rule (edge g53) :=
  labelled_rule g53 g4 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg4) (by exact @boundg67) (by decide) (by decide)

theorem targetg53at32 : Universal (edge g53) 32 :=
  by_window ([g53p2, g53p7] : List (Rule (edge g53))).get 32 3 13 (by decide) (by decide)

theorem fixed82s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g122) 7 2 false) 32 :=
  SingleCatalog.placed _ g53 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg53at32) (by decide)

def cell82s0 : ShortWindow.Cell := ⟨82,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g121) 12 true (edge ForkSavingsGroup4.g122) 7
    ForkSavingsGroup4.site082Labels ForkSavingsGroup4.site082Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed82s0)⟩

def g69 : Edges 18 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g70 : Edges 14 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g71 : Edges 13 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g72 : Edges 12 := [(1,0), (2,0), (6,2), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g73 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g74 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

theorem boundg74 : Universal (edge g74) 8 :=
  combine_pieces g74 g59 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg59) (by exact @boundg8) (by decide) (by decide)

def g73p6 : Rule (edge g73) :=
  labelled_rule g73 g16 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg16) (by exact @boundg74) (by decide) (by decide)

def g73p3 : Rule (edge g73) :=
  labelled_rule g73 g13 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg13) (by exact @boundg58) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 12 :=
  by_window ([g73p6, g73p3] : List (Rule (edge g73))).get 12 0 5 (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 12 :=
  combine_pieces g72 g73 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg73) (by exact @boundg10) (by decide) (by decide)

def g71p3 : Rule (edge g71) :=
  labelled_rule g71 g72 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg72) (by exact @boundg16) (by decide) (by decide)

def g71p2 : Rule (edge g71) :=
  labelled_rule g71 g39 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg39) (by exact @boundg66) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 18 :=
  by_window ([g71p3, g71p2] : List (Rule (edge g71))).get 18 8 0 (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 18 :=
  combine_pieces g70 g71 g12 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 1 (by exact @boundg71) (by exact @boundg12) (by decide) (by decide)

def g69p2 : Rule (edge g69) :=
  labelled_rule g69 g10 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 18 (by exact @boundg10) (by exact @boundg70) (by decide) (by decide)

def g69p7 : Rule (edge g69) :=
  labelled_rule g69 g39 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg39) (by exact @boundg67) (by decide) (by decide)

theorem targetg69at32 : Universal (edge g69) 32 :=
  by_window ([g69p2, g69p7] : List (Rule (edge g69))).get 32 3 13 (by decide) (by decide)

theorem fixed82s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g122) 7 2 true) 32 :=
  SingleCatalog.placed _ g69 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg69at32) (by decide)

def cell82s1 : ShortWindow.Cell := ⟨82,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g121) 12 true (edge ForkSavingsGroup4.g122) 7
    ForkSavingsGroup4.site082Labels ForkSavingsGroup4.site082Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed82s1)⟩

def g75 : Edges 18 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g76 : Edges 13 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g77 : Edges 7 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6)]

theorem boundg77 : Universal (edge g77) 10 :=
  LeafCertificates.relabel g77 PortBatch.g298 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem boundg76 : Universal (edge g76) 15 :=
  combine_pieces g76 g77 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg77) (by exact @boundg4) (by decide) (by decide)

def g75p7 : Rule (edge g75) :=
  labelled_rule g75 g76 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 6 (by exact @boundg76) (by exact @boundg2) (by decide) (by decide)

def g78 : Edges 17 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g79 : Edges 12 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (9,7), (10,9), (11,9)]

def g80 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg80 : Universal (edge g80) 6 :=
  LeafCertificates.relabel g80 g22 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg22) (by decide)

theorem boundg79 : Universal (edge g79) 13 :=
  combine_pieces g79 g77 g80 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 6 (by exact @boundg77) (by exact @boundg80) (by decide) (by decide)

def g78p7 : Rule (edge g78) :=
  labelled_rule g78 g79 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 6 (by exact @boundg79) (by exact @boundg2) (by decide) (by decide)

def g81 : Edges 13 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9), (10,8), (11,10), (12,10)]

def g81p7 : Rule (edge g81) :=
  labelled_rule g81 g79 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg79) (by exact @boundg16) (by decide) (by decide)

def g82 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g83 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g84 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg84 : Universal (edge g84) 4 :=
  LeafCertificates.relabel g84 PortBatch.g8 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g82p4 : Rule (edge g82) :=
  labelled_rule g82 g8 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg84) (by decide) (by decide)

def g85 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (5,4)]

def g86 : Edges 3 := [(0,1)]

theorem boundg86 : Universal (edge g86) 3 :=
  LeafCertificates.relabel g86 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g61 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg61) (by exact @boundg86) (by decide) (by decide)

def g85p4 : Rule (edge g85) :=
  labelled_rule g85 g12 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg12) (by exact @boundg84) (by decide) (by decide)

def g87 : Edges 5 := [(0,1), (2,1), (2,3), (4,2)]

theorem boundg87 : Universal (edge g87) 5 :=
  LeafCertificates.relabel g87 PortBatch.g314 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g85p5 : Rule (edge g85) :=
  labelled_rule g85 g16 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg16) (by exact @boundg87) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 6 :=
  by_window ([g85p2, g85p4, g85p5] : List (Rule (edge g85))).get 6 0 3 (by decide) (by decide)

def g82p5 : Rule (edge g82) :=
  labelled_rule g82 g16 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg16) (by exact @boundg85) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 8 :=
  by_window ([g82p4, g82p5] : List (Rule (edge g82))).get 8 0 4 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 8 :=
  LeafCertificates.relabel g83 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g82 g83 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 8 (by exact @boundg82) (by exact @boundg83) (by decide) (by decide)

def g88 : Edges 8 := [(0,1), (0,2), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g89 : Edges 4 := []

def g90 : Edges 7 := [(0,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg90 : Universal (edge g90) 7 :=
  LeafCertificates.relabel g90 PortBatch.g257 ([5, 6, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g90 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg90) (by exact @boundg16) (by decide) (by decide)

def g91 : Edges 4 := [(0,1), (0,2)]

theorem boundg91 : Universal (edge g91) 4 :=
  LeafCertificates.relabel g91 g35 ([0, 1, 3, 2]).get false (by decide) (by decide) (by exact @boundg35) (by decide)

def g88p3 : Rule (edge g88) :=
  labelled_rule g88 g5 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg5) (by exact @boundg91) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 11 :=
  by_window ([g88p2, g88p3] : List (Rule (edge g88))).get 11 4 0 (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 4 :=
  LeafCertificates.relabel g89 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g88 g89 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg88) (by exact @boundg89) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 19 :=
  by_window ([g81p7, g81p1, g81p2] : List (Rule (edge g81))).get 19 8 0 (by decide) (by decide)

def g78p8 : Rule (edge g78) :=
  labelled_rule g78 g81 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 3 (by exact @boundg81) (by exact @boundg10) (by decide) (by decide)

def g92 : Edges 16 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (11,7), (11,12), (13,11), (14,13), (15,13)]

def g92p7 : Rule (edge g92) :=
  labelled_rule g92 g79 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 4 (by exact @boundg79) (by exact @boundg13) (by decide) (by decide)

def g92p8 : Rule (edge g92) :=
  labelled_rule g92 g81 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 2 (by exact @boundg81) (by exact @boundg8) (by decide) (by decide)

def g93 : Edges 15 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (10,7), (10,11), (12,10), (13,12), (14,12)]

def g93p7 : Rule (edge g93) :=
  labelled_rule g93 g79 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 2 (by exact @boundg79) (by exact @boundg14) (by decide) (by decide)

def g94 : Edges 9 := [(0,1), (1,2), (2,3), (4,1), (4,5), (6,4), (7,6), (8,6)]

def g95 : Edges 6 := [(1,2), (3,1), (4,3), (5,3)]

theorem boundg95 : Universal (edge g95) 6 :=
  LeafCertificates.relabel g95 PortBatch.g306 ([5, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g94p1 : Rule (edge g94) :=
  labelled_rule g94 g95 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 2 (by exact @boundg95) (by exact @boundg14) (by decide) (by decide)

def g96 : Edges 5 := [(0,1), (1,2), (2,3)]

theorem boundg96 : Universal (edge g96) 5 :=
  LeafCertificates.relabel g96 PortPilot.g32 ([4, 0, 1, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg32) (by decide)

def g94p4 : Rule (edge g94) :=
  labelled_rule g94 g5 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg96) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 11 :=
  by_window ([g94p1, g94p4] : List (Rule (edge g94))).get 11 4 2 (by decide) (by decide)

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g94 g83 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 8 (by exact @boundg94) (by exact @boundg83) (by decide) (by decide)

def g97 : Edges 14 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (9,7), (9,10), (11,9), (12,11), (13,11)]

def g97p7 : Rule (edge g97) :=
  labelled_rule g97 g79 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg79) (by exact @boundg12) (by decide) (by decide)

def g98 : Edges 8 := [(0,1), (1,2), (3,1), (3,4), (5,3), (6,5), (7,5)]

def g99 : Edges 5 := [(0,1), (1,2), (3,1), (3,4)]

theorem boundg99 : Universal (edge g99) 5 :=
  LeafCertificates.relabel g99 g87 ([3, 2, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg87) (by decide)

def g98p5 : Rule (edge g98) :=
  labelled_rule g98 g8 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg8) (by exact @boundg99) (by decide) (by decide)

def g100 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (5,4), (6,4)]

def g101 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg101 : Universal (edge g101) 4 :=
  LeafCertificates.relabel g101 PortPilot.g29 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g100p4 : Rule (edge g100) :=
  labelled_rule g100 g8 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg101) (by decide) (by decide)

def g102 : Edges 6 := [(0,1), (2,0), (2,3), (4,2), (5,4)]

def g102p2 : Rule (edge g102) :=
  labelled_rule g102 g61 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg61) (by exact @boundg86) (by decide) (by decide)

def g102p4 : Rule (edge g102) :=
  labelled_rule g102 g12 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg12) (by exact @boundg101) (by decide) (by decide)

def g103 : Edges 5 := [(0,1), (2,0), (2,3), (4,2)]

theorem boundg103 : Universal (edge g103) 5 :=
  LeafCertificates.relabel g103 g24 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

def g102p5 : Rule (edge g102) :=
  labelled_rule g102 g16 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg16) (by exact @boundg103) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 6 :=
  by_window ([g102p2, g102p4, g102p5] : List (Rule (edge g102))).get 6 0 3 (by decide) (by decide)

def g100p5 : Rule (edge g100) :=
  labelled_rule g100 g16 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg16) (by exact @boundg102) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 8 :=
  by_window ([g100p4, g100p5] : List (Rule (edge g100))).get 8 0 4 (by decide) (by decide)

def g98p0 : Rule (edge g98) :=
  labelled_rule g98 g16 g100 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg16) (by exact @boundg100) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 10 :=
  by_window ([g98p5, g98p0] : List (Rule (edge g98))).get 10 0 5 (by decide) (by decide)

def g97p1 : Rule (edge g97) :=
  labelled_rule g97 g98 g83 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 8 (by exact @boundg98) (by exact @boundg83) (by decide) (by decide)

def g104 : Edges 9 := [(0,1), (0,2), (2,3), (4,2), (4,5), (6,4), (7,6), (8,6)]

def g105 : Edges 8 := [(1,2), (3,1), (3,4), (5,3), (6,5), (7,5)]

theorem boundg105 : Universal (edge g105) 8 :=
  combine_pieces g105 g100 g12 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg100) (by exact @boundg12) (by decide) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g16 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg16) (by exact @boundg105) (by decide) (by decide)

def g106 : Edges 5 := [(0,1), (0,2), (2,3)]

theorem boundg106 : Universal (edge g106) 5 :=
  LeafCertificates.relabel g106 PortBatch.g518 ([1, 2, 0, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g104p4 : Rule (edge g104) :=
  labelled_rule g104 g5 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg106) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 12 :=
  by_window ([g104p0, g104p4] : List (Rule (edge g104))).get 12 0 5 (by decide) (by decide)

def g97p2 : Rule (edge g97) :=
  labelled_rule g97 g104 g89 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg104) (by exact @boundg89) (by decide) (by decide)

def g97p8 : Rule (edge g97) :=
  labelled_rule g97 g81 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg81) (by exact @boundg16) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 20 :=
  by_window ([g97p7, g97p1, g97p2, g97p8] : List (Rule (edge g97))).get 20 10 0 (by decide) (by decide)

def g93p9 : Rule (edge g93) :=
  labelled_rule g93 g97 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg97) (by exact @boundg16) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 22 :=
  by_window ([g93p7, g93p1, g93p9] : List (Rule (edge g93))).get 22 11 0 (by decide) (by decide)

def g92p9 : Rule (edge g92) :=
  labelled_rule g92 g93 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg93) (by exact @boundg16) (by decide) (by decide)

def g107 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (5,1), (5,6), (7,5), (8,7), (9,7)]

def g107p1 : Rule (edge g107) :=
  labelled_rule g107 g95 g13 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg95) (by exact @boundg13) (by decide) (by decide)

def g108 : Edges 6 := [(0,1), (1,2), (2,3), (2,4)]

theorem boundg108 : Universal (edge g108) 6 :=
  LeafCertificates.relabel g108 g95 ([2, 1, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg95) (by decide)

def g107p5 : Rule (edge g107) :=
  labelled_rule g107 g5 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg5) (by exact @boundg108) (by decide) (by decide)

def g109 : Edges 7 := [(0,1), (1,2), (2,3), (2,4), (5,1), (5,6)]

theorem boundg109 : Universal (edge g109) 8 :=
  LeafCertificates.relabel g109 g82 ([3, 2, 4, 5, 6, 1, 0]).get true (by decide) (by decide) (by exact @boundg82) (by decide)

def g107p7 : Rule (edge g107) :=
  labelled_rule g107 g8 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg8) (by exact @boundg109) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 12 :=
  by_window ([g107p1, g107p5, g107p7] : List (Rule (edge g107))).get 12 2 4 (by decide) (by decide)

def g92p1 : Rule (edge g92) :=
  labelled_rule g92 g107 g83 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 8 (by exact @boundg107) (by exact @boundg83) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 24 :=
  by_window ([g92p7, g92p8, g92p9, g92p1] : List (Rule (edge g92))).get 24 12 0 (by decide) (by decide)

def g78p9 : Rule (edge g78) :=
  labelled_rule g78 g92 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg92) (by exact @boundg16) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 27 :=
  by_window ([g78p7, g78p8, g78p9] : List (Rule (edge g78))).get 27 13 0 (by decide) (by decide)

def g75p13 : Rule (edge g75) :=
  labelled_rule g75 g78 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inr ()), .inl 13, .inl 14, .inl 15, .inl 16]).get
    27 0 (by exact @boundg78) (by exact @boundg16) (by decide) (by decide)

def g110 : Edges 13 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g111 : Edges 8 := [(0,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg111 : Universal (edge g111) 8 :=
  combine_pieces g111 g4 g14 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g111 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 6 (by exact @boundg111) (by exact @boundg2) (by decide) (by decide)

def g112 : Edges 9 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6)]

theorem boundg112 : Universal (edge g112) 10 :=
  combine_pieces g112 g11 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg11) (by exact @boundg8) (by decide) (by decide)

def g110p7 : Rule (edge g110) :=
  labelled_rule g110 g5 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg5) (by exact @boundg112) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 19 :=
  by_window ([g110p2, g110p7] : List (Rule (edge g110))).get 19 4 6 (by decide) (by decide)

def g75p2 : Rule (edge g75) :=
  labelled_rule g75 g110 g89 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 4 (by exact @boundg110) (by exact @boundg89) (by decide) (by decide)

theorem proofr83s0 : Universal (edge g75) 32 :=
  by_window ([g75p7, g75p13, g75p2] : List (Rule (edge g75))).get 32 15 0 (by decide) (by decide)

theorem fixed83s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g137) 7 2 false) 32 :=
  SingleCatalog.placed _ g75 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr83s0) (by decide)

def cell83s1 : ShortWindow.Cell := ⟨83,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 8 false (edge ForkSavingsGroup4.g137) 7
    ForkSavingsGroup4.site083Labels ForkSavingsGroup4.site083Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed83s0)⟩

def g113 : Edges 18 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g114 : Edges 13 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg114 : Universal (edge g114) 15 :=
  combine_pieces g114 g77 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg77) (by exact @boundg39) (by decide) (by decide)

def g113p7 : Rule (edge g113) :=
  labelled_rule g113 g114 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 6 (by exact @boundg114) (by exact @boundg2) (by decide) (by decide)

def g115 : Edges 17 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (15,16)]

def g116 : Edges 12 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,7), (10,11)]

def g117 : Edges 5 := [(0,1), (0,2), (3,0), (3,4)]

theorem boundg117 : Universal (edge g117) 5 :=
  LeafCertificates.relabel g117 PortBatch.g358 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg116 : Universal (edge g116) 12 :=
  combine_pieces g116 g77 g117 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 5 (by exact @boundg77) (by exact @boundg117) (by decide) (by decide)

def g115p7 : Rule (edge g115) :=
  labelled_rule g115 g116 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 6 (by exact @boundg116) (by exact @boundg2) (by decide) (by decide)

def g118 : Edges 13 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9), (8,10), (11,8), (11,12)]

def g118p7 : Rule (edge g118) :=
  labelled_rule g118 g116 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg116) (by exact @boundg16) (by decide) (by decide)

def g119 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6)]

def g120 : Edges 4 := [(0,1)]

theorem boundg120 : Universal (edge g120) 4 :=
  LeafCertificates.relabel g120 g64 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg64) (by decide)

def g119p2 : Rule (edge g119) :=
  labelled_rule g119 g14 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg120) (by decide) (by decide)

def g121 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (4,5)]

def g121p1 : Rule (edge g121) :=
  labelled_rule g121 g14 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg10) (by decide) (by decide)

def g122 : Edges 5 := [(1,0), (1,2), (1,3)]

theorem boundg122 : Universal (edge g122) 6 :=
  LeafCertificates.relabel g122 PortBatch.g446 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g121p4 : Rule (edge g121) :=
  labelled_rule g121 g16 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 6 (by exact @boundg16) (by exact @boundg122) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 8 :=
  by_window ([g121p1, g121p4] : List (Rule (edge g121))).get 8 0 3 (by decide) (by decide)

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g16 g121 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg16) (by exact @boundg121) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 10 :=
  by_window ([g119p2, g119p0] : List (Rule (edge g119))).get 10 0 4 (by decide) (by decide)

def g118p1 : Rule (edge g118) :=
  labelled_rule g118 g119 g83 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg119) (by exact @boundg83) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 20 :=
  by_window ([g118p7, g118p1] : List (Rule (edge g118))).get 20 10 0 (by decide) (by decide)

def g115p8 : Rule (edge g115) :=
  labelled_rule g115 g118 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg118) (by exact @boundg10) (by decide) (by decide)

def g123 : Edges 16 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (11,7), (11,12), (11,13), (14,11), (14,15)]

def g123p7 : Rule (edge g123) :=
  labelled_rule g123 g116 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 4 (by exact @boundg116) (by exact @boundg13) (by decide) (by decide)

def g123p8 : Rule (edge g123) :=
  labelled_rule g123 g118 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @boundg118) (by exact @boundg8) (by decide) (by decide)

def g124 : Edges 15 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (11,7), (11,12), (13,11), (13,14)]

def g125 : Edges 11 := [(0,1), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (9,7), (9,10)]

theorem boundg125 : Universal (edge g125) 11 :=
  combine_pieces g125 g77 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg77) (by exact @boundg101) (by decide) (by decide)

def g124p7 : Rule (edge g124) :=
  labelled_rule g124 g125 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 4 (by exact @boundg125) (by exact @boundg13) (by decide) (by decide)

def g126 : Edges 14 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (6,7), (7,8), (7,9), (10,6), (10,11), (12,10), (12,13)]

def g127 : Edges 10 := [(0,1), (1,2), (2,3), (2,4), (2,5), (6,7), (8,6), (8,9)]

theorem boundg127 : Universal (edge g127) 10 :=
  combine_pieces g127 g33 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg33) (by exact @boundg101) (by decide) (by decide)

def g126p6 : Rule (edge g126) :=
  labelled_rule g126 g127 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 4 (by exact @boundg127) (by exact @boundg13) (by decide) (by decide)

def g128 : Edges 13 := [(0,1), (0,5), (1,2), (2,3), (2,4), (5,6), (6,7), (6,8), (9,5), (9,10), (11,9), (11,12)]

def g129 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (5,6), (7,5), (7,8)]

theorem boundg129 : Universal (edge g129) 9 :=
  combine_pieces g129 g22 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg22) (by exact @boundg101) (by decide) (by decide)

def g128p5 : Rule (edge g128) :=
  labelled_rule g128 g129 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 4 (by exact @boundg129) (by exact @boundg13) (by decide) (by decide)

def g130 : Edges 10 := [(0,1), (0,2), (2,3), (3,4), (3,5), (6,2), (6,7), (8,6), (8,9)]

def g131 : Edges 6 := [(0,1), (2,3), (4,2), (4,5)]

theorem boundg131 : Universal (edge g131) 6 :=
  LeafCertificates.relabel g131 PortPilot.g82 ([4, 5, 0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g130p2 : Rule (edge g130) :=
  labelled_rule g130 g131 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @boundg131) (by exact @boundg13) (by decide) (by decide)

def g132 : Edges 9 := [(0,1), (1,2), (2,3), (2,4), (5,1), (5,6), (7,5), (7,8)]

def g132p5 : Rule (edge g132) :=
  labelled_rule g132 g14 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg14) (by exact @boundg108) (by decide) (by decide)

def g133 : Edges 5 := [(1,2), (3,1), (3,4)]

theorem boundg133 : Universal (edge g133) 5 :=
  LeafCertificates.relabel g133 g106 ([4, 2, 3, 0, 1]).get false (by decide) (by decide) (by exact @boundg106) (by decide)

def g132p1 : Rule (edge g132) :=
  labelled_rule g132 g133 g13 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @boundg133) (by exact @boundg13) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 11 :=
  by_window ([g132p5, g132p1] : List (Rule (edge g132))).get 11 2 4 (by decide) (by decide)

def g130p1 : Rule (edge g130) :=
  labelled_rule g130 g132 g16 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg132) (by exact @boundg16) (by decide) (by decide)

def g134 : Edges 7 := [(0,1), (0,2), (3,2), (3,4), (5,3), (5,6)]

def g135 : Edges 6 := [(2,1), (2,3), (4,2), (4,5)]

theorem boundg135 : Universal (edge g135) 6 :=
  LeafCertificates.relabel g135 PendantCorners61.g89 ([3, 4, 0, 5, 1, 2]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg89) (by decide)

def g134p0 : Rule (edge g134) :=
  labelled_rule g134 g16 g135 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg16) (by exact @boundg135) (by decide) (by decide)

def g134p3 : Rule (edge g134) :=
  labelled_rule g134 g14 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg91) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 8 :=
  by_window ([g134p0, g134p3] : List (Rule (edge g134))).get 8 0 4 (by decide) (by decide)

def g130p3 : Rule (edge g130) :=
  labelled_rule g130 g134 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg134) (by exact @boundg8) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 13 :=
  by_window ([g130p2, g130p1, g130p3] : List (Rule (edge g130))).get 13 6 0 (by decide) (by decide)

def g128p2 : Rule (edge g128) :=
  labelled_rule g128 g130 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg130) (by exact @boundg8) (by decide) (by decide)

def g136 : Edges 12 := [(0,1), (0,4), (1,2), (2,3), (4,5), (5,6), (5,7), (8,4), (8,9), (10,8), (10,11)]

def g137 : Edges 8 := [(0,1), (1,2), (2,3), (4,5), (6,4), (6,7)]

theorem boundg137 : Universal (edge g137) 8 :=
  combine_pieces g137 g28 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg28) (by exact @boundg101) (by decide) (by decide)

def g136p4 : Rule (edge g136) :=
  labelled_rule g136 g137 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 4 (by exact @boundg137) (by exact @boundg13) (by decide) (by decide)

def g136p1 : Rule (edge g136) :=
  labelled_rule g136 g132 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 2 (by exact @boundg132) (by exact @boundg14) (by decide) (by decide)

def g138 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (4,5), (4,6), (7,3), (7,8), (9,7), (9,10)]

def g139 : Edges 7 := [(0,1), (1,2), (3,4), (5,3), (5,6)]

def g140 : Edges 3 := [(0,1), (1,2)]

theorem boundg140 : Universal (edge g140) 3 :=
  LeafCertificates.relabel g140 g23 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

theorem boundg139 : Universal (edge g139) 7 :=
  combine_pieces g139 g140 g101 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    3 4 (by exact @boundg140) (by exact @boundg101) (by decide) (by decide)

def g138p3 : Rule (edge g138) :=
  labelled_rule g138 g139 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @boundg139) (by exact @boundg13) (by decide) (by decide)

def g138p1 : Rule (edge g138) :=
  labelled_rule g138 g132 g12 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @boundg132) (by exact @boundg12) (by decide) (by decide)

def g138p2 : Rule (edge g138) :=
  labelled_rule g138 g130 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg130) (by exact @boundg16) (by decide) (by decide)

def g141 : Edges 8 := [(0,1), (0,3), (1,2), (4,3), (4,5), (6,4), (6,7)]

def g142 : Edges 7 := [(0,1), (3,2), (3,4), (5,3), (5,6)]

def g143 : Edges 5 := [(1,0), (1,2), (3,1), (3,4)]

theorem boundg143 : Universal (edge g143) 5 :=
  LeafCertificates.relabel g143 g117 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg117) (by decide)

theorem boundg142 : Universal (edge g142) 7 :=
  combine_pieces g142 g14 g143 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    2 5 (by exact @boundg14) (by exact @boundg143) (by decide) (by decide)

def g141p0 : Rule (edge g141) :=
  labelled_rule g141 g16 g142 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg16) (by exact @boundg142) (by decide) (by decide)

def g144 : Edges 5 := [(0,1), (0,3), (1,2)]

theorem boundg144 : Universal (edge g144) 5 :=
  LeafCertificates.relabel g144 g133 ([3, 1, 2, 4, 0]).get false (by decide) (by decide) (by exact @boundg133) (by decide)

def g141p4 : Rule (edge g141) :=
  labelled_rule g141 g14 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg144) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 10 :=
  by_window ([g141p0, g141p4] : List (Rule (edge g141))).get 10 0 5 (by decide) (by decide)

def g138p4 : Rule (edge g138) :=
  labelled_rule g138 g141 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg141) (by exact @boundg8) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 14 :=
  by_window ([g138p3, g138p1, g138p2, g138p4] : List (Rule (edge g138))).get 14 7 0 (by decide) (by decide)

def g136p3 : Rule (edge g136) :=
  labelled_rule g136 g138 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg138) (by exact @boundg16) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 16 :=
  by_window ([g136p4, g136p1, g136p3] : List (Rule (edge g136))).get 16 8 0 (by decide) (by decide)

def g128p3 : Rule (edge g128) :=
  labelled_rule g128 g136 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg136) (by exact @boundg16) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 18 :=
  by_window ([g128p5, g128p2, g128p3] : List (Rule (edge g128))).get 18 9 0 (by decide) (by decide)

def g126p3 : Rule (edge g126) :=
  labelled_rule g126 g128 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg128) (by exact @boundg16) (by decide) (by decide)

def g145 : Edges 11 := [(0,1), (0,6), (1,2), (2,3), (2,4), (2,5), (7,6), (7,8), (9,7), (9,10)]

def g145p6 : Rule (edge g145) :=
  labelled_rule g145 g127 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg127) (by exact @boundg16) (by decide) (by decide)

def g145p2 : Rule (edge g145) :=
  labelled_rule g145 g134 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg134) (by exact @boundg10) (by decide) (by decide)

def g146 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (4,5)]

def g146p0 : Rule (edge g146) :=
  labelled_rule g146 g16 g143 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg16) (by exact @boundg143) (by decide) (by decide)

def g146p2 : Rule (edge g146) :=
  labelled_rule g146 g14 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg86) (by decide) (by decide)

theorem boundg146 : Universal (edge g146) 7 :=
  by_window ([g146p0, g146p2] : List (Rule (edge g146))).get 7 0 3 (by decide) (by decide)

def g145p1 : Rule (edge g145) :=
  labelled_rule g145 g146 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 6 (by exact @boundg146) (by exact @boundg2) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 14 :=
  by_window ([g145p6, g145p2, g145p1] : List (Rule (edge g145))).get 14 7 0 (by decide) (by decide)

def g126p7 : Rule (edge g126) :=
  labelled_rule g126 g145 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg145) (by exact @boundg8) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 20 :=
  by_window ([g126p6, g126p3, g126p7] : List (Rule (edge g126))).get 20 10 0 (by decide) (by decide)

def g124p3 : Rule (edge g124) :=
  labelled_rule g124 g126 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg126) (by exact @boundg16) (by decide) (by decide)

def g147 : Edges 12 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (8,7), (8,9), (10,8), (10,11)]

def g147p7 : Rule (edge g147) :=
  labelled_rule g147 g125 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg125) (by exact @boundg16) (by decide) (by decide)

def g147p2 : Rule (edge g147) :=
  labelled_rule g147 g134 g89 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @boundg134) (by exact @boundg89) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 16 :=
  by_window ([g147p7, g147p2] : List (Rule (edge g147))).get 16 8 0 (by decide) (by decide)

def g124p8 : Rule (edge g124) :=
  labelled_rule g124 g147 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg147) (by exact @boundg8) (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 22 :=
  by_window ([g124p7, g124p3, g124p8] : List (Rule (edge g124))).get 22 11 0 (by decide) (by decide)

def g123p12 : Rule (edge g123) :=
  labelled_rule g123 g124 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg124) (by exact @boundg16) (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 24 :=
  by_window ([g123p7, g123p8, g123p12] : List (Rule (edge g123))).get 24 12 0 (by decide) (by decide)

def g115p9 : Rule (edge g115) :=
  labelled_rule g115 g123 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg123) (by exact @boundg16) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 27 :=
  by_window ([g115p7, g115p8, g115p9] : List (Rule (edge g115))).get 27 12 0 (by decide) (by decide)

def g113p16 : Rule (edge g113) :=
  labelled_rule g113 g115 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inr (.inr ()), .inl 16]).get
    27 0 (by exact @boundg115) (by exact @boundg16) (by decide) (by decide)

def g148 : Edges 13 := [(0,1), (0,2), (2,3), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g149 : Edges 8 := [(0,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

theorem boundg149 : Universal (edge g149) 8 :=
  combine_pieces g149 g39 g14 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg39) (by exact @boundg14) (by decide) (by decide)

def g148p2 : Rule (edge g148) :=
  labelled_rule g148 g149 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 6 (by exact @boundg149) (by exact @boundg2) (by decide) (by decide)

def g148p7 : Rule (edge g148) :=
  labelled_rule g148 g13 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg13) (by exact @boundg112) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 19 :=
  by_window ([g148p2, g148p7] : List (Rule (edge g148))).get 19 4 6 (by decide) (by decide)

def g113p2 : Rule (edge g113) :=
  labelled_rule g113 g148 g89 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 4 (by exact @boundg148) (by exact @boundg89) (by decide) (by decide)

theorem proofr83s1 : Universal (edge g113) 32 :=
  by_window ([g113p7, g113p16, g113p2] : List (Rule (edge g113))).get 32 15 0 (by decide) (by decide)

theorem fixed83s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g137) 7 2 true) 32 :=
  SingleCatalog.placed _ g113 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr83s1) (by decide)

def cell83s0 : ShortWindow.Cell := ⟨83,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 8 false (edge ForkSavingsGroup4.g137) 7
    ForkSavingsGroup4.site083Labels ForkSavingsGroup4.site083Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed83s1)⟩

def g150 : Edges 18 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g151 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

def g152 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2)]

theorem boundg152 : Universal (edge g152) 10 :=
  LeafCertificates.relabel g152 g77 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg77) (by decide)

theorem boundg151 : Universal (edge g151) 13 :=
  combine_pieces g151 g152 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg152) (by exact @boundg2) (by decide) (by decide)

def g150p7 : Rule (edge g150) :=
  labelled_rule g150 g4 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg4) (by exact @boundg151) (by decide) (by decide)

def g153 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14)]

def g153p7 : Rule (edge g153) :=
  labelled_rule g153 g13 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg13) (by exact @boundg151) (by decide) (by decide)

def g154 : Edges 14 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g155 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11)]

def g155p7 : Rule (edge g155) :=
  labelled_rule g155 g16 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg16) (by exact @boundg151) (by decide) (by decide)

def g155p2 : Rule (edge g155) :=
  labelled_rule g155 g89 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg89) (by exact @boundg45) (by decide) (by decide)

def g156 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g157 : Edges 6 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

theorem boundg156 : Universal (edge g156) 8 :=
  LeafCertificates.relabel g156 g83 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg83) (by decide)

theorem boundg157 : Universal (edge g157) 8 :=
  LeafCertificates.relabel g157 g121 ([5, 4, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg121) (by decide)

def g155p1 : Rule (edge g155) :=
  labelled_rule g155 g156 g157 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 8 (by exact @boundg156) (by exact @boundg157) (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 18 :=
  by_window ([g155p7, g155p2, g155p1] : List (Rule (edge g155))).get 18 0 8 (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 18 :=
  combine_pieces g154 g155 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @boundg155) (by exact @boundg8) (by decide) (by decide)

def g153p12 : Rule (edge g153) :=
  labelled_rule g153 g16 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg16) (by exact @boundg154) (by decide) (by decide)

def g158 : Edges 9 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8)]

def g159 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

theorem boundg159 : Universal (edge g159) 8 :=
  combine_pieces g159 g157 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg157) (by exact @boundg8) (by decide) (by decide)

def g158p6 : Rule (edge g158) :=
  labelled_rule g158 g16 g159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg16) (by exact @boundg159) (by decide) (by decide)

def g160 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg160 : Universal (edge g160) 6 :=
  LeafCertificates.relabel g160 g122 ([4, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg122) (by decide)

def g158p1 : Rule (edge g158) :=
  labelled_rule g158 g13 g160 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg160) (by decide) (by decide)

theorem boundg158 : Universal (edge g158) 12 :=
  by_window ([g158p6, g158p1] : List (Rule (edge g158))).get 12 0 6 (by decide) (by decide)

def g153p1 : Rule (edge g153) :=
  labelled_rule g153 g156 g158 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    8 12 (by exact @boundg156) (by exact @boundg158) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 24 :=
  by_window ([g153p7, g153p12, g153p1] : List (Rule (edge g153))).get 24 0 12 (by decide) (by decide)

def g150p15 : Rule (edge g150) :=
  labelled_rule g150 g8 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inl 0, .inl 1]).get
    2 24 (by exact @boundg8) (by exact @boundg153) (by decide) (by decide)

theorem proofr84s0 : Universal (edge g150) 32 :=
  by_window ([g150p7, g150p15] : List (Rule (edge g150))).get 32 2 13 (by decide) (by decide)

theorem fixed84s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g143) 7 2 false) 32 :=
  SingleCatalog.placed _ g150 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr84s0) (by decide)

def cell84s0 : ShortWindow.Cell := ⟨84,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 12 true (edge ForkSavingsGroup4.g143) 7
    ForkSavingsGroup4.site084Labels ForkSavingsGroup4.site084Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed84s0)⟩

def g161 : Edges 18 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g161p7 : Rule (edge g161) :=
  labelled_rule g161 g39 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg39) (by exact @boundg151) (by decide) (by decide)

def g162 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (12,14)]

theorem boundg162 : Universal (edge g162) 24 :=
  combine_pieces g162 g153 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr 0, .inr 1]).get
    24 2 (by exact @boundg153) (by exact @boundg8) (by decide) (by decide)

def g161p15 : Rule (edge g161) :=
  labelled_rule g161 g16 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr ()), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg16) (by exact @boundg162) (by decide) (by decide)

theorem proofr84s1 : Universal (edge g161) 32 :=
  by_window ([g161p7, g161p15] : List (Rule (edge g161))).get 32 0 13 (by decide) (by decide)

theorem fixed84s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g143) 7 2 true) 32 :=
  SingleCatalog.placed _ g161 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr84s1) (by decide)

def cell84s1 : ShortWindow.Cell := ⟨84,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g136) 12 true (edge ForkSavingsGroup4.g143) 7
    ForkSavingsGroup4.site084Labels ForkSavingsGroup4.site084Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed84s1)⟩

def g163 : Edges 18 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g164 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg164 : Universal (edge g164) 13 :=
  combine_pieces g164 g152 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 6 (by exact @boundg152) (by exact @boundg68) (by decide) (by decide)

def g163p7 : Rule (edge g163) :=
  labelled_rule g163 g4 g164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg4) (by exact @boundg164) (by decide) (by decide)

def g165 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g166 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7)]

theorem boundg166 : Universal (edge g166) 11 :=
  combine_pieces g166 g152 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 4 (by exact @boundg152) (by exact @boundg5) (by decide) (by decide)

def g165p7 : Rule (edge g165) :=
  labelled_rule g165 g4 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg4) (by exact @boundg166) (by decide) (by decide)

def g167 : Edges 12 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,2), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g168 : Edges 11 := [(1,0), (2,0), (5,2), (5,6), (5,7), (8,5), (9,8), (10,8)]

theorem boundg168 : Universal (edge g168) 12 :=
  combine_pieces g168 g57 g8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg57) (by exact @boundg8) (by decide) (by decide)

def g167p3 : Rule (edge g167) :=
  labelled_rule g167 g168 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg168) (by exact @boundg16) (by decide) (by decide)

def g169 : Edges 5 := [(1,0), (3,2), (4,2)]

theorem boundg169 : Universal (edge g169) 5 :=
  LeafCertificates.relabel g169 PortPilot.g35 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g167p2 : Rule (edge g167) :=
  labelled_rule g167 g4 g169 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg4) (by exact @boundg169) (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 17 :=
  by_window ([g167p3, g167p2] : List (Rule (edge g167))).get 17 8 0 (by decide) (by decide)

def g165p2 : Rule (edge g165) :=
  labelled_rule g165 g89 g167 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @boundg89) (by exact @boundg167) (by decide) (by decide)

def g170 : Edges 14 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,7), (11,12), (11,13)]

def g170p7 : Rule (edge g170) :=
  labelled_rule g170 g13 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg13) (by exact @boundg166) (by decide) (by decide)

def g171 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8)]

def g172 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8)]

def g172p7 : Rule (edge g172) :=
  labelled_rule g172 g16 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg16) (by exact @boundg166) (by decide) (by decide)

def g173 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

theorem boundg173 : Universal (edge g173) 8 :=
  LeafCertificates.relabel g173 PortBatch.g33 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g172p1 : Rule (edge g172) :=
  labelled_rule g172 g156 g173 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    8 8 (by exact @boundg156) (by exact @boundg173) (by decide) (by decide)

def g174 : Edges 6 := [(1,0), (2,0), (2,3), (4,3), (5,3)]

def g174p2 : Rule (edge g174) :=
  labelled_rule g174 g16 g169 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg16) (by exact @boundg169) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 10 :=
  by_window ([g174p2] : List (Rule (edge g174))).get 10 0 5 (by decide) (by decide)

def g172p2 : Rule (edge g172) :=
  labelled_rule g172 g89 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 10 (by exact @boundg89) (by exact @boundg174) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 18 :=
  by_window ([g172p7, g172p1, g172p2] : List (Rule (edge g172))).get 18 0 8 (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 18 :=
  combine_pieces g171 g172 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1]).get
    18 2 (by exact @boundg172) (by exact @boundg8) (by decide) (by decide)

def g170p11 : Rule (edge g170) :=
  labelled_rule g170 g16 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg16) (by exact @boundg171) (by decide) (by decide)

theorem boundg170 : Universal (edge g170) 22 :=
  by_window ([g170p7, g170p11] : List (Rule (edge g170))).get 22 0 11 (by decide) (by decide)

def g165p14 : Rule (edge g165) :=
  labelled_rule g165 g8 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 22 (by exact @boundg8) (by exact @boundg170) (by decide) (by decide)

theorem boundg165 : Universal (edge g165) 26 :=
  by_window ([g165p7, g165p2, g165p14] : List (Rule (edge g165))).get 26 2 11 (by decide) (by decide)

def g163p9 : Rule (edge g163) :=
  labelled_rule g163 g16 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg16) (by exact @boundg165) (by decide) (by decide)

def g163p2 : Rule (edge g163) :=
  labelled_rule g163 g89 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 18 (by exact @boundg89) (by exact @boundg55) (by decide) (by decide)

theorem proofr85s0 : Universal (edge g163) 32 :=
  by_window ([g163p7, g163p9, g163p2] : List (Rule (edge g163))).get 32 0 13 (by decide) (by decide)

theorem fixed85s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g151) 7 2 false) 32 :=
  SingleCatalog.placed _ g163 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr85s0) (by decide)

def cell85s0 : ShortWindow.Cell := ⟨85,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g150) 12 true (edge ForkSavingsGroup4.g151) 7
    ForkSavingsGroup4.site085Labels ForkSavingsGroup4.site085Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed85s0)⟩

def g175 : Edges 18 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g175p7 : Rule (edge g175) :=
  labelled_rule g175 g39 g164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg39) (by exact @boundg164) (by decide) (by decide)

def g176 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g176p7 : Rule (edge g176) :=
  labelled_rule g176 g39 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 11 (by exact @boundg39) (by exact @boundg166) (by decide) (by decide)

def g177 : Edges 12 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,2), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g178 : Edges 11 := [(1,0), (2,0), (5,2), (5,6), (5,7), (8,5), (8,9), (8,10)]

theorem boundg178 : Universal (edge g178) 12 :=
  combine_pieces g178 g73 g8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg73) (by exact @boundg8) (by decide) (by decide)

def g177p3 : Rule (edge g177) :=
  labelled_rule g177 g178 g16 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg178) (by exact @boundg16) (by decide) (by decide)

def g177p2 : Rule (edge g177) :=
  labelled_rule g177 g39 g169 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg39) (by exact @boundg169) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 17 :=
  by_window ([g177p3, g177p2] : List (Rule (edge g177))).get 17 8 0 (by decide) (by decide)

def g176p2 : Rule (edge g176) :=
  labelled_rule g176 g89 g177 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @boundg89) (by exact @boundg177) (by decide) (by decide)

def g179 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,7), (11,12), (11,13)]

theorem boundg179 : Universal (edge g179) 22 :=
  combine_pieces g179 g170 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    22 2 (by exact @boundg170) (by exact @boundg8) (by decide) (by decide)

def g176p14 : Rule (edge g176) :=
  labelled_rule g176 g16 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg16) (by exact @boundg179) (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 26 :=
  by_window ([g176p7, g176p2, g176p14] : List (Rule (edge g176))).get 26 0 11 (by decide) (by decide)

def g175p9 : Rule (edge g175) :=
  labelled_rule g175 g16 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg16) (by exact @boundg176) (by decide) (by decide)

def g175p2 : Rule (edge g175) :=
  labelled_rule g175 g89 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 18 (by exact @boundg89) (by exact @boundg71) (by decide) (by decide)

theorem proofr85s1 : Universal (edge g175) 32 :=
  by_window ([g175p7, g175p9, g175p2] : List (Rule (edge g175))).get 32 0 13 (by decide) (by decide)

theorem fixed85s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g151) 7 2 true) 32 :=
  SingleCatalog.placed _ g175 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr85s1) (by decide)

def cell85s1 : ShortWindow.Cell := ⟨85,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g150) 12 true (edge ForkSavingsGroup4.g151) 7
    ForkSavingsGroup4.site085Labels ForkSavingsGroup4.site085Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed85s1)⟩

def g180 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g181 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,9), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle0grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g181) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g181) middle0grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (10,9,false,0), (11,9,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g181) (edge g12) middle0grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g182 : Edges 17 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g183 : Edges 13 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g184 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg184 : Universal (edge g184) 10 :=
  combine_pieces g184 g4 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg4) (by exact @boundg13) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 14 :=
  combine_pieces g183 g2 g184 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg2) (by exact @boundg184) (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 18 :=
  combine_pieces g182 g2 g183 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg2) (by exact @boundg183) (by decide) (by decide)

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g182 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg182) (by exact @boundg16) (by decide) (by decide)

def g185 : Edges 17 := [(4,0), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g186 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle1grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g186) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g186) middle1grade 24 10 13 {8}
    [(0,8,true,0), (11,8,false,0), (1,0,false,0), (5,0,false,0), (12,11,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,true,0), (7,5,true,0), (13,11,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g186) (edge g12) middle1grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g186p0 : Rule (edge g186) :=
  labelled_rule g186 g183 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg183) (by exact @boundg16) (by decide) (by decide)

def g187 : Edges 13 := [(4,0), (4,5), (4,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g188 : Edges 10 := [(1,0), (1,2), (1,3), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g189 : Edges 9 := [(3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g190 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg190 : Universal (edge g190) 10 :=
  LeafCertificates.relabel g190 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg189 : Universal (edge g189) 10 :=
  combine_pieces g189 g190 g8 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg190) (by exact @boundg8) (by decide) (by decide)

def g188p1 : Rule (edge g188) :=
  labelled_rule g188 g16 g189 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg16) (by exact @boundg189) (by decide) (by decide)

def g191 : Edges 6 := [(1,0), (1,2), (1,3)]

theorem boundg191 : Universal (edge g191) 6 :=
  LeafCertificates.relabel g191 PendantCases.g171 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg171) (by decide)

def g188p4 : Rule (edge g188) :=
  labelled_rule g188 g5 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg5) (by exact @boundg191) (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 14 :=
  by_window ([g188p1, g188p4] : List (Rule (edge g188))).get 14 0 6 (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 14 :=
  combine_pieces g187 g188 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg188) (by exact @boundg10) (by decide) (by decide)

def g186p1 : Rule (edge g186) :=
  labelled_rule g186 g16 g187 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg16) (by exact @boundg187) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 24 :=
  ScoreSeed.by_scores ([g186p0, g186p1] : List (Rule (edge g186))).get 24 10 13 (by decide) middle1

theorem boundg185 : Universal (edge g185) 24 :=
  combine_pieces g185 g186 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @boundg186) (by exact @boundg10) (by decide) (by decide)

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g16 g185 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg16) (by exact @boundg185) (by decide) (by decide)

def g192 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11)]

def g193 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11)]

def g194 : Edges 7 := [(0,1), (0,2), (0,3), (4,5), (4,6)]

theorem boundg194 : Universal (edge g194) 8 :=
  LeafCertificates.relabel g194 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

noncomputable def a0roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g193) :=
  PortOrder.labelled g193 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g16 g10 g194 g16) (PortOrder.four_bounds g16 g10 g194 g16 (by exact @boundg16) (by exact @boundg10) (by exact @boundg194) (by exact @boundg16))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g193.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g16 g10 g194 g16) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg193 : Universal (edge g193) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g193))).get ([a0] : List (PortOrder.Rule (edge g193))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg192 : Universal (edge g192) 22 :=
  combine_pieces g192 g193 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg193) (by exact @boundg8) (by decide) (by decide)

def g180p12 : Rule (edge g180) :=
  labelled_rule g180 g5 g192 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg5) (by exact @boundg192) (by decide) (by decide)

theorem proofr86s0 : Universal (edge g180) 32 :=
  ScoreSeed.by_scores ([g180p0, g180p1, g180p12] : List (Rule (edge g180))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g180) (E:=edge g181) (by decide) middle0 (by decide))

theorem fixed86s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g159) 0 2 false) 32 :=
  SingleCatalog.placed _ g180 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr86s0) (by decide)

def cell86s0 : ShortWindow.Cell := ⟨86,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g158) 9 true (edge ForkSavingsGroup4.g159) 0
    ForkSavingsGroup4.site086Labels ForkSavingsGroup4.site086Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed86s0)⟩

def g195 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g196 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle2grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g196) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g196) middle2grade 32 11 17 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (15,12,true,0), (16,15,true,0), (17,15,true,0), (8,5,false,0), (13,12,false,0), (14,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g196) (edge g12) middle2grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g197 : Edges 17 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g198 : Edges 13 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g199 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg199 : Universal (edge g199) 10 :=
  LeafCertificates.relabel g199 g184 ([0, 1, 2, 6, 7, 8, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg184) (by decide)

theorem boundg198 : Universal (edge g198) 14 :=
  combine_pieces g198 g2 g199 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg2) (by exact @boundg199) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 18 :=
  combine_pieces g197 g2 g198 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg2) (by exact @boundg198) (by decide) (by decide)

def g195p0 : Rule (edge g195) :=
  labelled_rule g195 g197 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg197) (by exact @boundg16) (by decide) (by decide)

def g200 : Edges 17 := [(4,0), (4,5), (4,6), (4,7), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g201 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle3grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g201) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g201) middle3grade 24 10 12 {8}
    [(0,8,true,0), (9,8,true,0), (11,8,false,0), (1,0,false,0), (5,0,false,0), (12,11,false,0), (13,11,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g201) (edge g12) middle3grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g201p0 : Rule (edge g201) :=
  labelled_rule g201 g198 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg198) (by exact @boundg16) (by decide) (by decide)

def g202 : Edges 13 := [(4,0), (5,4), (6,4), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g203 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g204 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg204 : Universal (edge g204) 6 :=
  LeafCertificates.relabel g204 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g203p4 : Rule (edge g203) :=
  labelled_rule g203 g5 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg5) (by exact @boundg204) (by decide) (by decide)

def g203p1 : Rule (edge g203) :=
  labelled_rule g203 g8 g190 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg8) (by exact @boundg190) (by decide) (by decide)

def g205 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g205p4 : Rule (edge g205) :=
  labelled_rule g205 g61 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg61) (by exact @boundg204) (by decide) (by decide)

def g206 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g207 : Edges 5 := [(1,0), (2,1)]

theorem boundg207 : Universal (edge g207) 5 :=
  LeafCertificates.relabel g207 PortBatch.g393 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g206p3 : Rule (edge g206) :=
  labelled_rule g206 g61 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg61) (by exact @boundg207) (by decide) (by decide)

def g208 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg208 : Universal (edge g208) 8 :=
  LeafCertificates.relabel g208 g33 ([3, 2, 4, 5, 1, 0]).get false (by decide) (by decide) (by exact @boundg33) (by decide)

def g206p1 : Rule (edge g206) :=
  labelled_rule g206 g12 g208 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg12) (by exact @boundg208) (by decide) (by decide)

def g209 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg209 : Universal (edge g209) 9 :=
  LeafCertificates.relabel g209 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g206p7 : Rule (edge g206) :=
  labelled_rule g206 g16 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg16) (by exact @boundg209) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 10 :=
  by_window ([g206p3, g206p1, g206p7] : List (Rule (edge g206))).get 10 0 5 (by decide) (by decide)

def g205p2 : Rule (edge g205) :=
  labelled_rule g205 g16 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg16) (by exact @boundg206) (by decide) (by decide)

theorem boundg205 : Universal (edge g205) 12 :=
  by_window ([g205p4, g205p2] : List (Rule (edge g205))).get 12 0 6 (by decide) (by decide)

def g203p8 : Rule (edge g203) :=
  labelled_rule g203 g16 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg16) (by exact @boundg205) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 14 :=
  by_window ([g203p4, g203p1, g203p8] : List (Rule (edge g203))).get 14 0 6 (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 14 :=
  combine_pieces g202 g203 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg203) (by exact @boundg10) (by decide) (by decide)

def g201p1 : Rule (edge g201) :=
  labelled_rule g201 g16 g202 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg16) (by exact @boundg202) (by decide) (by decide)

def g210 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5)]

def g211 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5)]

noncomputable def middle4grade : Fin 8 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g211) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g211) middle4grade 13 5 6 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g211) (edge g12) middle4grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g212 : Edges 7 := [(4,0), (5,4), (6,4)]

theorem boundg212 : Universal (edge g212) 7 :=
  LeafCertificates.relabel g212 PortBatch.g319 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg319) (by decide)

def g211p1 : Rule (edge g211) :=
  labelled_rule g211 g16 g212 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg16) (by exact @boundg212) (by decide) (by decide)

def g213 : Edges 7 := [(0,1), (0,2), (0,3), (5,4), (6,4)]

theorem boundg213 : Universal (edge g213) 8 :=
  LeafCertificates.relabel g213 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

def g211p0 : Rule (edge g211) :=
  labelled_rule g211 g213 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg213) (by exact @boundg16) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 13 :=
  ScoreSeed.by_scores ([g211p1, g211p0] : List (Rule (edge g211))).get 13 5 6 (by decide) middle4

theorem boundg210 : Universal (edge g210) 13 :=
  combine_pieces g210 g211 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    13 2 (by exact @boundg211) (by exact @boundg8) (by decide) (by decide)

def g201p8 : Rule (edge g201) :=
  labelled_rule g201 g5 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg5) (by exact @boundg210) (by decide) (by decide)

theorem boundg201 : Universal (edge g201) 24 :=
  ScoreSeed.by_scores ([g201p0, g201p1, g201p8] : List (Rule (edge g201))).get 24 10 12 (by decide) middle3

theorem boundg200 : Universal (edge g200) 24 :=
  combine_pieces g200 g201 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @boundg201) (by exact @boundg10) (by decide) (by decide)

def g195p1 : Rule (edge g195) :=
  labelled_rule g195 g16 g200 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg16) (by exact @boundg200) (by decide) (by decide)

def g214 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9)]

def g215 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9)]

def g216 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11)]

noncomputable def middle5grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g216) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g216) middle5grade 21 8 11 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g216) (edge g12) middle5grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g217 : Edges 11 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8)]

theorem boundg217 : Universal (edge g217) 12 :=
  combine_pieces g217 g2 g213 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg2) (by exact @boundg213) (by decide) (by decide)

def g215p0 : Rule (edge g215) :=
  labelled_rule g215 g217 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg217) (by exact @boundg16) (by decide) (by decide)

def g218 : Edges 11 := [(4,0), (4,5), (4,6), (4,7), (8,0), (9,8), (10,8)]

theorem boundg218 : Universal (edge g218) 13 :=
  combine_pieces g218 g211 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @boundg211) (by exact @boundg10) (by decide) (by decide)

def g215p1 : Rule (edge g215) :=
  labelled_rule g215 g16 g218 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg16) (by exact @boundg218) (by decide) (by decide)

theorem boundg215 : Universal (edge g215) 21 :=
  ScoreSeed.by_scores ([g215p0, g215p1] : List (Rule (edge g215))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge g215) (E:=edge g216) (by decide) middle5 (by decide))

theorem boundg214 : Universal (edge g214) 21 :=
  combine_pieces g214 g215 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    21 2 (by exact @boundg215) (by exact @boundg8) (by decide) (by decide)

def g195p12 : Rule (edge g195) :=
  labelled_rule g195 g5 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg5) (by exact @boundg214) (by decide) (by decide)

theorem proofr87s0 : Universal (edge g195) 32 :=
  ScoreSeed.by_scores ([g195p0, g195p1, g195p12] : List (Rule (edge g195))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g195) (E:=edge g196) (by decide) middle2 (by decide))

theorem fixed87s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g164) 0 2 false) 32 :=
  SingleCatalog.placed _ g195 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr87s0) (by decide)

def cell87s0 : ShortWindow.Cell := ⟨87,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g163) 9 true (edge ForkSavingsGroup4.g164) 0
    ForkSavingsGroup4.site087Labels ForkSavingsGroup4.site087Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed87s0)⟩

def g219 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g220 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle6grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g220) 32 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g220) middle6grade 32 11 17 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g220) (edge g12) middle6grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g221 : Edges 17 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g222 : Edges 13 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g223 : Edges 9 := [(1,0), (2,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg223 : Universal (edge g223) 10 :=
  combine_pieces g223 g39 g5 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg39) (by exact @boundg5) (by decide) (by decide)

theorem boundg222 : Universal (edge g222) 14 :=
  combine_pieces g222 g2 g223 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg2) (by exact @boundg223) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 18 :=
  combine_pieces g221 g2 g222 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg2) (by exact @boundg222) (by decide) (by decide)

def g219p0 : Rule (edge g219) :=
  labelled_rule g219 g221 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg221) (by exact @boundg16) (by decide) (by decide)

def g224 : Edges 17 := [(4,0), (4,5), (4,6), (4,7), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g225 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

noncomputable def middle7grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g225) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g225) middle7grade 24 10 12 {8}
    [(0,8,true,0), (9,8,true,0), (11,8,false,0), (1,0,false,0), (5,0,false,0), (12,11,true,0), (13,11,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,5,false,0), (7,5,false,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g225) (edge g12) middle7grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g225p0 : Rule (edge g225) :=
  labelled_rule g225 g222 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg222) (by exact @boundg16) (by decide) (by decide)

def g226 : Edges 13 := [(4,0), (5,4), (6,4), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g227 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g227p4 : Rule (edge g227) :=
  labelled_rule g227 g13 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg204) (by decide) (by decide)

def g228 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g229 : Edges 7 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g229p4 : Rule (edge g229) :=
  labelled_rule g229 g16 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg16) (by exact @boundg204) (by decide) (by decide)

noncomputable def a1roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 3 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g229) :=
  PortOrder.labelled g229 (PortOrder.four 2 0 3 0) (PortOrder.four 2 0 4 0) (PortOrder.four 5 0 4 0)
    (PortOrder.forests g8 g16 g13 g16) (PortOrder.four_bounds g8 g16 g13 g16 (by exact @boundg8) (by exact @boundg16) (by exact @boundg13) (by exact @boundg16))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g229.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g16 g13 g16) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 11 :=
  PortOrder.by_crossing ([g229p4] : List (Rule (edge g229))).get ([a1] : List (PortOrder.Rule (edge g229))).get 11 5 (by decide) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 11 :=
  combine_pieces g228 g229 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg229) (by exact @boundg8) (by decide) (by decide)

def g227p7 : Rule (edge g227) :=
  labelled_rule g227 g16 g228 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg16) (by exact @boundg228) (by decide) (by decide)

def g230 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg230 : Universal (edge g230) 10 :=
  LeafCertificates.relabel g230 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

def g227p1 : Rule (edge g227) :=
  labelled_rule g227 g8 g230 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg8) (by exact @boundg230) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 14 :=
  by_window ([g227p4, g227p7, g227p1] : List (Rule (edge g227))).get 14 0 6 (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 14 :=
  combine_pieces g226 g227 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg227) (by exact @boundg10) (by decide) (by decide)

def g225p1 : Rule (edge g225) :=
  labelled_rule g225 g16 g226 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg16) (by exact @boundg226) (by decide) (by decide)

def g225p8 : Rule (edge g225) :=
  labelled_rule g225 g13 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @boundg13) (by exact @boundg210) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 24 :=
  ScoreSeed.by_scores ([g225p0, g225p1, g225p8] : List (Rule (edge g225))).get 24 10 12 (by decide) middle7

theorem boundg224 : Universal (edge g224) 24 :=
  combine_pieces g224 g225 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @boundg225) (by exact @boundg10) (by decide) (by decide)

def g219p1 : Rule (edge g219) :=
  labelled_rule g219 g16 g224 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg16) (by exact @boundg224) (by decide) (by decide)

def g219p12 : Rule (edge g219) :=
  labelled_rule g219 g13 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg13) (by exact @boundg214) (by decide) (by decide)

theorem proofr87s1 : Universal (edge g219) 32 :=
  ScoreSeed.by_scores ([g219p0, g219p1, g219p12] : List (Rule (edge g219))).get 32 14 20 (by decide) (PortOrder.turn_middle (D:=edge g219) (E:=edge g220) (by decide) middle6 (by decide))

theorem fixed87s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g164) 0 2 true) 32 :=
  SingleCatalog.placed _ g219 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr87s1) (by decide)

def cell87s1 : ShortWindow.Cell := ⟨87,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g163) 9 true (edge ForkSavingsGroup4.g164) 0
    ForkSavingsGroup4.site087Labels ForkSavingsGroup4.site087Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed87s1)⟩

def g231 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g232 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg231at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg231at32mid : PortOrder.Middle (edge g232) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g232) targetg231at32grade 32 12 17 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,false,0), (11,9,false,0), (15,12,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g232) (edge g12) targetg231at32grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g233 : Edges 17 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g234 : Edges 13 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg234 : Universal (edge g234) 14 :=
  LeafCertificates.relabel g234 g198 ([0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg198) (by decide)

theorem boundg233 : Universal (edge g233) 18 :=
  combine_pieces g233 g2 g234 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg2) (by exact @boundg234) (by decide) (by decide)

def g231p0 : Rule (edge g231) :=
  labelled_rule g231 g233 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg233) (by exact @boundg16) (by decide) (by decide)

def g235 : Edges 17 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g236 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g237 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g238 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g239 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg239 : Universal (edge g239) 7 :=
  LeafCertificates.relabel g239 PendantCases.g477 ([4, 1, 0, 2, 3, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg477) (by decide)

def g238p5 : Rule (edge g238) :=
  labelled_rule g238 g5 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg5) (by exact @boundg239) (by decide) (by decide)

def g238p2 : Rule (edge g238) :=
  labelled_rule g238 g16 g203 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg16) (by exact @boundg203) (by decide) (by decide)

def g240 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g240p5 : Rule (edge g240) :=
  labelled_rule g240 g16 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg16) (by exact @boundg239) (by decide) (by decide)

def g241 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg241 : Universal (edge g241) 6 :=
  LeafCertificates.relabel g241 g68 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg68) (by decide)

def g240p1 : Rule (edge g240) :=
  labelled_rule g240 g10 g241 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg10) (by exact @boundg241) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 12 :=
  by_window ([g240p5, g240p1] : List (Rule (edge g240))).get 12 0 6 (by decide) (by decide)

def g238p8 : Rule (edge g238) :=
  labelled_rule g238 g8 g240 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg8) (by exact @boundg240) (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 16 :=
  by_window ([g238p5, g238p2, g238p8] : List (Rule (edge g238))).get 16 0 7 (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 16 :=
  combine_pieces g237 g238 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg238) (by exact @boundg8) (by decide) (by decide)

def g236p5 : Rule (edge g236) :=
  labelled_rule g236 g16 g237 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg16) (by exact @boundg237) (by decide) (by decide)

def g242 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg242 : Universal (edge g242) 12 :=
  combine_pieces g242 g240 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg240) (by exact @boundg8) (by decide) (by decide)

def g236p8 : Rule (edge g236) :=
  labelled_rule g236 g5 g242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg5) (by exact @boundg242) (by decide) (by decide)

theorem boundg236 : Universal (edge g236) 24 :=
  by_window ([g236p5, g236p8] : List (Rule (edge g236))).get 24 0 12 (by decide) (by decide)

theorem boundg235 : Universal (edge g235) 24 :=
  combine_pieces g235 g236 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @boundg236) (by exact @boundg10) (by decide) (by decide)

def g231p1 : Rule (edge g231) :=
  labelled_rule g231 g16 g235 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg16) (by exact @boundg235) (by decide) (by decide)

def g243 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g244 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g245 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9)]

noncomputable def middle8grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g245) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g245) middle8grade 20 8 11 {5}
    [(0,5,false,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,false,0), (11,9,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g245) (edge g12) middle8grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g246 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10)]

def g247 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg247 : Universal (edge g247) 8 :=
  LeafCertificates.relabel g247 g213 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg213) (by decide)

theorem boundg246 : Universal (edge g246) 12 :=
  combine_pieces g246 g2 g247 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg2) (by exact @boundg247) (by decide) (by decide)

def g244p0 : Rule (edge g244) :=
  labelled_rule g244 g246 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg246) (by exact @boundg16) (by decide) (by decide)

def g248 : Edges 11 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10)]

theorem boundg248 : Universal (edge g248) 12 :=
  combine_pieces g248 g240 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @boundg240) (by exact @boundg10) (by decide) (by decide)

def g244p1 : Rule (edge g244) :=
  labelled_rule g244 g16 g248 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg16) (by exact @boundg248) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 20 :=
  ScoreSeed.by_scores ([g244p0, g244p1] : List (Rule (edge g244))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g244) (E:=edge g245) (by decide) middle8 (by decide))

theorem boundg243 : Universal (edge g243) 20 :=
  combine_pieces g243 g244 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @boundg244) (by exact @boundg8) (by decide) (by decide)

def g231p12 : Rule (edge g231) :=
  labelled_rule g231 g5 g243 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg5) (by exact @boundg243) (by decide) (by decide)

theorem targetg231at32 : Universal (edge g231) 32 :=
  ScoreSeed.by_scores ([g231p0, g231p1, g231p12] : List (Rule (edge g231))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g231) (E:=edge g232) (by decide) targetg231at32mid (by decide))

theorem fixed88s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 2 false) 32 :=
  SingleCatalog.placed _ g231 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg231at32) (by decide)

def cell88s0 : ShortWindow.Cell := ⟨88,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 5 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site088Labels ForkSavingsGroup4.site088Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed88s0)⟩

theorem fixed89s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 2 false) 32 :=
  SingleCatalog.placed _ g231 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg231at32) (by decide)

def cell89s0 : ShortWindow.Cell := ⟨89,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 9 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site089Labels ForkSavingsGroup4.site089Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed89s0)⟩

def g249 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g250 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (10,9), (11,9), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg249at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg249at32mid : PortOrder.Middle (edge g250) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g250) targetg249at32grade 32 12 17 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,false,0), (11,9,false,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g250) (edge g12) targetg249at32grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g251 : Edges 17 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,9), (8,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g252 : Edges 13 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g253 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg253 : Universal (edge g253) 10 :=
  combine_pieces g253 g39 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg39) (by exact @boundg13) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 14 :=
  combine_pieces g252 g68 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg68) (by exact @boundg253) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 18 :=
  combine_pieces g251 g2 g252 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg2) (by exact @boundg252) (by decide) (by decide)

def g249p0 : Rule (edge g249) :=
  labelled_rule g249 g251 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg251) (by exact @boundg16) (by decide) (by decide)

def g254 : Edges 17 := [(4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g255 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g256 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g257 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g257p5 : Rule (edge g257) :=
  labelled_rule g257 g13 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg13) (by exact @boundg239) (by decide) (by decide)

def g257p8 : Rule (edge g257) :=
  labelled_rule g257 g16 g242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg16) (by exact @boundg242) (by decide) (by decide)

def g257p1 : Rule (edge g257) :=
  labelled_rule g257 g10 g230 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg10) (by exact @boundg230) (by decide) (by decide)

theorem boundg257 : Universal (edge g257) 15 :=
  by_window ([g257p5, g257p8, g257p1] : List (Rule (edge g257))).get 15 0 7 (by decide) (by decide)

theorem boundg256 : Universal (edge g256) 15 :=
  combine_pieces g256 g257 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg257) (by exact @boundg8) (by decide) (by decide)

def g255p5 : Rule (edge g255) :=
  labelled_rule g255 g16 g256 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg16) (by exact @boundg256) (by decide) (by decide)

def g255p8 : Rule (edge g255) :=
  labelled_rule g255 g13 g242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg13) (by exact @boundg242) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 24 :=
  by_window ([g255p5, g255p8] : List (Rule (edge g255))).get 24 0 12 (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 24 :=
  combine_pieces g254 g255 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @boundg255) (by exact @boundg10) (by decide) (by decide)

def g249p1 : Rule (edge g249) :=
  labelled_rule g249 g16 g254 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg16) (by exact @boundg254) (by decide) (by decide)

def g249p12 : Rule (edge g249) :=
  labelled_rule g249 g13 g243 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg243) (by decide) (by decide)

theorem targetg249at32 : Universal (edge g249) 32 :=
  ScoreSeed.by_scores ([g249p0, g249p1, g249p12] : List (Rule (edge g249))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g249) (E:=edge g250) (by decide) targetg249at32mid (by decide))

theorem fixed88s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 2 true) 32 :=
  SingleCatalog.placed _ g249 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg249at32) (by decide)

def cell88s1 : ShortWindow.Cell := ⟨88,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 5 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site088Labels ForkSavingsGroup4.site088Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed88s1)⟩

theorem fixed89s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g172) 0 2 true) 32 :=
  SingleCatalog.placed _ g249 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg249at32) (by decide)

def cell89s1 : ShortWindow.Cell := ⟨89,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g171) 9 true (edge ForkSavingsGroup4.g172) 0
    ForkSavingsGroup4.site089Labels ForkSavingsGroup4.site089Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed89s1)⟩

def g258 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g259 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg258at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg258at32mid : PortOrder.Middle (edge g259) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g259) targetg258at32grade 32 12 17 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,true,0), (11,9,true,0), (15,12,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g259) (edge g12) targetg258at32grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g260 : Edges 17 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg260 : Universal (edge g260) 18 :=
  LeafCertificates.relabel g260 g233 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg233) (by decide)

def g258p0 : Rule (edge g258) :=
  labelled_rule g258 g260 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg260) (by exact @boundg16) (by decide) (by decide)

def g261 : Edges 17 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g262 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g263 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

theorem boundg263 : Universal (edge g263) 11 :=
  LeafCertificates.relabel g263 PendantCorners08.g56 ([0, 6, 7, 8, 9, 3, 4, 5, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg56) (by decide)

def g262p8 : Rule (edge g262) :=
  labelled_rule g262 g5 g263 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg5) (by exact @boundg263) (by decide) (by decide)

def g264 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g265 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

def g266 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

theorem boundg266 : Universal (edge g266) 9 :=
  LeafCertificates.relabel g266 PortBatch.g287 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg265 : Universal (edge g265) 9 :=
  combine_pieces g265 g266 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg266) (by exact @boundg8) (by decide) (by decide)

def g264p7 : Rule (edge g264) :=
  labelled_rule g264 g5 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg5) (by exact @boundg265) (by decide) (by decide)

def g264p5 : Rule (edge g264) :=
  labelled_rule g264 g12 g238 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 16 (by exact @boundg12) (by exact @boundg238) (by decide) (by decide)

def g267 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g267p3 : Rule (edge g267) :=
  labelled_rule g267 g5 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg207) (by decide) (by decide)

def g268 : Edges 6 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

noncomputable def middle9grade : Fin 6 → ℕ := ([0, 0, 0, 4, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g268) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g268) middle9grade 9 4 4 {3}
    [(0,3,true,0), (4,3,true,0), (5,3,true,0), (1,0,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g268) (edge g12) middle9grade {3} ([0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g269 : Edges 5 := [(1,0), (2,3), (2,4)]

theorem boundg269 : Universal (edge g269) 5 :=
  LeafCertificates.relabel g269 g169 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg169) (by decide)

def g268p0 : Rule (edge g268) :=
  labelled_rule g268 g269 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg269) (by exact @boundg16) (by decide) (by decide)

def g268p3 : Rule (edge g268) :=
  labelled_rule g268 g16 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg16) (by exact @boundg207) (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 9 :=
  ScoreSeed.by_scores ([g268p0, g268p3] : List (Rule (edge g268))).get 9 4 4 (by decide) middle9

def g267p6 : Rule (edge g267) :=
  labelled_rule g267 g8 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg8) (by exact @boundg268) (by decide) (by decide)

theorem boundg267 : Universal (edge g267) 13 :=
  by_window ([g267p3, g267p6] : List (Rule (edge g267))).get 13 2 5 (by decide) (by decide)

def g264p1 : Rule (edge g264) :=
  labelled_rule g264 g10 g267 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 13 (by exact @boundg10) (by exact @boundg267) (by decide) (by decide)

theorem boundg264 : Universal (edge g264) 19 :=
  by_window ([g264p7, g264p5, g264p1] : List (Rule (edge g264))).get 19 1 9 (by decide) (by decide)

def g262p6 : Rule (edge g262) :=
  labelled_rule g262 g16 g264 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg16) (by exact @boundg264) (by decide) (by decide)

def g262p1 : Rule (edge g262) :=
  labelled_rule g262 g10 g203 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @boundg10) (by exact @boundg203) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 22 :=
  by_window ([g262p8, g262p6, g262p1] : List (Rule (edge g262))).get 22 0 11 (by decide) (by decide)

theorem boundg261 : Universal (edge g261) 22 :=
  combine_pieces g261 g262 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @boundg262) (by exact @boundg10) (by decide) (by decide)

def g258p1 : Rule (edge g258) :=
  labelled_rule g258 g16 g261 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg16) (by exact @boundg261) (by decide) (by decide)

def g270 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9)]

def g271 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9)]

def g272 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11)]

noncomputable def middle10grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g272) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g272) middle10grade 20 9 11 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,true,0), (11,9,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g272) (edge g12) middle10grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g273 : Edges 11 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8)]

def g274 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

theorem boundg274 : Universal (edge g274) 11 :=
  LeafCertificates.relabel g274 PortBatch.g775 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem boundg273 : Universal (edge g273) 11 :=
  combine_pieces g273 g274 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg274) (by exact @boundg10) (by decide) (by decide)

def g271p1 : Rule (edge g271) :=
  labelled_rule g271 g16 g273 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg16) (by exact @boundg273) (by decide) (by decide)

def g275 : Edges 11 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8)]

theorem boundg275 : Universal (edge g275) 12 :=
  LeafCertificates.relabel g275 g246 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg246) (by decide)

def g271p0 : Rule (edge g271) :=
  labelled_rule g271 g275 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg275) (by exact @boundg16) (by decide) (by decide)

theorem boundg271 : Universal (edge g271) 20 :=
  ScoreSeed.by_scores ([g271p1, g271p0] : List (Rule (edge g271))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g271) (E:=edge g272) (by decide) middle10 (by decide))

theorem boundg270 : Universal (edge g270) 20 :=
  combine_pieces g270 g271 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @boundg271) (by exact @boundg8) (by decide) (by decide)

def g258p12 : Rule (edge g258) :=
  labelled_rule g258 g5 g270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg5) (by exact @boundg270) (by decide) (by decide)

theorem targetg258at32 : Universal (edge g258) 32 :=
  ScoreSeed.by_scores ([g258p0, g258p1, g258p12] : List (Rule (edge g258))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g258) (E:=edge g259) (by decide) targetg258at32mid (by decide))

theorem fixed90s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 2 false) 32 :=
  SingleCatalog.placed _ g258 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg258at32) (by decide)

def cell90s0 : ShortWindow.Cell := ⟨90,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 5 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site090Labels ForkSavingsGroup5.site090Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed90s0)⟩

theorem fixed91s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 2 false) 32 :=
  SingleCatalog.placed _ g258 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg258at32) (by decide)

def cell91s0 : ShortWindow.Cell := ⟨91,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 9 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site091Labels ForkSavingsGroup5.site091Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed91s0)⟩

def g276 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g277 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg276at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg276at32mid : PortOrder.Middle (edge g277) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g277) targetg276at32grade 32 12 17 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,true,0), (11,9,true,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g277) (edge g12) targetg276at32grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g278 : Edges 17 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g279 : Edges 13 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (7,9), (10,7), (10,11), (10,12)]

theorem boundg279 : Universal (edge g279) 14 :=
  combine_pieces g279 g68 g223 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg68) (by exact @boundg223) (by decide) (by decide)

theorem boundg278 : Universal (edge g278) 18 :=
  combine_pieces g278 g2 g279 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg2) (by exact @boundg279) (by decide) (by decide)

def g276p0 : Rule (edge g276) :=
  labelled_rule g276 g278 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg278) (by exact @boundg16) (by decide) (by decide)

def g280 : Edges 17 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g281 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g281p8 : Rule (edge g281) :=
  labelled_rule g281 g13 g263 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg13) (by exact @boundg263) (by decide) (by decide)

def g282 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g282p7 : Rule (edge g282) :=
  labelled_rule g282 g13 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg13) (by exact @boundg265) (by decide) (by decide)

def g282p5 : Rule (edge g282) :=
  labelled_rule g282 g12 g257 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 15 (by exact @boundg12) (by exact @boundg257) (by decide) (by decide)

def g283 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g283p3 : Rule (edge g283) :=
  labelled_rule g283 g13 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg13) (by exact @boundg207) (by decide) (by decide)

def g284 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

theorem boundg284 : Universal (edge g284) 9 :=
  combine_pieces g284 g268 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg268) (by exact @boundg8) (by decide) (by decide)

def g283p6 : Rule (edge g283) :=
  labelled_rule g283 g16 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg16) (by exact @boundg284) (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 13 :=
  by_window ([g283p3, g283p6] : List (Rule (edge g283))).get 13 0 5 (by decide) (by decide)

def g282p1 : Rule (edge g282) :=
  labelled_rule g282 g10 g283 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 13 (by exact @boundg10) (by exact @boundg283) (by decide) (by decide)

def g285 : Edges 12 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g286 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4)]

theorem boundg286 : Universal (edge g286) 8 :=
  LeafCertificates.relabel g286 PendantCorners08.g67 ([0, 5, 6, 7, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg67) (by decide)

def g285p6 : Rule (edge g285) :=
  labelled_rule g285 g13 g286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg286) (by decide) (by decide)

def g287 : Edges 11 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,0), (6,7), (6,8)]

def g288 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,0), (6,7), (6,8)]

def g289 : Edges 9 := [(0,1), (0,4), (0,6), (1,2), (1,3), (4,5), (7,6), (8,6)]

noncomputable def middle11grade : Fin 9 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g289) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g289) middle11grade 14 6 7 {1}
    [(0,1,false,0), (2,1,true,0), (4,0,true,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (5,4,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g289) (edge g12) middle11grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g290 : Edges 8 := [(1,0), (2,0), (4,3), (5,6), (5,7)]

theorem boundg290 : Universal (edge g290) 8 :=
  combine_pieces g290 g5 g269 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg5) (by exact @boundg269) (by decide) (by decide)

def g288p0 : Rule (edge g288) :=
  labelled_rule g288 g290 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg290) (by exact @boundg16) (by decide) (by decide)

def g288p6 : Rule (edge g288) :=
  labelled_rule g288 g16 g286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg16) (by exact @boundg286) (by decide) (by decide)

theorem boundg288 : Universal (edge g288) 14 :=
  ScoreSeed.by_scores ([g288p0, g288p6] : List (Rule (edge g288))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g288) (E:=edge g289) (by decide) middle11 (by decide))

theorem boundg287 : Universal (edge g287) 14 :=
  combine_pieces g287 g288 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg288) (by exact @boundg8) (by decide) (by decide)

def g285p9 : Rule (edge g285) :=
  labelled_rule g285 g16 g287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg16) (by exact @boundg287) (by decide) (by decide)

def g285p1 : Rule (edge g285) :=
  labelled_rule g285 g8 g283 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @boundg8) (by exact @boundg283) (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 17 :=
  by_window ([g285p6, g285p9, g285p1] : List (Rule (edge g285))).get 17 0 8 (by decide) (by decide)

def g282p2 : Rule (edge g282) :=
  labelled_rule g282 g16 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg16) (by exact @boundg285) (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 18 :=
  by_window ([g282p7, g282p5, g282p1, g282p2] : List (Rule (edge g282))).get 18 0 9 (by decide) (by decide)

def g281p6 : Rule (edge g281) :=
  labelled_rule g281 g16 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg16) (by exact @boundg282) (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 22 :=
  by_window ([g281p8, g281p6] : List (Rule (edge g281))).get 22 0 11 (by decide) (by decide)

theorem boundg280 : Universal (edge g280) 22 :=
  combine_pieces g280 g281 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @boundg281) (by exact @boundg10) (by decide) (by decide)

def g276p1 : Rule (edge g276) :=
  labelled_rule g276 g16 g280 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg16) (by exact @boundg280) (by decide) (by decide)

def g276p12 : Rule (edge g276) :=
  labelled_rule g276 g13 g270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg270) (by decide) (by decide)

theorem targetg276at32 : Universal (edge g276) 32 :=
  ScoreSeed.by_scores ([g276p0, g276p1, g276p12] : List (Rule (edge g276))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g276) (E:=edge g277) (by decide) targetg276at32mid (by decide))

theorem fixed90s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 2 true) 32 :=
  SingleCatalog.placed _ g276 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg276at32) (by decide)

def cell90s1 : ShortWindow.Cell := ⟨90,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 5 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site090Labels ForkSavingsGroup5.site090Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed90s1)⟩

theorem fixed91s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g1) 0 2 true) 32 :=
  SingleCatalog.placed _ g276 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg276at32) (by decide)

def cell91s1 : ShortWindow.Cell := ⟨91,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g0) 9 true (edge ForkSavingsGroup5.g1) 0
    ForkSavingsGroup5.site091Labels ForkSavingsGroup5.site091Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed91s1)⟩

def g291 : Edges 18 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g292 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle12grade : Fin 18 → ℕ := ([0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g292) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g292) middle12grade 32 12 17 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (12,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,false,0), (11,9,false,0), (15,12,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g292) (edge g12) middle12grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g293 : Edges 17 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg293 : Universal (edge g293) 18 :=
  LeafCertificates.relabel g293 g197 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg197) (by decide)

def g291p0 : Rule (edge g291) :=
  labelled_rule g291 g293 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg293) (by exact @boundg16) (by decide) (by decide)

def g294 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g295 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11)]

def g296 : Edges 12 := [(0,1), (0,5), (0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9)]

noncomputable def middle13grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g296) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g296) middle13grade 20 8 11 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (10,9,false,0), (11,9,false,0), (8,5,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g296) (edge g12) middle13grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g297 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10)]

theorem boundg297 : Universal (edge g297) 12 :=
  LeafCertificates.relabel g297 g217 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg217) (by decide)

def g295p0 : Rule (edge g295) :=
  labelled_rule g295 g297 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg297) (by exact @boundg16) (by decide) (by decide)

def g298 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg298 : Universal (edge g298) 14 :=
  LeafCertificates.relabel g298 PendantCorners08.g52 ([0, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg52) (by decide)

def g295p9 : Rule (edge g295) :=
  labelled_rule g295 g16 g298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg16) (by exact @boundg298) (by decide) (by decide)

def g295p1 : Rule (edge g295) :=
  labelled_rule g295 g10 g240 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg10) (by exact @boundg240) (by decide) (by decide)

theorem boundg295 : Universal (edge g295) 20 :=
  ScoreSeed.by_scores ([g295p0, g295p9, g295p1] : List (Rule (edge g295))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g295) (E:=edge g296) (by decide) middle13 (by decide))

theorem boundg294 : Universal (edge g294) 20 :=
  combine_pieces g294 g295 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @boundg295) (by exact @boundg8) (by decide) (by decide)

def g291p12 : Rule (edge g291) :=
  labelled_rule g291 g5 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg5) (by exact @boundg294) (by decide) (by decide)

def g299 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g300 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

noncomputable def middle14grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g300) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g300) middle14grade 26 10 13 {9}
    [(0,9,true,0), (10,9,true,0), (12,9,false,0), (1,0,false,0), (5,0,false,0), (13,12,false,0), (14,12,false,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g300) (edge g12) middle14grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g301 : Edges 14 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g302 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg302 : Universal (edge g302) 12 :=
  combine_pieces g302 g68 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg68) (by exact @boundg4) (by decide) (by decide)

theorem boundg301 : Universal (edge g301) 16 :=
  combine_pieces g301 g68 g302 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg68) (by exact @boundg302) (by decide) (by decide)

def g300p0 : Rule (edge g300) :=
  labelled_rule g300 g301 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg301) (by exact @boundg16) (by decide) (by decide)

def g300p9 : Rule (edge g300) :=
  labelled_rule g300 g5 g298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg5) (by exact @boundg298) (by decide) (by decide)

def g303 : Edges 14 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

theorem boundg303 : Universal (edge g303) 22 :=
  LeafCertificates.relabel g303 g262 ([0, 5, 6, 7, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg262) (by decide)

def g300p2 : Rule (edge g300) :=
  labelled_rule g300 g16 g303 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg16) (by exact @boundg303) (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 26 :=
  ScoreSeed.by_scores ([g300p0, g300p9, g300p2] : List (Rule (edge g300))).get 26 10 13 (by decide) middle14

theorem boundg299 : Universal (edge g299) 26 :=
  combine_pieces g299 g300 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg300) (by exact @boundg8) (by decide) (by decide)

def g291p9 : Rule (edge g291) :=
  labelled_rule g291 g16 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg16) (by exact @boundg299) (by decide) (by decide)

theorem proofr92s0 : Universal (edge g291) 32 :=
  ScoreSeed.by_scores ([g291p0, g291p12, g291p9] : List (Rule (edge g291))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g291) (E:=edge g292) (by decide) middle12 (by decide))

theorem fixed92s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 2 false) 32 :=
  SingleCatalog.placed _ g291 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr92s0) (by decide)

def cell92s0 : ShortWindow.Cell := ⟨92,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 1 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site092Labels ForkSavingsGroup5.site092Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed92s0)⟩

theorem fixed93s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 2 false) 32 :=
  SingleCatalog.placed _ g291 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr92s0) (by decide)

def cell93s0 : ShortWindow.Cell := ⟨93,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 5 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site093Labels ForkSavingsGroup5.site093Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed93s0)⟩

theorem fixed94s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 2 false) 32 :=
  SingleCatalog.placed _ g291 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr92s0) (by decide)

def cell94s0 : ShortWindow.Cell := ⟨94,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 9 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site094Labels ForkSavingsGroup5.site094Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed94s0)⟩

def g304 : Edges 18 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g305 : Edges 18 := [(0,1), (0,5), (0,9), (0,12), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle15grade : Fin 18 → ℕ := ([0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g305) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g305) middle15grade 32 12 17 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (12,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,false,0), (11,9,false,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g305) (edge g12) middle15grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g306 : Edges 17 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg306 : Universal (edge g306) 18 :=
  combine_pieces g306 g68 g252 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg68) (by exact @boundg252) (by decide) (by decide)

def g304p0 : Rule (edge g304) :=
  labelled_rule g304 g306 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg306) (by exact @boundg16) (by decide) (by decide)

def g304p12 : Rule (edge g304) :=
  labelled_rule g304 g13 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg294) (by decide) (by decide)

def g307 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g308 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,9), (12,13), (12,14)]

noncomputable def middle16grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g308) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g308) middle16grade 26 10 13 {9}
    [(0,9,true,0), (10,9,true,0), (12,9,false,0), (1,0,false,0), (5,0,false,0), (13,12,true,0), (14,12,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g308) (edge g12) middle16grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g309 : Edges 14 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g310 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg310 : Universal (edge g310) 12 :=
  combine_pieces g310 g68 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg68) (by exact @boundg39) (by decide) (by decide)

theorem boundg309 : Universal (edge g309) 16 :=
  combine_pieces g309 g68 g310 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg68) (by exact @boundg310) (by decide) (by decide)

def g308p0 : Rule (edge g308) :=
  labelled_rule g308 g309 g16 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg309) (by exact @boundg16) (by decide) (by decide)

def g308p1 : Rule (edge g308) :=
  labelled_rule g308 g10 g257 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 15 (by exact @boundg10) (by exact @boundg257) (by decide) (by decide)

def g311 : Edges 14 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

theorem boundg311 : Universal (edge g311) 22 :=
  LeafCertificates.relabel g311 g281 ([0, 5, 6, 7, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg281) (by decide)

def g308p2 : Rule (edge g308) :=
  labelled_rule g308 g16 g311 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg16) (by exact @boundg311) (by decide) (by decide)

def g308p9 : Rule (edge g308) :=
  labelled_rule g308 g13 g298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg13) (by exact @boundg298) (by decide) (by decide)

theorem boundg308 : Universal (edge g308) 26 :=
  ScoreSeed.by_scores ([g308p0, g308p1, g308p2, g308p9] : List (Rule (edge g308))).get 26 10 13 (by decide) middle16

theorem boundg307 : Universal (edge g307) 26 :=
  combine_pieces g307 g308 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg308) (by exact @boundg8) (by decide) (by decide)

def g304p9 : Rule (edge g304) :=
  labelled_rule g304 g16 g307 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg16) (by exact @boundg307) (by decide) (by decide)

theorem proofr92s1 : Universal (edge g304) 32 :=
  ScoreSeed.by_scores ([g304p0, g304p12, g304p9] : List (Rule (edge g304))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g304) (E:=edge g305) (by decide) middle15 (by decide))

theorem fixed92s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 2 true) 32 :=
  SingleCatalog.placed _ g304 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell92s1 : ShortWindow.Cell := ⟨92,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 1 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site092Labels ForkSavingsGroup5.site092Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed92s1)⟩

theorem fixed93s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 2 true) 32 :=
  SingleCatalog.placed _ g304 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell93s1 : ShortWindow.Cell := ⟨93,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 5 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site093Labels ForkSavingsGroup5.site093Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed93s1)⟩

theorem fixed94s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g12) 0 2 true) 32 :=
  SingleCatalog.placed _ g304 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr92s1) (by decide)

def cell94s1 : ShortWindow.Cell := ⟨94,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g11) 9 true (edge ForkSavingsGroup5.g12) 0
    ForkSavingsGroup5.site094Labels ForkSavingsGroup5.site094Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed94s1)⟩

def g312 : Edges 18 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g313 : Edges 18 := [(0,1), (0,7), (2,1), (2,3), (2,12), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle17grade : Fin 18 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g313) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g313) middle17grade 32 12 18 {3}
    [(2,3,false,0), (1,2,true,0), (12,2,true,0), (0,1,false,0), (15,12,true,0), (13,12,false,0), (7,0,true,0), (16,15,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (17,15,true,0), (14,12,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g313) (edge g12) middle17grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g314 : Edges 17 := [(1,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g315 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg315 : Universal (edge g315) 12 :=
  LeafCertificates.relabel g315 PortBatch.g613 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg314 : Universal (edge g314) 19 :=
  combine_pieces g314 g315 g302 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    12 12 (by exact @boundg315) (by exact @boundg302) (by decide) (by decide)

def g312p2 : Rule (edge g312) :=
  labelled_rule g312 g314 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg314) (by exact @boundg16) (by decide) (by decide)

def g316 : Edges 17 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (11,2), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g317 : Edges 13 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,2), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g318 : Edges 9 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3)]

theorem boundg318 : Universal (edge g318) 10 :=
  LeafCertificates.relabel g318 g44 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg44) (by decide)

def g317p7 : Rule (edge g317) :=
  labelled_rule g317 g5 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg5) (by exact @boundg318) (by decide) (by decide)

def g319 : Edges 12 := [(2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg319 : Universal (edge g319) 16 :=
  combine_pieces g319 g238 g12 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg238) (by exact @boundg12) (by decide) (by decide)

def g317p1 : Rule (edge g317) :=
  labelled_rule g317 g16 g319 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg16) (by exact @boundg319) (by decide) (by decide)

theorem boundg317 : Universal (edge g317) 20 :=
  by_window ([g317p7, g317p1] : List (Rule (edge g317))).get 20 0 10 (by decide) (by decide)

theorem boundg316 : Universal (edge g316) 20 :=
  combine_pieces g316 g317 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @boundg317) (by exact @boundg68) (by decide) (by decide)

def g312p7 : Rule (edge g312) :=
  labelled_rule g312 g16 g316 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg16) (by exact @boundg316) (by decide) (by decide)

theorem proofr97s0 : Universal (edge g312) 32 :=
  ScoreSeed.by_scores ([g312p2, g312p7] : List (Rule (edge g312))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g312) (E:=edge g313) (by decide) middle17 (by decide))

theorem fixed97s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g37) 2 2 false) 32 :=
  SingleCatalog.placed _ g312 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr97s0) (by decide)

def cell97s0 : ShortWindow.Cell := ⟨97,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g36) 3 true (edge ForkSavingsGroup5.g37) 2
    ForkSavingsGroup5.site097Labels ForkSavingsGroup5.site097Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed97s0)⟩

theorem fixed98s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g37) 2 2 false) 32 :=
  SingleCatalog.placed _ g312 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr97s0) (by decide)

def cell98s0 : ShortWindow.Cell := ⟨98,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g36) 7 true (edge ForkSavingsGroup5.g37) 2
    ForkSavingsGroup5.site098Labels ForkSavingsGroup5.site098Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed98s0)⟩

def g320 : Edges 18 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,0), (7,8), (9,8), (10,8), (11,8), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g321 : Edges 18 := [(0,1), (0,7), (2,1), (2,3), (2,12), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle18grade : Fin 18 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g321) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g321) middle18grade 32 12 18 {3}
    [(2,3,false,0), (1,2,true,0), (12,2,true,0), (0,1,false,0), (15,12,true,0), (13,12,false,0), (7,0,true,0), (16,15,false,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (17,15,false,0), (14,12,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g321) (edge g12) middle18grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg12) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g322 : Edges 17 := [(1,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg322 : Universal (edge g322) 19 :=
  combine_pieces g322 g315 g310 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    12 12 (by exact @boundg315) (by exact @boundg310) (by decide) (by decide)

def g320p2 : Rule (edge g320) :=
  labelled_rule g320 g322 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg322) (by exact @boundg16) (by decide) (by decide)

def g323 : Edges 17 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (11,2), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g324 : Edges 13 := [(1,0), (1,2), (3,2), (4,3), (5,3), (6,3), (7,2), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g324p7 : Rule (edge g324) :=
  labelled_rule g324 g13 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg13) (by exact @boundg318) (by decide) (by decide)

def g325 : Edges 12 := [(2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg325 : Universal (edge g325) 15 :=
  combine_pieces g325 g257 g12 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg257) (by exact @boundg12) (by decide) (by decide)

def g324p1 : Rule (edge g324) :=
  labelled_rule g324 g16 g325 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg16) (by exact @boundg325) (by decide) (by decide)

theorem boundg324 : Universal (edge g324) 20 :=
  by_window ([g324p7, g324p1] : List (Rule (edge g324))).get 20 0 10 (by decide) (by decide)

theorem boundg323 : Universal (edge g323) 20 :=
  combine_pieces g323 g324 g68 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @boundg324) (by exact @boundg68) (by decide) (by decide)

def g320p7 : Rule (edge g320) :=
  labelled_rule g320 g16 g323 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg16) (by exact @boundg323) (by decide) (by decide)

theorem proofr97s1 : Universal (edge g320) 32 :=
  ScoreSeed.by_scores ([g320p2, g320p7] : List (Rule (edge g320))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g320) (E:=edge g321) (by decide) middle18 (by decide))

theorem fixed97s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g37) 2 2 true) 32 :=
  SingleCatalog.placed _ g320 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr97s1) (by decide)

def cell97s1 : ShortWindow.Cell := ⟨97,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g36) 3 true (edge ForkSavingsGroup5.g37) 2
    ForkSavingsGroup5.site097Labels ForkSavingsGroup5.site097Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed97s1)⟩

theorem fixed98s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g37) 2 2 true) 32 :=
  SingleCatalog.placed _ g320 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr97s1) (by decide)

def cell98s1 : ShortWindow.Cell := ⟨98,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g36) 7 true (edge ForkSavingsGroup5.g37) 2
    ForkSavingsGroup5.site098Labels ForkSavingsGroup5.site098Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed98s1)⟩

def cells : List ShortWindow.Cell := [cell80s1, cell80s0, cell81s0, cell81s1, cell82s0, cell82s1, cell83s1, cell83s0, cell84s0, cell84s1, cell85s0, cell85s1, cell86s0, cell87s0, cell87s1, cell88s0, cell89s0, cell88s1, cell89s1, cell90s0, cell91s0, cell90s1, cell91s1, cell92s0, cell93s0, cell94s0, cell92s1, cell93s1, cell94s1, cell97s0, cell98s0, cell97s1, cell98s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group4
