import Sumner_EqualScore
import Sumner_LeafTrials
import Sumner_NearPieces
import Sumner_PendantPiecesLayer07x02
import Sumner_PilotChildren02
import Sumner_PilotChildren07
import Sumner_PilotChildren19
import Sumner_PilotChildren24
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases05
import Sumner_PortCases06
import Sumner_PortCases10
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow02
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g1 : Edges 4 := [(1,0), (2,1), (3,1)]

def g2 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

theorem boundg1 : Universal (edge g1) 5 :=
  LeafCertificates.relabel g1 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg2 : Universal (edge g2) 13 :=
  LeafCertificates.relabel g2 SingleBranchCases.c05676e477ead01d5 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c81b3a7955cdf5424) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g3 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0), (9,8), (10,9), (11,9)]

def g4 : Edges 3 := []

def g5 : Edges 5 := []

def g6 : Edges 6 := [(0,1), (2,0), (3,2), (4,3), (5,3)]

theorem boundg5 : Universal (edge g5) 5 :=
  LeafCertificates.relabel g5 LeafTrials.g4 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @LeafTrials.boundg4) (by decide)

theorem boundg6 : Universal (edge g6) 7 :=
  LeafCertificates.relabel g6 PortBatch.g584 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g3p2 : Rule (edge g3) :=
  labelled_rule g3 g5 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 2 := []

def g8 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0)]

theorem boundg7 : Universal (edge g7) 2 :=
  LeafCertificates.relabel g7 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg8 : Universal (edge g8) 13 :=
  LeafCertificates.relabel g8 SingleBranchCases.c585c15bac3680d99 ([5, 0, 1, 2, 3, 4, 7, 8, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cf754926077ac1ba8) (by decide)

def g3p9 : Rule (edge g3) :=
  labelled_rule g3 g7 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 13 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g9 : Edges 3 := [(1,0), (2,0)]

def g10 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2)]

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg10 : Universal (edge g10) 12 :=
  LeafCertificates.relabel g10 PendantCases.g679 ([7, 0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg679) (by decide)

def g3p8 : Rule (edge g3) :=
  labelled_rule g3 g9 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 17 :=
  by_window ([g3p2, g3p9, g3p8] : List (Rule (edge g3))).get 17 2 7 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 3 :=
  LeafCertificates.relabel g4 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g0p8 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  by_window ([g0p0, g0p8] : List (Rule (edge g0))).get 30 5 3 (by decide) (by decide)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g11 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g12 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg12 : Universal (edge g12) 6 :=
  LeafCertificates.relabel g12 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

def g11p0 : Rule (edge g11) :=
  labelled_rule g11 g12 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg12) (by exact @boundg2) (by decide) (by decide)

def g13 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g14 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (5,4), (6,4)]

def g15 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg15 : Universal (edge g15) 4 :=
  LeafCertificates.relabel g15 PortPilot.g29 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g14p4 : Rule (edge g14) :=
  labelled_rule g14 g7 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg7) (by exact @boundg15) (by decide) (by decide)

def g16 : Edges 0 := []

def g17 : Edges 6 := [(0,1), (2,0), (2,3), (4,2), (5,4)]

theorem boundg16 : Universal (edge g16) 0 :=
  LeafCertificates.relabel g16 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg17 : Universal (edge g17) 6 :=
  LeafCertificates.relabel g17 PilotChildren.g727 ([0, 4, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g14p5 : Rule (edge g14) :=
  labelled_rule g14 g16 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  by_window ([g14p4, g14p5] : List (Rule (edge g14))).get 8 0 4 (by decide) (by decide)

def g13p2 : Rule (edge g13) :=
  labelled_rule g13 g5 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @boundg5) (by exact @boundg14) (by decide) (by decide)

def g18 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9)]

theorem boundg18 : Universal (edge g18) 14 :=
  LeafCertificates.relabel g18 SingleBranchCases.c3dfe50edbf9c4a89 ([1, 0, 4, 5, 6, 7, 8, 9, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.ccafd2d9d865900d9) (by decide)

def g13p10 : Rule (edge g13) :=
  labelled_rule g13 g7 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg7) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (10,8), (11,10)]

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g5 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 6 (by exact @boundg5) (by exact @boundg17) (by decide) (by decide)

def g20 : Edges 2 := [(1,0)]

def g21 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2)]

theorem boundg20 : Universal (edge g20) 2 :=
  LeafCertificates.relabel g20 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

theorem boundg21 : Universal (edge g21) 12 :=
  LeafCertificates.relabel g21 SingleBranchCases.cc273e4252605dfde ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c89626ed476ad41e4) (by decide)

def g19p8 : Rule (edge g19) :=
  labelled_rule g19 g20 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1]).get
    2 12 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

def g22 : Edges 4 := [(0,1), (2,0), (3,2)]

def g23 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg22 : Universal (edge g22) 4 :=
  LeafCertificates.relabel g22 PortPilot.g12 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem boundg23 : Universal (edge g23) 11 :=
  LeafCertificates.relabel g23 LeafTrials.g25 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g22 g23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 11 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 16 :=
  by_window ([g19p2, g19p8, g19p0] : List (Rule (edge g19))).get 16 2 6 (by decide) (by decide)

def g13p11 : Rule (edge g13) :=
  labelled_rule g13 g16 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11)]).get
    0 16 (by exact @boundg16) (by exact @boundg19) (by decide) (by decide)

def g13p8 : Rule (edge g13) :=
  labelled_rule g13 g9 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg9) (by exact @boundg21) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 18 :=
  by_window ([g13p2, g13p10, g13p11, g13p8] : List (Rule (edge g13))).get 18 0 8 (by decide) (by decide)

def g11p8 : Rule (edge g11) :=
  labelled_rule g11 g13 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 3 (by exact @boundg13) (by exact @boundg4) (by decide) (by decide)

theorem targetg11at32 : Universal (edge g11) 32 :=
  by_window ([g11p0, g11p8] : List (Rule (edge g11))).get 32 6 3 (by decide) (by decide)

theorem case1 : Universal (edge g11) 32 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg11at32) (by decide)

def g24 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g25 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg25 : Universal (edge g25) 6 :=
  LeafCertificates.relabel g25 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g25 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg25) (by exact @boundg2) (by decide) (by decide)

def g26 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0), (9,8), (9,10), (9,11)]

def g27 : Edges 6 := [(0,1), (2,0), (3,2), (3,4), (3,5)]

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 PilotChildren.g906 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

def g26p2 : Rule (edge g26) :=
  labelled_rule g26 g5 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg5) (by exact @boundg27) (by decide) (by decide)

def g28 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0)]

theorem boundg28 : Universal (edge g28) 13 :=
  combine_pieces g28 g8 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    13 2 (by exact @boundg8) (by exact @boundg7) (by decide) (by decide)

def g26p9 : Rule (edge g26) :=
  labelled_rule g26 g16 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg16) (by exact @boundg28) (by decide) (by decide)

def g29 : Edges 3 := [(0,1), (0,2)]

theorem boundg29 : Universal (edge g29) 4 :=
  LeafCertificates.relabel g29 g9 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg9) (by decide)

def g26p8 : Rule (edge g26) :=
  labelled_rule g26 g29 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg29) (by exact @boundg10) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 17 :=
  by_window ([g26p2, g26p9, g26p8] : List (Rule (edge g26))).get 17 0 8 (by decide) (by decide)

def g24p8 : Rule (edge g24) :=
  labelled_rule g24 g26 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg26) (by exact @boundg4) (by decide) (by decide)

theorem targetg24at30 : Universal (edge g24) 30 :=
  by_window ([g24p0, g24p8] : List (Rule (edge g24))).get 30 6 3 (by decide) (by decide)

theorem case2 : Universal (edge g24) 30 :=
  LeafCertificates.relabel g24 g24 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg24at30) (by decide)

def g30 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g31 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg31 : Universal (edge g31) 7 :=
  LeafCertificates.relabel g31 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g30p0 : Rule (edge g30) :=
  labelled_rule g30 g31 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg31) (by exact @boundg2) (by decide) (by decide)

def g32 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13)]

def g33 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (12,13)]

def g34 : Edges 2 := [(0,1)]

theorem boundg34 : Universal (edge g34) 2 :=
  LeafCertificates.relabel g34 g20 ([1, 0]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g34 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg34) (by exact @boundg2) (by decide) (by decide)

def g35 : Edges 8 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (6,7)]

theorem boundg35 : Universal (edge g35) 10 :=
  LeafCertificates.relabel g35 SingleBranchCases.c08d53ae582677b5c ([1, 2, 3, 4, 5, 6, 0, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca3d4ea2d8f6e19b1) (by decide)

def g33p2 : Rule (edge g33) :=
  labelled_rule g33 g5 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 10 (by exact @boundg5) (by exact @boundg35) (by decide) (by decide)

def g36 : Edges 13 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

theorem boundg36 : Universal (edge g36) 18 :=
  LeafCertificates.relabel g36 SingleBranchCases.c92c2747f5219a0d8 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8dabe8b4ed8a66c4) (by decide)

def g33p12 : Rule (edge g33) :=
  labelled_rule g33 g16 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 18 (by exact @boundg16) (by exact @boundg36) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 20 :=
  by_window ([g33p0, g33p2, g33p12] : List (Rule (edge g33))).get 20 0 10 (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 20 :=
  combine_pieces g32 g33 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg33) (by exact @boundg7) (by decide) (by decide)

def g30p14 : Rule (edge g30) :=
  labelled_rule g30 g16 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg16) (by exact @boundg32) (by decide) (by decide)

theorem targetg30at32 : Universal (edge g30) 32 :=
  by_window ([g30p0, g30p14] : List (Rule (edge g30))).get 32 0 13 (by decide) (by decide)

theorem case3 : Universal (edge g30) 32 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg30at32) (by decide)

def g37 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def roottargetg37at30 : Rooting (rev (edge g37)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 13, 13]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg37at30 : Universal (edge g37) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g37) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg37at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case4 : Universal (edge g37) 30 :=
  LeafCertificates.relabel g37 g37 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg37at30) (by decide)

def g38 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg38at32 : Rooting (rev (edge g38)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 12, 14, 14]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg38at32 : Universal (edge g38) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g38) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg38at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case5 : Universal (edge g38) 32 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg38at32) (by decide)

def g39 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g40 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g41 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

theorem boundg40 : Universal (edge g40) 8 :=
  LeafCertificates.relabel g40 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg41 : Universal (edge g41) 13 :=
  LeafCertificates.relabel g41 SingleBranchCases.c4e3428bba522ac19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c3bd25ea0f722963d) (by decide)

def g39p0 : Rule (edge g39) :=
  labelled_rule g39 g40 g41 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg40) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8)]

theorem boundg42 : Universal (edge g42) 20 :=
  LeafCertificates.relabel g42 SingleBranchCases.c35e8e964dd0338b2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @SingleBranchCases.c56e1dbc6bcc42ffb) (by decide)

def g39p12 : Rule (edge g39) :=
  labelled_rule g39 g9 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg9) (by exact @boundg42) (by decide) (by decide)

theorem targetg39at34 : Universal (edge g39) 34 :=
  by_window ([g39p0, g39p12] : List (Rule (edge g39))).get 34 4 13 (by decide) (by decide)

theorem case6 : Universal (edge g39) 34 :=
  LeafCertificates.relabel g39 g39 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg39at34) (by decide)

def g43 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def g44 : Edges 15 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (11,0), (12,11), (12,13), (12,14)]

theorem boundg44 : Universal (edge g44) 17 :=
  combine_pieces g44 g26 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg26) (by exact @boundg4) (by decide) (by decide)

def g43p8 : Rule (edge g43) :=
  labelled_rule g43 g44 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg44) (by exact @boundg16) (by decide) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g25 g41 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg25) (by exact @boundg41) (by decide) (by decide)

theorem targetg43at30 : Universal (edge g43) 30 :=
  by_window ([g43p8, g43p0] : List (Rule (edge g43))).get 30 6 0 (by decide) (by decide)

theorem case7 : Universal (edge g43) 30 :=
  LeafCertificates.relabel g43 g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg43at30) (by decide)

def g45 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g31 g41 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg31) (by exact @boundg41) (by decide) (by decide)

def g46 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13)]

def g47 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13)]

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g34 g41 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg34) (by exact @boundg41) (by decide) (by decide)

def g48 : Edges 13 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7), (11,0), (11,12)]

def g49 : Edges 13 := [(0,11), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (7,0), (7,8), (7,9), (7,10), (12,11)]

def g50 : Edges 1 := []

theorem boundg50 : Universal (edge g50) 1 :=
  LeafCertificates.relabel g50 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

noncomputable def middle0grade : Fin 13 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g49) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) middle0grade 22 10 12 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (11,0,true,0), (7,0,false,0), (12,11,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g50) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg50) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g51 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (10,0), (10,11)]

def g52 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8)]

def g53 : Edges 4 := []

theorem boundg53 : Universal (edge g53) 4 :=
  LeafCertificates.relabel g53 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

def g52p2 : Rule (edge g52) :=
  labelled_rule g52 g53 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg53) (by exact @boundg15) (by decide) (by decide)

def g54 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg54 : Universal (edge g54) 9 :=
  LeafCertificates.relabel g54 DeferredCases.g16 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

def g52p0 : Rule (edge g52) :=
  labelled_rule g52 g34 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 9 (by exact @boundg34) (by exact @boundg54) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 13 :=
  by_window ([g52p2, g52p0] : List (Rule (edge g52))).get 13 2 4 (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 13 :=
  combine_pieces g51 g52 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    13 3 (by exact @boundg52) (by exact @boundg4) (by decide) (by decide)

def g48p7 : Rule (edge g48) :=
  labelled_rule g48 g51 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg51) (by exact @boundg16) (by decide) (by decide)

def g55 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (7,6), (8,6), (9,6)]

theorem boundg55 : Universal (edge g55) 12 :=
  LeafCertificates.relabel g55 SingleBranchCases.c5fe7407cc4bd797a ([8, 4, 5, 6, 7, 9, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @SingleBranchCases.ca3335373f6aa1caf) (by decide)

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g34 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 12 (by exact @boundg34) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (10,0), (10,11)]

def g57 : Edges 12 := [(0,10), (1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (6,9), (11,10)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g57) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g57) middle1grade 20 9 10 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (10,0,true,0), (6,0,false,0), (11,10,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g57) (edge g50) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg50) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g58 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (9,0), (9,10)]

theorem boundg58 : Universal (edge g58) 11 :=
  LeafCertificates.relabel g58 SingleBranchCases.c6e2caeb0514de694 ([0, 1, 5, 6, 7, 8, 2, 3, 4, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.cda6262c3ac0b9a77) (by decide)

def g56p6 : Rule (edge g56) :=
  labelled_rule g56 g58 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg58) (by exact @boundg16) (by decide) (by decide)

def g59 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5)]

theorem boundg59 : Universal (edge g59) 11 :=
  LeafCertificates.relabel g59 NearLeaf.g137 ([8, 1, 0, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg137) (by decide)

def g56p0 : Rule (edge g56) :=
  labelled_rule g56 g34 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 11 (by exact @boundg34) (by exact @boundg59) (by decide) (by decide)

def g60 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,5), (7,5), (8,5), (9,0), (9,10)]

def g61 : Edges 8 := [(1,0), (2,1), (3,1), (5,4), (6,4), (7,4)]

theorem boundg61 : Universal (edge g61) 9 :=
  LeafCertificates.relabel g61 PortBatch.g374 ([5, 0, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

def g60p0 : Rule (edge g60) :=
  labelled_rule g60 g34 g61 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg34) (by exact @boundg61) (by decide) (by decide)

def g62 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (5,4), (6,4), (7,4), (8,0), (8,9)]

def g63 : Edges 7 := [(1,0), (2,1), (4,3), (5,3), (6,3)]

theorem boundg63 : Universal (edge g63) 7 :=
  LeafCertificates.relabel g63 NearLeaf.g26 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

def g62p0 : Rule (edge g62) :=
  labelled_rule g62 g34 g63 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg34) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (5,4), (6,4), (7,0), (7,8)]

def g65 : Edges 6 := [(1,0), (2,1), (4,3), (5,3)]

theorem boundg65 : Universal (edge g65) 6 :=
  LeafCertificates.relabel g65 PortBatch.g105 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

def g64p0 : Rule (edge g64) :=
  labelled_rule g64 g34 g65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg34) (by exact @boundg65) (by decide) (by decide)

def g66 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (5,4), (6,0), (6,7)]

def g67 : Edges 5 := [(1,0), (2,1), (4,3)]

theorem boundg67 : Universal (edge g67) 5 :=
  LeafCertificates.relabel g67 PortPilot.g21 ([2, 1, 3, 0, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g34 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg34) (by exact @boundg67) (by decide) (by decide)

def g68 : Edges 7 := [(0,1), (0,4), (2,1), (3,2), (5,0), (5,6)]

def g69 : Edges 4 := [(1,0), (2,1)]

theorem boundg69 : Universal (edge g69) 4 :=
  LeafCertificates.relabel g69 PortBatch.g312 ([2, 0, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

def g68p0 : Rule (edge g68) :=
  labelled_rule g68 g34 g69 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg34) (by exact @boundg69) (by decide) (by decide)

def g70 : Edges 6 := [(0,1), (0,4), (2,1), (3,2)]

def g71 : Edges 5 := [(0,1), (0,4), (2,1), (3,2)]

theorem boundg71 : Universal (edge g71) 5 :=
  LeafCertificates.relabel g71 PilotChildren.g277 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PilotChildren.boundg277) (by decide)

theorem boundg70 : Universal (edge g70) 6 :=
  combine_pieces g70 g71 g50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg71) (by exact @boundg50) (by decide) (by decide)

def g68p5 : Rule (edge g68) :=
  labelled_rule g68 g16 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg16) (by exact @boundg70) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 8 :=
  by_window ([g68p0, g68p5] : List (Rule (edge g68))).get 8 0 4 (by decide) (by decide)

def g66p5 : Rule (edge g66) :=
  labelled_rule g66 g16 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg16) (by exact @boundg68) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 10 :=
  by_window ([g66p0, g66p5] : List (Rule (edge g66))).get 10 0 5 (by decide) (by decide)

def g64p5 : Rule (edge g64) :=
  labelled_rule g64 g16 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg16) (by exact @boundg66) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 12 :=
  by_window ([g64p0, g64p5] : List (Rule (edge g64))).get 12 0 6 (by decide) (by decide)

def g62p5 : Rule (edge g62) :=
  labelled_rule g62 g16 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg16) (by exact @boundg64) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 14 :=
  by_window ([g62p0, g62p5] : List (Rule (edge g62))).get 14 0 7 (by decide) (by decide)

def g60p3 : Rule (edge g60) :=
  labelled_rule g60 g16 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg16) (by exact @boundg62) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 18 :=
  by_window ([g60p0, g60p3] : List (Rule (edge g60))).get 18 0 9 (by decide) (by decide)

def g56p3 : Rule (edge g56) :=
  labelled_rule g56 g16 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @boundg16) (by exact @boundg60) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 20 :=
  ScoreSeed.by_scores ([g56p6, g56p0, g56p3] : List (Rule (edge g56))).get 20 9 10 (by decide) (PortOrder.turn_middle (D:=edge g56) (E:=edge g57) (by decide) middle1 (by decide))

def g48p3 : Rule (edge g48) :=
  labelled_rule g48 g16 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 20 (by exact @boundg16) (by exact @boundg56) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 22 :=
  ScoreSeed.by_scores ([g48p7, g48p0, g48p3] : List (Rule (edge g48))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge g48) (E:=edge g49) (by decide) middle0 (by decide))

def g47p3 : Rule (edge g47) :=
  labelled_rule g47 g16 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 22 (by exact @boundg16) (by exact @boundg48) (by decide) (by decide)

def g72 : Edges 8 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g73 : Edges 5 := [(2,1), (3,1), (4,1)]

theorem boundg73 : Universal (edge g73) 6 :=
  LeafCertificates.relabel g73 DeferredCases.g5 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

def g72p0 : Rule (edge g72) :=
  labelled_rule g72 g34 g73 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg34) (by exact @boundg73) (by decide) (by decide)

def g74 : Edges 7 := [(0,1), (0,2), (3,2), (4,2), (5,0), (5,6)]

def g75 : Edges 4 := [(2,1), (3,1)]

theorem boundg75 : Universal (edge g75) 4 :=
  LeafCertificates.relabel g75 DeferredCases.g56 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g34 g75 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg34) (by exact @boundg75) (by decide) (by decide)

def g76 : Edges 6 := [(0,1), (0,2), (3,2), (4,0), (4,5)]

def g77 : Edges 3 := [(2,1)]

theorem boundg77 : Universal (edge g77) 3 :=
  LeafCertificates.relabel g77 DeferredCases.g82 ([1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g76p0 : Rule (edge g76) :=
  labelled_rule g76 g34 g77 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg34) (by exact @boundg77) (by decide) (by decide)

def g78 : Edges 5 := [(0,1), (0,2), (3,0), (3,4)]

theorem boundg78 : Universal (edge g78) 5 :=
  LeafCertificates.relabel g78 PortBatch.g358 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g76p3 : Rule (edge g76) :=
  labelled_rule g76 g16 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg16) (by exact @boundg78) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 7 :=
  by_window ([g76p0, g76p3] : List (Rule (edge g76))).get 7 0 3 (by decide) (by decide)

def g74p3 : Rule (edge g74) :=
  labelled_rule g74 g16 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg16) (by exact @boundg76) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 9 :=
  by_window ([g74p0, g74p3] : List (Rule (edge g74))).get 9 0 4 (by decide) (by decide)

def g72p3 : Rule (edge g72) :=
  labelled_rule g72 g16 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg16) (by exact @boundg74) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 12 :=
  by_window ([g72p0, g72p3] : List (Rule (edge g72))).get 12 0 6 (by decide) (by decide)

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g5 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 12 (by exact @boundg5) (by exact @boundg72) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 24 :=
  by_window ([g47p0, g47p3, g47p2] : List (Rule (edge g47))).get 24 0 12 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 24 :=
  combine_pieces g46 g47 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    24 2 (by exact @boundg47) (by exact @boundg7) (by decide) (by decide)

def g45p14 : Rule (edge g45) :=
  labelled_rule g45 g16 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg16) (by exact @boundg46) (by decide) (by decide)

theorem targetg45at32 : Universal (edge g45) 32 :=
  by_window ([g45p0, g45p14] : List (Rule (edge g45))).get 32 0 13 (by decide) (by decide)

theorem case8 : Universal (edge g45) 32 :=
  LeafCertificates.relabel g45 g45 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg45at32) (by decide)

def g79 : Edges 18 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g80 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg80 : Universal (edge g80) 8 :=
  LeafCertificates.relabel g80 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

def g79p0 : Rule (edge g79) :=
  labelled_rule g79 g80 g41 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg80) (by exact @boundg41) (by decide) (by decide)

def g79p12 : Rule (edge g79) :=
  labelled_rule g79 g29 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg29) (by exact @boundg42) (by decide) (by decide)

theorem targetg79at34 : Universal (edge g79) 34 :=
  by_window ([g79p0, g79p12] : List (Rule (edge g79))).get 34 4 13 (by decide) (by decide)

theorem case9 : Universal (edge g79) 34 :=
  LeafCertificates.relabel g79 g79 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg79at34) (by decide)

def g81 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (13,12), (14,13), (15,13)]

def g82 : Edges 12 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (9,8), (10,9), (11,9)]

def g83 : Edges 4 := [(0,1), (0,2), (0,3)]

def g84 : Edges 8 := [(0,1), (0,2), (0,3), (5,4), (6,5), (7,5)]

theorem boundg83 : Universal (edge g83) 6 :=
  LeafCertificates.relabel g83 g25 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg25) (by decide)

theorem boundg84 : Universal (edge g84) 9 :=
  LeafCertificates.relabel g84 PilotChildren.g66 ([2, 3, 4, 5, 1, 0, 6, 7]).get false (by decide) (by decide) (by exact @PilotChildren.boundg66) (by decide)

theorem boundg82 : Universal (edge g82) 13 :=
  combine_pieces g82 g83 g84 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg83) (by exact @boundg84) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g81) :=
  PortOrder.labelled g81 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g16 g20 g82 g16) (PortOrder.four_bounds g16 g20 g82 g16 (by exact @boundg16) (by exact @boundg20) (by exact @boundg82) (by exact @boundg16))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g81.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g16 g20 g82 g16) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg81at30 : Universal (edge g81) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g81))).get ([a0] : List (PortOrder.Rule (edge g81))).get 30 15 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g81) 30 :=
  LeafCertificates.relabel g81 g81 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg81at30) (by decide)

def g85 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g86 : Edges 13 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (10,8), (11,10), (12,10)]

def g87 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg87 : Universal (edge g87) 10 :=
  LeafCertificates.relabel g87 PortBatch.g341 ([3, 4, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg86 : Universal (edge g86) 14 :=
  combine_pieces g86 g83 g87 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg83) (by exact @boundg87) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g85) :=
  PortOrder.labelled g85 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g16 g20 g86 g16) (PortOrder.four_bounds g16 g20 g86 g16 (by exact @boundg16) (by exact @boundg20) (by exact @boundg86) (by exact @boundg16))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g85.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g16 g20 g86 g16) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg85at32 : Universal (edge g85) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g85))).get ([a1] : List (PortOrder.Rule (edge g85))).get 32 16 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g85) 32 :=
  LeafCertificates.relabel g85 g85 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg85at32) (by decide)

def g88 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g89 : Edges 14 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g90 : Edges 10 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg90 : Universal (edge g90) 12 :=
  combine_pieces g90 g83 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg83) (by exact @boundg40) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 16 :=
  combine_pieces g89 g83 g90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg83) (by exact @boundg90) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g88) :=
  PortOrder.labelled g88 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g16 g20 g89 g16) (PortOrder.four_bounds g16 g20 g89 g16 (by exact @boundg16) (by exact @boundg20) (by exact @boundg89) (by exact @boundg16))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g88.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g16 g20 g89 g16) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg88at34 : Universal (edge g88) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g88))).get ([a2] : List (PortOrder.Rule (edge g88))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g88) 34 :=
  LeafCertificates.relabel g88 g88 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg88at34) (by decide)

def g91 : Edges 19 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (11,10), (12,1), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g92 : Edges 15 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g93 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g94 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7)]

theorem boundg93 : Universal (edge g93) 10 :=
  LeafCertificates.relabel g93 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg94 : Universal (edge g94) 10 :=
  LeafCertificates.relabel g94 NearLeaf.g11 ([1, 0, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem boundg92 : Universal (edge g92) 17 :=
  combine_pieces g92 g93 g94 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg93) (by exact @boundg94) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g91) :=
  PortOrder.labelled g91 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g16 g20 g92 g16) (PortOrder.four_bounds g16 g20 g92 g16 (by exact @boundg16) (by exact @boundg20) (by exact @boundg92) (by exact @boundg16))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g91.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g16 g20 g92 g16) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg91at36 : Universal (edge g91) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g91))).get ([a3] : List (PortOrder.Rule (edge g91))).get 36 18 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g91) 36 :=
  LeafCertificates.relabel g91 g91 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg91at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow02
