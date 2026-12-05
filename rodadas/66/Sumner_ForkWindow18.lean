import Sumner_EqualScore
import Sumner_LastMixedCounts
import Sumner_LeafTrials
import Sumner_NearPieces
import Sumner_PendantCorners06
import Sumner_PendantCorners08
import Sumner_PendantCorners09
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PilotChildren03
import Sumner_PilotChildren19
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases05
import Sumner_PortCases06
import Sumner_PortCases07
import Sumner_PortCases15
import Sumner_PortCases16
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer06x03
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow18
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (13,12), (14,13), (15,13)]

def g1 : Edges 15 := [(0,9), (0,10), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1), (8,0), (11,8), (12,11), (13,12), (14,12)]

def g2 : Edges 0 := []

def g3 : Edges 7 := [(0,6), (1,0), (2,0), (3,0), (4,0), (5,0)]

def g4 : Edges 8 := [(0,2), (0,3), (1,0), (4,1), (5,4), (6,5), (7,5)]

theorem boundg3 : Universal (edge g3) 11 :=
  LeafCertificates.relabel g3 LeafTrials.g25 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

def g5 : Edges 2 := []

def g6 : Edges 5 := [(0,2), (0,3), (1,0), (4,1)]

theorem boundg5 : Universal (edge g5) 2 :=
  LeafCertificates.relabel g5 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 PortBatch.g245 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

def g4p5 : Rule (edge g4) :=
  labelled_rule g4 g5 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 7 := [(0,2), (0,3), (1,0), (4,1), (5,4), (6,5)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g8 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg8 : Universal (edge g8) 4 :=
  LeafCertificates.relabel g8 PortPilot.g12 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g7p0 : Rule (edge g7) :=
  labelled_rule g7 g8 g5 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg8) (by exact @boundg5) (by decide) (by decide)

def g9 : Edges 6 := [(0,2), (1,0), (3,1), (4,3), (5,4)]

theorem boundg9 : Universal (edge g9) 6 :=
  linear g9 ([4, 3, 5, 2, 1, 0]).get (by decide) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g9 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  by_window ([g7p0, g7p2] : List (Rule (edge g7))).get 8 4 0 (by decide) (by decide)

def g4p6 : Rule (edge g4) :=
  labelled_rule g4 g2 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 8 (by exact @boundg2) (by exact @boundg7) (by decide) (by decide)

def g10 : Edges 3 := [(1,0), (2,0)]

def g11 : Edges 4 := [(0,2), (0,3), (1,0)]

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg11 : Universal (edge g11) 5 :=
  LeafCertificates.relabel g11 NearLeaf.g142 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

def g4p4 : Rule (edge g4) :=
  labelled_rule g4 g10 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 10 :=
  by_window ([g4p5, g4p6, g4p4] : List (Rule (edge g4))).get 10 0 5 (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 17 :=
  combine_pieces g1 g3 g4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    11 10 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g12 : Edges 5 := []

def g13 : Edges 10 := [(0,1), (0,4), (0,5), (3,0), (6,3), (7,6), (8,7), (9,7)]

theorem boundg12 : Universal (edge g12) 5 :=
  LeafCertificates.relabel g12 LeafTrials.g4 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @LeafTrials.boundg4) (by decide)

def g14 : Edges 9 := [(0,1), (0,3), (0,4), (2,0), (5,2), (6,5), (7,6), (8,6)]

def g15 : Edges 1 := []

def g16 : Edges 6 := [(0,1), (0,3), (0,4), (2,0), (5,2)]

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 PortBatch.g119 ([1, 2, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g14p6 : Rule (edge g14) :=
  labelled_rule g14 g5 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg5) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 8 := [(0,1), (0,3), (0,4), (2,0), (5,2), (6,5), (7,6)]

def g18 : Edges 3 := []

theorem boundg18 : Universal (edge g18) 3 :=
  LeafCertificates.relabel g18 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g17p0 : Rule (edge g17) :=
  labelled_rule g17 g8 g18 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg8) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 3 := [(1,0), (2,1)]

def g20 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg19 : Universal (edge g19) 3 :=
  LeafCertificates.relabel g19 NearLeaf.g28 ([2, 0, 1]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

theorem boundg20 : Universal (edge g20) 6 :=
  LeafCertificates.relabel g20 DeferredCases.g6 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g19 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg19) (by exact @boundg20) (by decide) (by decide)

def g21 : Edges 2 := [(1,0)]

def g22 : Edges 5 := [(0,1), (0,3), (0,4), (2,0)]

theorem boundg21 : Universal (edge g21) 2 :=
  LeafCertificates.relabel g21 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

theorem boundg22 : Universal (edge g22) 7 :=
  LeafCertificates.relabel g22 DeferredCases.g38 ([0, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

def g17p5 : Rule (edge g17) :=
  labelled_rule g17 g21 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 10 :=
  by_window ([g17p0, g17p2, g17p5] : List (Rule (edge g17))).get 10 2 3 (by decide) (by decide)

def g14p7 : Rule (edge g14) :=
  labelled_rule g14 g2 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg2) (by exact @boundg17) (by decide) (by decide)

def g23 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg23 : Universal (edge g23) 5 :=
  LeafCertificates.relabel g23 g11 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g23 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg23) (by exact @boundg20) (by decide) (by decide)

def g14p5 : Rule (edge g14) :=
  labelled_rule g14 g10 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg10) (by exact @boundg22) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 12 :=
  by_window ([g14p6, g14p7, g14p2, g14p5] : List (Rule (edge g14))).get 12 0 6 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 1 :=
  LeafCertificates.relabel g15 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem boundg13 : Universal (edge g13) 12 :=
  combine_pieces g13 g14 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g12 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 12 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  by_window ([g0p1, g0p2] : List (Rule (edge g0))).get 30 5 0 (by decide) (by decide)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g24 : Edges 17 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (12,13), (14,12), (15,14), (16,14)]

def g25 : Edges 16 := [(0,9), (0,10), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1), (8,0), (11,8), (11,12), (13,11), (14,13), (15,13)]

def g26 : Edges 9 := [(0,2), (0,3), (1,0), (4,1), (4,5), (6,4), (7,6), (8,6)]

def g27 : Edges 5 := [(0,2), (0,3), (1,0)]

theorem boundg27 : Universal (edge g27) 5 :=
  LeafCertificates.relabel g27 PortBatch.g350 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g26p4 : Rule (edge g26) :=
  labelled_rule g26 g10 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg10) (by exact @boundg27) (by decide) (by decide)

def g28 : Edges 6 := [(0,2), (0,3), (1,0), (4,1), (4,5)]

theorem boundg28 : Universal (edge g28) 8 :=
  LeafCertificates.relabel g28 SingleBranchCases.c799c2a9c2039b151 ([3, 2, 4, 5, 0, 1]).get true (by decide) (by decide) (by exact @SingleBranchCases.cb2d8d0798cef3c69) (by decide)

def g26p6 : Rule (edge g26) :=
  labelled_rule g26 g5 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg5) (by exact @boundg28) (by decide) (by decide)

def g29 : Edges 8 := [(0,2), (0,3), (1,0), (4,1), (4,5), (6,4), (7,6)]

def g29p4 : Rule (edge g29) :=
  labelled_rule g29 g21 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg21) (by exact @boundg27) (by decide) (by decide)

def g29p6 : Rule (edge g29) :=
  labelled_rule g29 g15 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg15) (by exact @boundg28) (by decide) (by decide)

def g30 : Edges 7 := [(0,2), (0,3), (1,0), (4,1), (4,5), (6,4)]

def g30p4 : Rule (edge g30) :=
  labelled_rule g30 g15 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg15) (by exact @boundg27) (by decide) (by decide)

def g31 : Edges 3 := [(0,1), (2,0)]

def g32 : Edges 3 := [(0,1), (0,2)]

theorem boundg31 : Universal (edge g31) 3 :=
  LeafCertificates.relabel g31 g19 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg19) (by decide)

theorem boundg32 : Universal (edge g32) 4 :=
  LeafCertificates.relabel g32 g10 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g31 g32 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg31) (by exact @boundg32) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 9 :=
  by_window ([g30p4, g30p1] : List (Rule (edge g30))).get 9 1 4 (by decide) (by decide)

def g29p7 : Rule (edge g29) :=
  labelled_rule g29 g2 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg2) (by exact @boundg30) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 10 :=
  by_window ([g29p4, g29p6, g29p7] : List (Rule (edge g29))).get 10 0 5 (by decide) (by decide)

def g26p7 : Rule (edge g26) :=
  labelled_rule g26 g2 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg2) (by exact @boundg29) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 12 :=
  by_window ([g26p4, g26p6, g26p7] : List (Rule (edge g26))).get 12 0 5 (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 19 :=
  combine_pieces g25 g3 g26 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 12 (by exact @boundg3) (by exact @boundg26) (by decide) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g25 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg25) (by exact @boundg2) (by decide) (by decide)

def g33 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

def g34 : Edges 10 := [(1,0), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg34 : Universal (edge g34) 13 :=
  LeafCertificates.relabel g34 PendantCases.g760 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg760) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g33 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg33) (by exact @boundg34) (by decide) (by decide)

theorem targetg24at32 : Universal (edge g24) 32 :=
  by_window ([g24p1, g24p0] : List (Rule (edge g24))).get 32 8 0 (by decide) (by decide)

theorem case1 : Universal (edge g24) 32 :=
  LeafCertificates.relabel g24 g24 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg24at32) (by decide)

def g35 : Edges 16 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (13,12), (13,14), (13,15)]

def g36 : Edges 10 := [(0,1), (0,4), (0,5), (3,0), (6,3), (7,6), (7,8), (7,9)]

def g37 : Edges 9 := [(0,1), (0,3), (0,4), (2,0), (5,2), (6,5), (6,7), (6,8)]

def g38 : Edges 8 := [(0,1), (0,3), (0,4), (2,0), (5,2)]

theorem boundg38 : Universal (edge g38) 8 :=
  LeafCertificates.relabel g38 PendantCorners06.g118 ([0, 5, 1, 6, 7, 4, 2, 3]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg118) (by decide)

def g37p6 : Rule (edge g37) :=
  labelled_rule g37 g2 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg39 : Universal (edge g39) 6 :=
  LeafCertificates.relabel g39 g20 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g39 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg39) (by exact @boundg20) (by decide) (by decide)

def g37p5 : Rule (edge g37) :=
  labelled_rule g37 g32 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg32) (by exact @boundg22) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 13 :=
  by_window ([g37p6, g37p2, g37p5] : List (Rule (edge g37))).get 13 0 6 (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 13 :=
  combine_pieces g36 g37 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg37) (by exact @boundg15) (by decide) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g12 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 13 (by exact @boundg12) (by exact @boundg36) (by decide) (by decide)

def g40 : Edges 15 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9)]

def g41 : Edges 13 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9)]

def g42 : Edges 7 := [(0,1), (0,4), (0,5), (3,0), (6,3)]

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 PortBatch.g304 ([1, 2, 6, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g12 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @boundg12) (by exact @boundg42) (by decide) (by decide)

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g21 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inl 1]).get
    2 13 (by exact @boundg21) (by exact @boundg34) (by decide) (by decide)

def g43 : Edges 11 := [(0,1), (0,9), (0,10), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2)]

theorem boundg43 : Universal (edge g43) 16 :=
  LeafCertificates.relabel g43 SingleBranchCases.cf5c54c5ec6446504 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @SingleBranchCases.c127f36bd32948ba9) (by decide)

def g41p9 : Rule (edge g41) :=
  labelled_rule g41 g15 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 16 (by exact @boundg15) (by exact @boundg43) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 18 :=
  by_window ([g41p2, g41p0, g41p9] : List (Rule (edge g41))).get 18 1 8 (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 18 :=
  combine_pieces g40 g41 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg41) (by exact @boundg5) (by decide) (by decide)

def g35p13 : Rule (edge g35) :=
  labelled_rule g35 g2 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg2) (by exact @boundg40) (by decide) (by decide)

theorem targetg35at30 : Universal (edge g35) 30 :=
  by_window ([g35p2, g35p13] : List (Rule (edge g35))).get 30 0 13 (by decide) (by decide)

theorem case2 : Universal (edge g35) 30 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg35at30) (by decide)

def g44 : Edges 17 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (12,13), (14,12), (14,15), (14,16)]

def g45 : Edges 16 := [(0,9), (0,10), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1), (8,0), (11,8), (11,12), (13,11), (13,14), (13,15)]

def g46 : Edges 9 := [(0,2), (0,3), (1,0), (4,1), (4,5), (6,4), (6,7), (6,8)]

def g47 : Edges 8 := [(0,2), (0,3), (1,0), (4,1), (4,5)]

theorem boundg47 : Universal (edge g47) 8 :=
  combine_pieces g47 g28 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg28) (by exact @boundg5) (by decide) (by decide)

def g46p6 : Rule (edge g46) :=
  labelled_rule g46 g2 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg47) (by decide) (by decide)

def g46p4 : Rule (edge g46) :=
  labelled_rule g46 g32 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg27) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 12 :=
  by_window ([g46p6, g46p4] : List (Rule (edge g46))).get 12 0 5 (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 19 :=
  combine_pieces g45 g3 g46 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 12 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

def g44p1 : Rule (edge g44) :=
  labelled_rule g44 g45 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g48 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg48 : Universal (edge g48) 8 :=
  LeafCertificates.relabel g48 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g48 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg48) (by exact @boundg34) (by decide) (by decide)

theorem targetg44at32 : Universal (edge g44) 32 :=
  by_window ([g44p1, g44p0] : List (Rule (edge g44))).get 32 8 0 (by decide) (by decide)

theorem case3 : Universal (edge g44) 32 :=
  LeafCertificates.relabel g44 g44 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg44at32) (by decide)

def g49 : Edges 16 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (13,12), (14,13), (15,13)]

def roottargetg49at30 : Rooting (rev (edge g49)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 0, 7, 0, 0, 0, 1, 12, 13, 13]).get,([1, 0, 1, 2, 2, 2, 2, 2, 3, 2, 2, 2, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg49at30 : Universal (edge g49) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g49) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg49at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case4 : Universal (edge g49) 30 :=
  LeafCertificates.relabel g49 g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg49at30) (by decide)

def g50 : Edges 17 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13), (14,12), (15,14), (16,14)]

def roottargetg50at32 : Rooting (rev (edge g50)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 0, 7, 0, 0, 0, 1, 12, 12, 14, 14]).get,([1, 0, 1, 2, 2, 2, 2, 2, 3, 2, 2, 2, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg50at32 : Universal (edge g50) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g50) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg50at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case5 : Universal (edge g50) 32 :=
  LeafCertificates.relabel g50 g50 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg50at32) (by decide)

def g51 : Edges 16 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (13,12), (13,14), (13,15)]

def g52 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,8), (9,10), (9,11)]

theorem boundg52 : Universal (edge g52) 14 :=
  LeafCertificates.relabel g52 SingleBranchCases.cef709fd2d8ef232f ([1, 7, 8, 9, 10, 11, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7d4632bf9b964768) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g18 g52 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 14 (by exact @boundg18) (by exact @boundg52) (by decide) (by decide)

def g53 : Edges 15 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1)]

def g54 : Edges 13 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1)]

def g55 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0)]

def g56 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0)]

def g57 : Edges 2 := [(0,1)]

theorem boundg56 : Universal (edge g56) 10 :=
  LeafCertificates.relabel g56 PendantCorners09.g54 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg54) (by decide)

theorem boundg57 : Universal (edge g57) 2 :=
  LeafCertificates.relabel g57 g21 ([1, 0]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg55 : Universal (edge g55) 10 :=
  combine_pieces g55 g56 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    10 2 (by exact @boundg56) (by exact @boundg57) (by decide) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g18 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 10 (by exact @boundg18) (by exact @boundg55) (by decide) (by decide)

def g58 : Edges 12 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,1)]

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g5 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8)]).get
    2 10 (by exact @boundg5) (by exact @boundg55) (by decide) (by decide)

def g59 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,1)]

def g60 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,6), (7,0)]

theorem boundg60 : Universal (edge g60) 8 :=
  LeafCertificates.relabel g60 PureSites.g2561 ([1, 2, 3, 4, 5, 7, 6, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg2561) (by decide)

def g59p0 : Rule (edge g59) :=
  labelled_rule g59 g5 g60 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 8 (by exact @boundg5) (by exact @boundg60) (by decide) (by decide)

def g61 : Edges 10 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,1)]

def g62 : Edges 7 := [(1,0), (2,1), (3,1), (4,5), (6,0)]

def g63 : Edges 5 := [(1,0), (2,1), (3,1), (4,0)]

theorem boundg63 : Universal (edge g63) 5 :=
  LeafCertificates.relabel g63 PortBatch.g358 ([1, 0, 3, 4, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg62 : Universal (edge g62) 7 :=
  combine_pieces g62 g63 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg63) (by exact @boundg57) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g5 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6)]).get
    2 7 (by exact @boundg5) (by exact @boundg62) (by decide) (by decide)

def g64 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,1)]

def g65 : Edges 6 := [(1,0), (2,1), (3,4), (5,0)]

theorem boundg65 : Universal (edge g65) 6 :=
  LeafCertificates.relabel g65 PortPilot.g82 ([1, 0, 3, 5, 4, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g64p0 : Rule (edge g64) :=
  labelled_rule g64 g5 g65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5)]).get
    2 6 (by exact @boundg5) (by exact @boundg65) (by decide) (by decide)

def g66 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0)]

theorem boundg66 : Universal (edge g66) 10 :=
  LeafCertificates.relabel g66 PilotChildren.g120 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PilotChildren.boundg120) (by decide)

def g64p8 : Rule (edge g64) :=
  labelled_rule g64 g2 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ())]).get
    0 10 (by exact @boundg2) (by exact @boundg66) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 12 :=
  by_window ([g64p0, g64p8] : List (Rule (edge g64))).get 12 0 6 (by decide) (by decide)

def g61p3 : Rule (edge g61) :=
  labelled_rule g61 g2 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg2) (by exact @boundg64) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 14 :=
  by_window ([g61p0, g61p3] : List (Rule (edge g61))).get 14 0 7 (by decide) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g2 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg2) (by exact @boundg61) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 16 :=
  by_window ([g59p0, g59p3] : List (Rule (edge g59))).get 16 0 8 (by decide) (by decide)

def g58p3 : Rule (edge g58) :=
  labelled_rule g58 g2 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg2) (by exact @boundg59) (by decide) (by decide)

def g67 : Edges 4 := []

def g68 : Edges 7 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,1)]

theorem boundg67 : Universal (edge g67) 4 :=
  LeafCertificates.relabel g67 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

theorem boundg68 : Universal (edge g68) 9 :=
  LeafCertificates.relabel g68 PilotChildren.g116 ([0, 1, 3, 4, 5, 6, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg116) (by decide)

def g58p2 : Rule (edge g58) :=
  labelled_rule g58 g67 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg67) (by exact @boundg68) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 18 :=
  by_window ([g58p0, g58p3, g58p2] : List (Rule (edge g58))).get 18 0 9 (by decide) (by decide)

def g54p9 : Rule (edge g54) :=
  labelled_rule g54 g2 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg2) (by exact @boundg58) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 21 :=
  by_window ([g54p0, g54p9] : List (Rule (edge g54))).get 21 0 10 (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 21 :=
  combine_pieces g53 g54 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    21 2 (by exact @boundg54) (by exact @boundg5) (by decide) (by decide)

def g51p13 : Rule (edge g51) :=
  labelled_rule g51 g2 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @boundg2) (by exact @boundg53) (by decide) (by decide)

theorem targetg51at30 : Universal (edge g51) 30 :=
  by_window ([g51p0, g51p13] : List (Rule (edge g51))).get 30 0 14 (by decide) (by decide)

theorem case6 : Universal (edge g51) 30 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg51at30) (by decide)

def g69 : Edges 17 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g70 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g71 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g71p1 : Rule (edge g71) :=
  labelled_rule g71 g67 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg67) (by exact @boundg48) (by decide) (by decide)

def g72 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7)]

def g73 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7)]

theorem boundg73 : Universal (edge g73) 12 :=
  LeafCertificates.relabel g73 SingleBranchCases.cd157e67521088db0 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @SingleBranchCases.c290158457b2b71a5) (by decide)

theorem boundg72 : Universal (edge g72) 12 :=
  combine_pieces g72 g73 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg73) (by exact @boundg5) (by decide) (by decide)

def g71p8 : Rule (edge g71) :=
  labelled_rule g71 g2 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg2) (by exact @boundg72) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 16 :=
  by_window ([g71p1, g71p8] : List (Rule (edge g71))).get 16 0 8 (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 16 :=
  combine_pieces g70 g71 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg71) (by exact @boundg57) (by decide) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g18 g70 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @boundg18) (by exact @boundg70) (by decide) (by decide)

def g74 : Edges 16 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13)]

def g75 : Edges 14 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13)]

def g76 : Edges 14 := [(0,9), (0,10), (0,11), (1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (2,6), (7,0), (8,7), (13,12)]

noncomputable def middle0grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g76) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g76) middle0grade 22 10 12 {0}
    [(9,0,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (12,1,true,0), (8,7,false,0), (3,2,true,0), (4,2,true,0), (13,12,false,0), (5,2,true,0), (6,2,true,0), (10,0,true,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g76) (edge g15) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g77 : Edges 13 := [(0,6), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,0), (10,0), (11,12)]

def g78 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g79 : Edges 8 := [(0,1), (1,2), (3,0), (4,0), (5,0), (6,7)]

theorem boundg78 : Universal (edge g78) 8 :=
  LeafCertificates.relabel g78 DeferredCases.g20 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem boundg79 : Universal (edge g79) 8 :=
  LeafCertificates.relabel g79 PureSites.g413 ([3, 2, 7, 4, 5, 6, 0, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg413) (by decide)

theorem boundg77 : Universal (edge g77) 13 :=
  combine_pieces g77 g78 g79 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 8 (by exact @boundg78) (by exact @boundg79) (by decide) (by decide)

def g75p1 : Rule (edge g75) :=
  labelled_rule g75 g77 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg77) (by exact @boundg2) (by decide) (by decide)

def g80 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (8,9)]

theorem boundg80 : Universal (edge g80) 12 :=
  combine_pieces g80 g73 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    12 2 (by exact @boundg73) (by exact @boundg57) (by decide) (by decide)

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g18 g80 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @boundg18) (by exact @boundg80) (by decide) (by decide)

def g81 : Edges 13 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0)]

def g82 : Edges 12 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0)]

theorem boundg82 : Universal (edge g82) 18 :=
  LeafCertificates.relabel g82 SingleBranchCases.cbf5fe1dd095469af ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca3269b414f7c2299) (by decide)

theorem boundg81 : Universal (edge g81) 18 :=
  combine_pieces g81 g82 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @boundg82) (by exact @boundg15) (by decide) (by decide)

def g75p12 : Rule (edge g75) :=
  labelled_rule g75 g2 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 18 (by exact @boundg2) (by exact @boundg81) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 22 :=
  ScoreSeed.by_scores ([g75p1, g75p0, g75p12] : List (Rule (edge g75))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge g75) (E:=edge g76) (by decide) middle0 (by decide))

theorem boundg74 : Universal (edge g74) 22 :=
  combine_pieces g74 g75 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    22 2 (by exact @boundg75) (by exact @boundg5) (by decide) (by decide)

def g69p14 : Rule (edge g69) :=
  labelled_rule g69 g2 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg2) (by exact @boundg74) (by decide) (by decide)

theorem targetg69at32 : Universal (edge g69) 32 :=
  by_window ([g69p0, g69p14] : List (Rule (edge g69))).get 32 0 16 (by decide) (by decide)

theorem case7 : Universal (edge g69) 32 :=
  LeafCertificates.relabel g69 g69 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg69at32) (by decide)

def g83 : Edges 16 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (13,12), (14,13), (15,13)]

def roottargetg83at30 : Rooting (rev (edge g83)) :=
  ⟨2,([1, 2, 2, 2, 2, 2, 0, 6, 7, 7, 7, 0, 0, 12, 13, 13]).get,([2, 1, 0, 1, 1, 1, 3, 4, 5, 5, 5, 3, 3, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

theorem targetg83at30 : Universal (edge g83) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g83) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg83at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case8 : Universal (edge g83) 30 :=
  LeafCertificates.relabel g83 g83 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg83at30) (by decide)

def g84 : Edges 17 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg84at32 : Rooting (rev (edge g84)) :=
  ⟨2,([1, 2, 2, 2, 2, 2, 0, 6, 7, 7, 7, 0, 0, 12, 12, 14, 14]).get,([2, 1, 0, 1, 1, 1, 3, 4, 5, 5, 5, 3, 3, 4, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

theorem targetg84at32 : Universal (edge g84) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g84) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg84at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case9 : Universal (edge g84) 32 :=
  LeafCertificates.relabel g84 g84 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg84at32) (by decide)

def g85 : Edges 18 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g86 : Edges 16 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g87 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g88 : Edges 11 := [(0,1), (2,1), (3,1), (4,1), (5,6), (5,7), (8,5), (9,8), (10,8)]

theorem boundg87 : Universal (edge g87) 8 :=
  LeafCertificates.relabel g87 g78 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg78) (by decide)

theorem boundg88 : Universal (edge g88) 13 :=
  LeafCertificates.relabel g88 PortBatch.g846 ([7, 6, 8, 9, 10, 1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg846) (by decide)

theorem boundg86 : Universal (edge g86) 18 :=
  combine_pieces g86 g87 g88 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg87) (by exact @boundg88) (by decide) (by decide)

def g85p0 : Rule (edge g85) :=
  labelled_rule g85 g86 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg86) (by exact @boundg15) (by decide) (by decide)

def g89 : Edges 17 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g90 : Edges 13 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g91 : Edges 4 := [(1,0), (2,0), (3,0)]

noncomputable def middle1grade : Fin 13 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g90) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g90) middle1grade 21 9 10 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (9,7,true,0), (10,7,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,false,0), (12,10,false,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g90) (edge g15) middle1grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g92 : Edges 12 := [(0,5), (1,0), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g93 : Edges 9 := [(0,2), (1,0), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g94 : Edges 5 := [(0,2), (1,0)]

theorem boundg94 : Universal (edge g94) 5 :=
  LeafCertificates.relabel g94 PortBatch.g393 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g93p3 : Rule (edge g93) :=
  labelled_rule g93 g10 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg10) (by exact @boundg94) (by decide) (by decide)

def g95 : Edges 6 := [(0,2), (1,0), (3,0), (3,4), (3,5)]

theorem boundg95 : Universal (edge g95) 8 :=
  LeafCertificates.relabel g95 PortBatch.g901 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

def g93p6 : Rule (edge g93) :=
  labelled_rule g93 g5 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg5) (by exact @boundg95) (by decide) (by decide)

def g96 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g96p3 : Rule (edge g96) :=
  labelled_rule g96 g21 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg21) (by exact @boundg94) (by decide) (by decide)

def g97 : Edges 7 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5)]

theorem boundg97 : Universal (edge g97) 9 :=
  LeafCertificates.relabel g97 PilotChildren.g724 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PilotChildren.boundg724) (by decide)

def g96p1 : Rule (edge g96) :=
  labelled_rule g96 g2 g97 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg2) (by exact @boundg97) (by decide) (by decide)

def g96p6 : Rule (edge g96) :=
  labelled_rule g96 g15 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg15) (by exact @boundg95) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 10 :=
  by_window ([g96p3, g96p1, g96p6] : List (Rule (edge g96))).get 10 0 5 (by decide) (by decide)

def g93p7 : Rule (edge g93) :=
  labelled_rule g93 g2 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg2) (by exact @boundg96) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 12 :=
  by_window ([g93p3, g93p6, g93p7] : List (Rule (edge g93))).get 12 0 5 (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 12 :=
  combine_pieces g92 g93 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg93) (by exact @boundg18) (by decide) (by decide)

def g90p2 : Rule (edge g90) :=
  labelled_rule g90 g92 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg92) (by exact @boundg2) (by decide) (by decide)

def g98 : Edges 12 := [(0,5), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g99 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg99 : Universal (edge g99) 11 :=
  LeafCertificates.relabel g99 SingleBranchCases.c862a82ef2a048983 ([0, 1, 2, 6, 7, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.c345d902d63b98035) (by decide)

theorem boundg91 : Universal (edge g91) 6 :=
  LeafCertificates.relabel g91 g39 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg39) (by decide)

theorem boundg98 : Universal (edge g98) 14 :=
  combine_pieces g98 g99 g91 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg99) (by exact @boundg91) (by decide) (by decide)

def g90p1 : Rule (edge g90) :=
  labelled_rule g90 g2 g98 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg2) (by exact @boundg98) (by decide) (by decide)

def g100 : Edges 9 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg100 : Universal (edge g100) 11 :=
  LeafCertificates.relabel g100 SingleBranchCases.cb5ba98022367039d ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @SingleBranchCases.c0e5d426d7c85af23) (by decide)

def g90p7 : Rule (edge g90) :=
  labelled_rule g90 g10 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg10) (by exact @boundg100) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 21 :=
  ScoreSeed.by_scores ([g90p2, g90p1, g90p7] : List (Rule (edge g90))).get 21 9 10 (by decide) middle1

theorem boundg89 : Universal (edge g89) 21 :=
  combine_pieces g89 g90 g91 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 6 (by exact @boundg90) (by exact @boundg91) (by decide) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g2 g89 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg2) (by exact @boundg89) (by decide) (by decide)

def g101 : Edges 17 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g102 : Edges 14 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle2grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g102) 23 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g102) middle2grade 23 10 11 {0}
    [(1,0,false,0), (2,0,false,0), (8,0,false,0), (3,2,true,0), (9,8,true,0), (10,8,true,0), (11,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (12,11,false,0), (13,11,false,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g102) (edge g15) middle2grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g103 : Edges 12 := [(1,2), (3,2), (4,2), (5,2), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg103 : Universal (edge g103) 13 :=
  LeafCertificates.relabel g103 AllSeventy.g114 ([11, 7, 6, 8, 9, 10, 1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @AllSeventy.boundg114) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g103 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg103) (by exact @boundg15) (by decide) (by decide)

def g104 : Edges 13 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg104 : Universal (edge g104) 15 :=
  combine_pieces g104 g93 g91 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg93) (by exact @boundg91) (by decide) (by decide)

def g102p2 : Rule (edge g102) :=
  labelled_rule g102 g2 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg2) (by exact @boundg104) (by decide) (by decide)

def g105 : Edges 10 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg105 : Universal (edge g105) 12 :=
  LeafCertificates.relabel g105 SingleBranchCases.cca1f508967164f7c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @SingleBranchCases.c1222e231a23732e4) (by decide)

def g102p8 : Rule (edge g102) :=
  labelled_rule g102 g10 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg10) (by exact @boundg105) (by decide) (by decide)

def g106 : Edges 13 := [(0,6), (1,0), (2,0), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g107 : Edges 10 := [(0,3), (1,0), (2,0), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g108 : Edges 8 := [(2,3), (2,4), (5,2), (6,5), (7,5)]

def g109 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg109 : Universal (edge g109) 8 :=
  LeafCertificates.relabel g109 g33 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg33) (by decide)

theorem boundg108 : Universal (edge g108) 8 :=
  combine_pieces g108 g109 g5 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg109) (by exact @boundg5) (by decide) (by decide)

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g108 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg108) (by exact @boundg15) (by decide) (by decide)

def g110 : Edges 6 := [(0,3), (1,0), (2,0)]

theorem boundg110 : Universal (edge g110) 6 :=
  LeafCertificates.relabel g110 PortBatch.g389 ([0, 4, 5, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g107p4 : Rule (edge g107) :=
  labelled_rule g107 g10 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg10) (by exact @boundg110) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 14 :=
  by_window ([g107p0, g107p4] : List (Rule (edge g107))).get 14 4 1 (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 14 :=
  combine_pieces g106 g107 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg107) (by exact @boundg18) (by decide) (by decide)

def g102p3 : Rule (edge g102) :=
  labelled_rule g102 g106 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg106) (by exact @boundg2) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 23 :=
  ScoreSeed.by_scores ([g102p0, g102p2, g102p8, g102p3] : List (Rule (edge g102))).get 23 10 11 (by decide) middle2

theorem boundg101 : Universal (edge g101) 23 :=
  combine_pieces g101 g102 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 3 (by exact @boundg102) (by exact @boundg18) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g101 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    23 0 (by exact @boundg101) (by exact @boundg2) (by decide) (by decide)

def g111 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6)]

theorem boundg111 : Universal (edge g111) 13 :=
  LeafCertificates.relabel g111 PendantCorners08.g30 ([1, 0, 2, 3, 4, 6, 5, 7, 8, 9]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg30) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 10 1) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g85) :=
  PortOrder.labelled g85 (PortOrder.four 3 2 10 1) (PortOrder.four 4 2 13 1) (PortOrder.four 4 15 16 16)
    (PortOrder.forests g10 g5 g111 g15) (PortOrder.four_bounds g10 g5 g111 g15 (by exact @boundg10) (by exact @boundg5) (by exact @boundg111) (by exact @boundg15))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g85.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g5 g111 g15) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg85at34 : Universal (edge g85) 34 :=
  PortOrder.by_crossing ([g85p0, g85p1, g85p2] : List (Rule (edge g85))).get ([a0] : List (PortOrder.Rule (edge g85))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g85) 34 :=
  LeafCertificates.relabel g85 g85 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg85at34) (by decide)

def g112 : Edges 16 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (13,12), (13,14), (13,15)]

def g113 : Edges 14 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13)]

theorem boundg113 : Universal (edge g113) 16 :=
  LeafCertificates.relabel g113 PendantCorners08.g109 ([4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 1, 0, 2, 13]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg109) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g113 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg113) (by exact @boundg15) (by decide) (by decide)

def g114 : Edges 15 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (12,11), (12,13), (12,14)]

def g115 : Edges 12 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (9,8), (9,10), (9,11)]

noncomputable def middle3grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g115) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g115) middle3grade 20 9 11 {9}
    [(8,9,true,0), (0,8,true,0), (1,0,false,0), (2,0,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,9,true,0), (11,9,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g115) (edge g15) middle3grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g116 : Edges 11 := [(0,6), (1,0), (2,0), (7,0), (8,7), (8,9), (8,10)]

def g117 : Edges 8 := [(0,3), (1,0), (2,0), (4,0), (5,4), (5,6), (5,7)]

def g118 : Edges 7 := [(0,3), (1,0), (2,0), (4,0)]

theorem boundg118 : Universal (edge g118) 7 :=
  LeafCertificates.relabel g118 DeferredCases.g41 ([0, 2, 3, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @DeferredCases.boundg41) (by decide)

def g117p5 : Rule (edge g117) :=
  labelled_rule g117 g2 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg118) (by decide) (by decide)

def g119 : Edges 4 := [(0,3), (1,0), (2,0)]

theorem boundg119 : Universal (edge g119) 5 :=
  LeafCertificates.relabel g119 g23 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

def g117p4 : Rule (edge g117) :=
  labelled_rule g117 g32 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg119) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 11 :=
  by_window ([g117p5, g117p4] : List (Rule (edge g117))).get 11 0 5 (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 11 :=
  combine_pieces g116 g117 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg117) (by exact @boundg18) (by decide) (by decide)

def g115p3 : Rule (edge g115) :=
  labelled_rule g115 g116 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg116) (by exact @boundg2) (by decide) (by decide)

def g120 : Edges 11 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (8,7), (8,9), (8,10)]

def g121 : Edges 7 := [(0,2), (1,0), (3,0), (4,3), (4,5), (4,6)]

def g122 : Edges 5 := [(2,1), (2,3), (2,4)]

theorem boundg122 : Universal (edge g122) 6 :=
  LeafCertificates.relabel g122 DeferredCases.g5 ([4, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

def g121p0 : Rule (edge g121) :=
  labelled_rule g121 g122 g15 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 1 (by exact @boundg122) (by exact @boundg15) (by decide) (by decide)

def g123 : Edges 3 := [(0,2), (1,0)]

theorem boundg123 : Universal (edge g123) 3 :=
  LeafCertificates.relabel g123 g31 ([0, 2, 1]).get false (by decide) (by decide) (by exact @boundg31) (by decide)

def g121p3 : Rule (edge g121) :=
  labelled_rule g121 g32 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg32) (by exact @boundg123) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 9 :=
  by_window ([g121p0, g121p3] : List (Rule (edge g121))).get 9 4 1 (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 13 :=
  combine_pieces g120 g121 g91 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg121) (by exact @boundg91) (by decide) (by decide)

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g2 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg2) (by exact @boundg120) (by decide) (by decide)

def g124 : Edges 8 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg124 : Universal (edge g124) 12 :=
  LeafCertificates.relabel g124 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

def g115p8 : Rule (edge g115) :=
  labelled_rule g115 g32 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg32) (by exact @boundg124) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 20 :=
  ScoreSeed.by_scores ([g115p3, g115p2, g115p8] : List (Rule (edge g115))).get 20 9 11 (by decide) middle3

theorem boundg114 : Universal (edge g114) 20 :=
  combine_pieces g114 g115 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg115) (by exact @boundg18) (by decide) (by decide)

def g112p2 : Rule (edge g112) :=
  labelled_rule g112 g114 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    20 0 (by exact @boundg114) (by exact @boundg2) (by decide) (by decide)

def g125 : Edges 9 := [(0,1), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8)]

theorem boundg125 : Universal (edge g125) 11 :=
  LeafCertificates.relabel g125 PureSites.g2075 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 9 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g112) :=
  PortOrder.labelled g112 (PortOrder.four 0 4 9 1) (PortOrder.four 0 6 11 1) (PortOrder.four 0 15 11 14)
    (PortOrder.forests g2 g91 g125 g15) (PortOrder.four_bounds g2 g91 g125 g15 (by exact @boundg2) (by exact @boundg91) (by exact @boundg125) (by exact @boundg15))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g112.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g91 g125 g15) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 10 1) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g112) :=
  PortOrder.labelled g112 (PortOrder.four 3 0 10 1) (PortOrder.four 4 0 13 1) (PortOrder.four 14 0 13 14)
    (PortOrder.forests g32 g2 g111 g15) (PortOrder.four_bounds g32 g2 g111 g15 (by exact @boundg32) (by exact @boundg2) (by exact @boundg111) (by exact @boundg15))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g112.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g2 g111 g15) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg112at30 : Universal (edge g112) 30 :=
  PortOrder.by_crossing ([g112p0, g112p2] : List (Rule (edge g112))).get ([a1, a2] : List (PortOrder.Rule (edge g112))).get 30 15 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g112) 30 :=
  LeafCertificates.relabel g112 g112 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg112at30) (by decide)

def g126 : Edges 17 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g127 : Edges 15 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (10,11), (12,10), (12,13), (12,14)]

def g128 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,5), (7,8), (7,9)]

theorem boundg128 : Universal (edge g128) 12 :=
  LeafCertificates.relabel g128 SingleBranchCases.c13819a047b221c28 ([6, 0, 7, 8, 9, 2, 1, 3, 4, 5]).get true (by decide) (by decide) (by exact @SingleBranchCases.ca5ecd6471b12721d) (by decide)

theorem boundg127 : Universal (edge g127) 17 :=
  combine_pieces g127 g87 g128 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg87) (by exact @boundg128) (by decide) (by decide)

def g126p0 : Rule (edge g126) :=
  labelled_rule g126 g127 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg127) (by exact @boundg15) (by decide) (by decide)

def g129 : Edges 16 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g130 : Edges 13 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (8,9), (10,8), (10,11), (10,12)]

noncomputable def middle4grade : Fin 13 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g130) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g130) middle4grade 22 10 11 {0}
    [(1,0,false,0), (2,0,false,0), (8,0,false,0), (3,2,true,0), (10,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (11,10,true,0), (12,10,true,0), (9,8,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g130) (edge g15) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g131 : Edges 12 := [(0,6), (1,0), (2,0), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g132 : Edges 9 := [(0,3), (1,0), (2,0), (4,0), (4,5), (6,4), (6,7), (6,8)]

def g133 : Edges 8 := [(0,3), (1,0), (2,0), (4,0), (4,5)]

theorem boundg133 : Universal (edge g133) 8 :=
  LeafCertificates.relabel g133 PendantCases.g879 ([1, 3, 4, 2, 0, 7, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg879) (by decide)

def g132p6 : Rule (edge g132) :=
  labelled_rule g132 g2 g133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg133) (by decide) (by decide)

def g134 : Edges 5 := [(0,3), (1,0), (2,0)]

theorem boundg134 : Universal (edge g134) 5 :=
  LeafCertificates.relabel g134 g27 ([0, 2, 3, 1, 4]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

def g132p4 : Rule (edge g132) :=
  labelled_rule g132 g32 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg134) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 12 :=
  by_window ([g132p6, g132p4] : List (Rule (edge g132))).get 12 0 5 (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 12 :=
  combine_pieces g131 g132 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg132) (by exact @boundg18) (by decide) (by decide)

def g130p3 : Rule (edge g130) :=
  labelled_rule g130 g131 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg131) (by exact @boundg2) (by decide) (by decide)

def g135 : Edges 12 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g136 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (5,3), (5,6), (5,7)]

def g137 : Edges 7 := [(0,2), (1,0), (3,0), (3,4)]

theorem boundg137 : Universal (edge g137) 7 :=
  LeafCertificates.relabel g137 PortBatch.g421 ([0, 3, 6, 1, 2, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg421) (by decide)

def g136p5 : Rule (edge g136) :=
  labelled_rule g136 g2 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg2) (by exact @boundg137) (by decide) (by decide)

def g138 : Edges 4 := [(0,2), (1,0)]

theorem boundg138 : Universal (edge g138) 4 :=
  LeafCertificates.relabel g138 PortBatch.g312 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

def g136p3 : Rule (edge g136) :=
  labelled_rule g136 g32 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg32) (by exact @boundg138) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 11 :=
  by_window ([g136p5, g136p3] : List (Rule (edge g136))).get 11 0 4 (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 14 :=
  combine_pieces g135 g136 g91 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg136) (by exact @boundg91) (by decide) (by decide)

def g130p2 : Rule (edge g130) :=
  labelled_rule g130 g2 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg2) (by exact @boundg135) (by decide) (by decide)

def g139 : Edges 9 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg139 : Universal (edge g139) 12 :=
  LeafCertificates.relabel g139 SingleBranchCases.c66361c02a11ce899 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @SingleBranchCases.ccd90f5e99c03a3a5) (by decide)

def g130p8 : Rule (edge g130) :=
  labelled_rule g130 g32 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg32) (by exact @boundg139) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 22 :=
  ScoreSeed.by_scores ([g130p3, g130p2, g130p8] : List (Rule (edge g130))).get 22 10 11 (by decide) middle4

theorem boundg129 : Universal (edge g129) 22 :=
  combine_pieces g129 g130 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg130) (by exact @boundg18) (by decide) (by decide)

def g126p2 : Rule (edge g126) :=
  labelled_rule g126 g129 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    22 0 (by exact @boundg129) (by exact @boundg2) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g126) :=
  PortOrder.labelled g126 (PortOrder.four 0 4 10 1) (PortOrder.four 0 6 12 1) (PortOrder.four 0 16 12 15)
    (PortOrder.forests g2 g91 g128 g15) (PortOrder.four_bounds g2 g91 g128 g15 (by exact @boundg2) (by exact @boundg91) (by exact @boundg128) (by exact @boundg15))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g126.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g91 g128 g15) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 1 10 1) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g126) :=
  PortOrder.labelled g126 (PortOrder.four 3 1 10 1) (PortOrder.four 4 1 13 1) (PortOrder.four 15 1 14 15)
    (PortOrder.forests g32 g15 g111 g15) (PortOrder.four_bounds g32 g15 g111 g15 (by exact @boundg32) (by exact @boundg15) (by exact @boundg111) (by exact @boundg15))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g126.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g15 g111 g15) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg126at32 : Universal (edge g126) 32 :=
  PortOrder.by_crossing ([g126p0, g126p2] : List (Rule (edge g126))).get ([a3, a4] : List (PortOrder.Rule (edge g126))).get 32 16 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g126) 32 :=
  LeafCertificates.relabel g126 g126 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg126at32) (by decide)

def g140 : Edges 18 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g141 : Edges 16 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (10,11), (10,12), (13,10), (13,14), (13,15)]

def g142 : Edges 11 := [(0,1), (2,1), (3,1), (4,1), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g143 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg143 : Universal (edge g143) 8 :=
  LeafCertificates.relabel g143 g48 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg142 : Universal (edge g142) 13 :=
  combine_pieces g142 g87 g143 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg87) (by exact @boundg143) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 18 :=
  combine_pieces g141 g87 g142 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg87) (by exact @boundg142) (by decide) (by decide)

def g140p0 : Rule (edge g140) :=
  labelled_rule g140 g141 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg141) (by exact @boundg15) (by decide) (by decide)

def g144 : Edges 17 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g145 : Edges 14 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

noncomputable def middle5grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g145) 23 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g145) middle5grade 23 10 11 {8}
    [(0,8,true,0), (9,8,true,0), (11,8,false,0), (1,0,false,0), (2,0,false,0), (12,11,true,0), (13,11,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,8,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g145) (edge g15) middle5grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g146 : Edges 12 := [(1,2), (3,2), (4,2), (5,2), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g147 : Edges 7 := [(1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg147 : Universal (edge g147) 8 :=
  LeafCertificates.relabel g147 PendantCases.g651 ([4, 1, 2, 3, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg651) (by decide)

theorem boundg146 : Universal (edge g146) 13 :=
  combine_pieces g146 g87 g147 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg87) (by exact @boundg147) (by decide) (by decide)

def g145p0 : Rule (edge g145) :=
  labelled_rule g145 g146 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg146) (by exact @boundg15) (by decide) (by decide)

def g148 : Edges 13 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g149 : Edges 9 := [(0,2), (1,0), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g150 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (3,5)]

theorem boundg150 : Universal (edge g150) 8 :=
  LeafCertificates.relabel g150 PendantCases.g852 ([1, 3, 2, 0, 6, 7, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg852) (by decide)

def g149p6 : Rule (edge g149) :=
  labelled_rule g149 g2 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg2) (by exact @boundg150) (by decide) (by decide)

def g149p3 : Rule (edge g149) :=
  labelled_rule g149 g32 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg32) (by exact @boundg94) (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 12 :=
  by_window ([g149p6, g149p3] : List (Rule (edge g149))).get 12 0 5 (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 15 :=
  combine_pieces g148 g149 g91 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg149) (by exact @boundg91) (by decide) (by decide)

def g145p2 : Rule (edge g145) :=
  labelled_rule g145 g2 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg2) (by exact @boundg148) (by decide) (by decide)

def g145p8 : Rule (edge g145) :=
  labelled_rule g145 g32 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg32) (by exact @boundg105) (by decide) (by decide)

def g151 : Edges 13 := [(0,6), (1,0), (2,0), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g152 : Edges 10 := [(0,3), (1,0), (2,0), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g152p4 : Rule (edge g152) :=
  labelled_rule g152 g32 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg32) (by exact @boundg110) (by decide) (by decide)

def g153 : Edges 9 := [(0,3), (1,0), (2,0), (4,0), (4,5), (4,6)]

theorem boundg153 : Universal (edge g153) 10 :=
  LeafCertificates.relabel g153 PendantCases.g900 ([1, 3, 4, 2, 0, 7, 8, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg900) (by decide)

def g152p7 : Rule (edge g152) :=
  labelled_rule g152 g2 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg2) (by exact @boundg153) (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 14 :=
  by_window ([g152p4, g152p7] : List (Rule (edge g152))).get 14 0 6 (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 14 :=
  combine_pieces g151 g152 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg152) (by exact @boundg18) (by decide) (by decide)

def g145p3 : Rule (edge g145) :=
  labelled_rule g145 g151 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg151) (by exact @boundg2) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 23 :=
  ScoreSeed.by_scores ([g145p0, g145p2, g145p8, g145p3] : List (Rule (edge g145))).get 23 10 11 (by decide) middle5

theorem boundg144 : Universal (edge g144) 23 :=
  combine_pieces g144 g145 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 3 (by exact @boundg145) (by exact @boundg18) (by decide) (by decide)

def g140p2 : Rule (edge g140) :=
  labelled_rule g140 g144 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    23 0 (by exact @boundg144) (by exact @boundg2) (by decide) (by decide)

def g154 : Edges 17 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g155 : Edges 13 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g156 : Edges 12 := [(0,5), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g157 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7)]

theorem boundg157 : Universal (edge g157) 11 :=
  LeafCertificates.relabel g157 SingleBranchCases.c7e84a360dba44b74 ([1, 2, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c45a1c6783bf2eedd) (by decide)

theorem boundg156 : Universal (edge g156) 14 :=
  combine_pieces g156 g157 g91 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg157) (by exact @boundg91) (by decide) (by decide)

def g155p1 : Rule (edge g155) :=
  labelled_rule g155 g2 g156 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg2) (by exact @boundg156) (by decide) (by decide)

def g155p7 : Rule (edge g155) :=
  labelled_rule g155 g32 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg32) (by exact @boundg100) (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 22 :=
  by_window ([g155p1, g155p7] : List (Rule (edge g155))).get 22 0 11 (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 22 :=
  combine_pieces g154 g155 g91 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 6 (by exact @boundg155) (by exact @boundg91) (by decide) (by decide)

def g140p1 : Rule (edge g140) :=
  labelled_rule g140 g2 g154 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg2) (by exact @boundg154) (by decide) (by decide)

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 10 1) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g140) :=
  PortOrder.labelled g140 (PortOrder.four 3 2 10 1) (PortOrder.four 4 2 13 1) (PortOrder.four 4 15 16 16)
    (PortOrder.forests g32 g5 g111 g15) (PortOrder.four_bounds g32 g5 g111 g15 (by exact @boundg32) (by exact @boundg5) (by exact @boundg111) (by exact @boundg15))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g140.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g5 g111 g15) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg140at34 : Universal (edge g140) 34 :=
  PortOrder.by_crossing ([g140p0, g140p2, g140p1] : List (Rule (edge g140))).get ([a5] : List (PortOrder.Rule (edge g140))).get 34 17 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g140) 34 :=
  LeafCertificates.relabel g140 g140 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg140at34) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow18
