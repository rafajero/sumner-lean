import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren19
import Sumner_PilotChildren21
import Sumner_PilotChildren24
import Sumner_PortCases01
import Sumner_PortCases04
import Sumner_PortCases09
import Sumner_PortCases10
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer07x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow14
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g1 : Edges 0 := []

def g2 : Edges 16 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g3 : Edges 12 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8), (9,7), (9,10), (9,11)]

def g4 : Edges 4 := [(0,1), (2,1), (3,1)]

def g5 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8)]

def g6 : Edges 9 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8)]

def g7 : Edges 2 := []

theorem boundg6 : Universal (edge g6) 10 :=
  LeafCertificates.relabel g6 SingleBranchCases.ceb002137545c53f6 ([1, 2, 3, 4, 5, 6, 7, 0, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.cf52a2e29dec8d5be) (by decide)

theorem boundg7 : Universal (edge g7) 2 :=
  LeafCertificates.relabel g7 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg5 : Universal (edge g5) 11 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    10 2 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g3p9 : Rule (edge g3) :=
  labelled_rule g3 g1 g5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg5) (by decide) (by decide)

def g8 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

def g9 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg8 : Universal (edge g8) 7 :=
  LeafCertificates.relabel g8 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg9 : Universal (edge g9) 7 :=
  LeafCertificates.relabel g9 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g3p6 : Rule (edge g3) :=
  labelled_rule g3 g8 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 7 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g10 : Edges 3 := [(0,1), (0,2)]

def g11 : Edges 8 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0)]

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg11 : Universal (edge g11) 9 :=
  LeafCertificates.relabel g11 SingleBranchCases.cc3ffb705c68eb4eb ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c2ab59dd19dccb297) (by decide)

def g3p7 : Rule (edge g3) :=
  labelled_rule g3 g10 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  by_window ([g3p9, g3p6, g3p7] : List (Rule (edge g3))).get 16 0 7 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 6 :=
  LeafCertificates.relabel g4 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg2 : Universal (edge g2) 18 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g12 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

theorem boundg12 : Universal (edge g12) 16 :=
  LeafCertificates.relabel g12 SingleBranchCases.c39efeaa98b4e0e9f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c85c747cb9cbae0bb) (by decide)

def g0p11 : Rule (edge g0) :=
  labelled_rule g0 g8 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 16 (by exact @boundg8) (by exact @boundg12) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  by_window ([g0p1, g0p11] : List (Rule (edge g0))).get 32 0 16 (by decide) (by decide)

theorem case0 : Universal (edge g0) 32 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def g13 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g14 : Edges 17 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g15 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

def g16 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg15 : Universal (edge g15) 10 :=
  LeafCertificates.relabel g15 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg16 : Universal (edge g16) 11 :=
  LeafCertificates.relabel g16 PortBatch.g580 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg580) (by decide)

theorem boundg14 : Universal (edge g14) 18 :=
  combine_pieces g14 g15 g16 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g13p0 : Rule (edge g13) :=
  labelled_rule g13 g14 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg14) (by exact @boundg1) (by decide) (by decide)

def g17 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

def g13p11 : Rule (edge g13) :=
  labelled_rule g13 g17 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg17) (by exact @boundg12) (by decide) (by decide)

theorem targetg13at34 : Universal (edge g13) 34 :=
  by_window ([g13p0, g13p11] : List (Rule (edge g13))).get 34 8 0 (by decide) (by decide)

theorem case1 : Universal (edge g13) 34 :=
  LeafCertificates.relabel g13 g13 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg13at34) (by decide)

def g18 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (13,12), (14,13), (15,13)]

def targetg18at30grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g19 : Edges 1 := []

theorem boundg19 : Universal (edge g19) 1 :=
  LeafCertificates.relabel g19 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg18at30mid : PortOrder.Middle (edge g18) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g18) targetg18at30grade 30 14 16 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,false,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (14,13,false,0), (15,13,false,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g18) (edge g19) targetg18at30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (12,11), (13,12), (14,12)]

def g21 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g22 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg21 : Universal (edge g21) 8 :=
  LeafCertificates.relabel g21 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

def g23 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg23 : Universal (edge g23) 6 :=
  LeafCertificates.relabel g23 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg22 : Universal (edge g22) 11 :=
  combine_pieces g22 g23 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg23) (by exact @boundg23) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 16 :=
  combine_pieces g20 g21 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g20 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg20) (by exact @boundg1) (by decide) (by decide)

def g24 : Edges 15 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (12,11), (13,12), (14,12)]

def g25 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g26 : Edges 4 := [(1,0), (1,2), (1,3)]

def g27 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5), (7,5)]

def g28 : Edges 5 := [(1,0), (2,1), (3,0), (4,3)]

theorem boundg28 : Universal (edge g28) 5 :=
  LeafCertificates.relabel g28 PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

def g27p5 : Rule (edge g27) :=
  labelled_rule g27 g7 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg7) (by exact @boundg28) (by decide) (by decide)

def g29 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5)]

theorem boundg29 : Universal (edge g29) 7 :=
  LeafCertificates.relabel g29 SingleBranchCases.c9d600f894d57c86a ([0, 5, 6, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.c33bb640c5a97a604) (by decide)

def g27p6 : Rule (edge g27) :=
  labelled_rule g27 g1 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg29) (by decide) (by decide)

def g30 : Edges 3 := [(1,0), (2,0)]

def g31 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg30 : Universal (edge g30) 4 :=
  LeafCertificates.relabel g30 g10 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg31 : Universal (edge g31) 4 :=
  LeafCertificates.relabel g31 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g27p4 : Rule (edge g27) :=
  labelled_rule g27 g30 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg30) (by exact @boundg31) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 9 :=
  by_window ([g27p5, g27p6, g27p4] : List (Rule (edge g27))).get 9 0 4 (by decide) (by decide)

def g25p3 : Rule (edge g25) :=
  labelled_rule g25 g7 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @boundg7) (by exact @boundg27) (by decide) (by decide)

def g32 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg32 : Universal (edge g32) 5 :=
  LeafCertificates.relabel g32 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

def g25p1 : Rule (edge g25) :=
  labelled_rule g25 g32 g9 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg32) (by exact @boundg9) (by decide) (by decide)

def g33 : Edges 10 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5), (7,6), (8,7), (9,7)]

def g34 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5)]

theorem boundg34 : Universal (edge g34) 7 :=
  LeafCertificates.relabel g34 g29 ([0, 3, 4, 5, 6, 1, 2]).get false (by decide) (by decide) (by exact @boundg29) (by decide)

def g33p7 : Rule (edge g33) :=
  labelled_rule g33 g7 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg7) (by exact @boundg34) (by decide) (by decide)

def g35 : Edges 9 := [(1,0), (2,1), (3,2), (4,0), (5,4), (6,5), (7,6), (8,6)]

def g36 : Edges 6 := [(1,0), (2,1), (3,2), (4,0), (5,4)]

theorem boundg36 : Universal (edge g36) 6 :=
  LeafCertificates.relabel g36 PilotChildren.g738 ([1, 2, 3, 5, 0, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg738) (by decide)

def g35p6 : Rule (edge g35) :=
  labelled_rule g35 g7 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg7) (by exact @boundg36) (by decide) (by decide)

def g37 : Edges 8 := [(1,0), (2,1), (3,2), (4,0), (5,4), (6,5), (7,6)]

theorem boundg37 : Universal (edge g37) 8 :=
  LeafCertificates.relabel g37 SingleBranchCases.c74198370ca6f1952 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.c3b0ea7c434e4429e) (by decide)

def g35p7 : Rule (edge g35) :=
  labelled_rule g35 g1 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg37) (by decide) (by decide)

def g38 : Edges 5 := [(1,0), (2,1), (3,2), (4,0)]

theorem boundg38 : Universal (edge g38) 5 :=
  LeafCertificates.relabel g38 PilotChildren.g739 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PilotChildren.boundg739) (by decide)

def g35p5 : Rule (edge g35) :=
  labelled_rule g35 g30 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg30) (by exact @boundg38) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 10 :=
  by_window ([g35p6, g35p7, g35p5] : List (Rule (edge g35))).get 10 0 5 (by decide) (by decide)

def g33p4 : Rule (edge g33) :=
  labelled_rule g33 g1 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg1) (by exact @boundg35) (by decide) (by decide)

def g39 : Edges 5 := [(1,0), (2,1), (3,2), (4,3)]

theorem boundg39 : Universal (edge g39) 5 :=
  LeafCertificates.relabel g39 PortBatch.g585 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

def g33p5 : Rule (edge g33) :=
  labelled_rule g33 g32 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 5 (by exact @boundg32) (by exact @boundg39) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 12 :=
  by_window ([g33p7, g33p4, g33p5] : List (Rule (edge g33))).get 12 0 5 (by decide) (by decide)

def g25p4 : Rule (edge g25) :=
  labelled_rule g25 g1 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg1) (by exact @boundg33) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 14 :=
  by_window ([g25p3, g25p1, g25p4] : List (Rule (edge g25))).get 14 0 7 (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 6 :=
  LeafCertificates.relabel g26 g4 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg24 : Universal (edge g24) 17 :=
  combine_pieces g24 g25 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g1 g24 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

theorem targetg18at30 : Universal (edge g18) 30 :=
  ScoreSeed.by_scores ([g18p0, g18p1] : List (Rule (edge g18))).get 30 14 16 (by decide) targetg18at30mid

theorem case2 : Universal (edge g18) 30 :=
  LeafCertificates.relabel g18 g18 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg18at30) (by decide)

def g40 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg40at32grade : Fin 17 → ℕ := ([16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg40at32mid : PortOrder.Middle (edge g40) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g40) targetg40at32grade 32 15 17 {0}
    [(1,0,false,0), (6,0,false,0), (11,0,false,0), (2,1,true,0), (7,6,false,0), (12,11,false,0), (3,2,false,0), (8,7,false,0), (14,12,false,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (10,8,false,0), (15,14,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g40) (edge g19) targetg40at32grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g41 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g42 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g43 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg43 : Universal (edge g43) 8 :=
  LeafCertificates.relabel g43 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg42 : Universal (edge g42) 12 :=
  combine_pieces g42 g43 g23 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg43) (by exact @boundg23) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 17 :=
  combine_pieces g41 g21 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg21) (by exact @boundg42) (by decide) (by decide)

def g40p0 : Rule (edge g40) :=
  labelled_rule g40 g41 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg41) (by exact @boundg1) (by decide) (by decide)

def g44 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g45 : Edges 12 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g46 : Edges 9 := [(1,0), (2,1), (3,0), (4,3), (4,5), (6,4), (7,6), (8,6)]

def g47 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (4,5)]

theorem boundg47 : Universal (edge g47) 6 :=
  LeafCertificates.relabel g47 PilotChildren.g793 ([1, 0, 4, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg793) (by decide)

def g46p6 : Rule (edge g46) :=
  labelled_rule g46 g7 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg7) (by exact @boundg47) (by decide) (by decide)

def g48 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g49 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg49 : Universal (edge g49) 4 :=
  LeafCertificates.relabel g49 g31 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

def g48p4 : Rule (edge g48) :=
  labelled_rule g48 g7 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg7) (by exact @boundg49) (by decide) (by decide)

def g50 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

theorem boundg50 : Universal (edge g50) 6 :=
  LeafCertificates.relabel g50 PilotChildren.g727 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg727) (by decide)

def g48p5 : Rule (edge g48) :=
  labelled_rule g48 g1 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg50) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 8 :=
  by_window ([g48p4, g48p5] : List (Rule (edge g48))).get 8 0 4 (by decide) (by decide)

def g46p1 : Rule (edge g46) :=
  labelled_rule g46 g19 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg19) (by exact @boundg48) (by decide) (by decide)

def g51 : Edges 5 := [(1,0), (2,1), (3,0)]

theorem boundg51 : Universal (edge g51) 5 :=
  LeafCertificates.relabel g51 PortBatch.g518 ([1, 0, 3, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g46p4 : Rule (edge g46) :=
  labelled_rule g46 g30 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg30) (by exact @boundg51) (by decide) (by decide)

def g52 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (4,5), (6,4), (7,6)]

def g53 : Edges 4 := [(0,1), (2,0), (3,2)]

def g54 : Edges 3 := [(1,0), (2,1)]

theorem boundg53 : Universal (edge g53) 4 :=
  LeafCertificates.relabel g53 PortPilot.g12 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem boundg54 : Universal (edge g54) 3 :=
  LeafCertificates.relabel g54 NearLeaf.g28 ([2, 0, 1]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

def g52p3 : Rule (edge g52) :=
  labelled_rule g52 g53 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg53) (by exact @boundg54) (by decide) (by decide)

def g55 : Edges 2 := [(1,0)]

theorem boundg55 : Universal (edge g55) 2 :=
  LeafCertificates.relabel g55 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g52p4 : Rule (edge g52) :=
  labelled_rule g52 g55 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg55) (by exact @boundg51) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 9 :=
  by_window ([g52p3, g52p4] : List (Rule (edge g52))).get 9 2 3 (by decide) (by decide)

def g46p7 : Rule (edge g46) :=
  labelled_rule g46 g1 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg1) (by exact @boundg52) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 10 :=
  by_window ([g46p6, g46p1, g46p4, g46p7] : List (Rule (edge g46))).get 10 0 5 (by decide) (by decide)

def g45p3 : Rule (edge g45) :=
  labelled_rule g45 g7 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 10 (by exact @boundg7) (by exact @boundg46) (by decide) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g32 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @boundg32) (by exact @boundg48) (by decide) (by decide)

def g56 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g57 : Edges 8 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5), (6,7)]

theorem boundg57 : Universal (edge g57) 8 :=
  LeafCertificates.relabel g57 SingleBranchCases.c7a2268ec41c323fc ([1, 2, 3, 4, 5, 6, 0, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c85de915f838269d4) (by decide)

def g56p8 : Rule (edge g56) :=
  labelled_rule g56 g7 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg7) (by exact @boundg57) (by decide) (by decide)

def g58 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg58 : Universal (edge g58) 6 :=
  LeafCertificates.relabel g58 g23 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

def g56p5 : Rule (edge g56) :=
  labelled_rule g56 g58 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg58) (by exact @boundg39) (by decide) (by decide)

def g59 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,0)]

theorem boundg59 : Universal (edge g59) 7 :=
  LeafCertificates.relabel g59 SingleBranchCases.c7e14f38b784e7b18 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.c424680a59ddc3997) (by decide)

def g56p6 : Rule (edge g56) :=
  labelled_rule g56 g30 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg30) (by exact @boundg59) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 13 :=
  by_window ([g56p8, g56p5, g56p6] : List (Rule (edge g56))).get 13 2 5 (by decide) (by decide)

def g45p4 : Rule (edge g45) :=
  labelled_rule g45 g1 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg1) (by exact @boundg56) (by decide) (by decide)

def g45p6 : Rule (edge g45) :=
  labelled_rule g45 g58 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 7 (by exact @boundg58) (by exact @boundg9) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 15 :=
  by_window ([g45p3, g45p1, g45p4, g45p6] : List (Rule (edge g45))).get 15 0 7 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 18 :=
  combine_pieces g44 g45 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 6 (by exact @boundg45) (by exact @boundg26) (by decide) (by decide)

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g1 g44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

theorem targetg40at32 : Universal (edge g40) 32 :=
  ScoreSeed.by_scores ([g40p0, g40p1] : List (Rule (edge g40))).get 32 15 17 (by decide) targetg40at32mid

theorem case3 : Universal (edge g40) 32 :=
  LeafCertificates.relabel g40 g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg40at32) (by decide)

def g60 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g61 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g62 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g63 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg63 : Universal (edge g63) 10 :=
  LeafCertificates.relabel g63 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg62 : Universal (edge g62) 13 :=
  combine_pieces g62 g63 g23 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg63) (by exact @boundg23) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 18 :=
  combine_pieces g61 g21 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 13 (by exact @boundg21) (by exact @boundg62) (by decide) (by decide)

def g60p0 : Rule (edge g60) :=
  labelled_rule g60 g61 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg61) (by exact @boundg1) (by decide) (by decide)

def g64 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg64 : Universal (edge g64) 15 :=
  combine_pieces g64 g21 g63 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg21) (by exact @boundg63) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g60) :=
  PortOrder.labelled g60 (PortOrder.four 4 0 12 0) (PortOrder.four 5 0 15 0) (PortOrder.four 17 0 15 0)
    (PortOrder.forests g32 g1 g64 g1) (PortOrder.four_bounds g32 g1 g64 g1 (by exact @boundg32) (by exact @boundg1) (by exact @boundg64) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g60.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g1 g64 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed4 : Universal (edge g60) 34 :=
  SingleCatalog.equal_score ([g60p0] : List (Rule (edge g60))).get a0 17 true (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g60) 34 :=
  LeafCertificates.relabel g60 g60 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @fixed4) (by decide)

def g65 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (13,12), (13,14), (13,15)]

def targetg65at30grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg65at30mid : PortOrder.Middle (edge g65) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g65) targetg65at30grade 30 14 16 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,false,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (14,13,true,0), (15,13,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g65) (edge g19) targetg65at30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g66 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (12,11), (12,13), (12,14)]

def g67 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg67 : Universal (edge g67) 11 :=
  LeafCertificates.relabel g67 PureSites.g625 ([9, 5, 6, 7, 8, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg625) (by decide)

theorem boundg66 : Universal (edge g66) 16 :=
  combine_pieces g66 g21 g67 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg21) (by exact @boundg67) (by decide) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g66 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg66) (by exact @boundg1) (by decide) (by decide)

def g68 : Edges 15 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (12,11), (12,13), (12,14)]

def g69 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g70 : Edges 10 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6)]

def g71 : Edges 8 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6)]

theorem boundg71 : Universal (edge g71) 9 :=
  LeafCertificates.relabel g71 g27 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg70 : Universal (edge g70) 10 :=
  combine_pieces g70 g71 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    9 2 (by exact @boundg71) (by exact @boundg7) (by decide) (by decide)

def g69p8 : Rule (edge g69) :=
  labelled_rule g69 g1 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg70) (by decide) (by decide)

def g72 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

theorem boundg72 : Universal (edge g72) 8 :=
  LeafCertificates.relabel g72 PilotChildren.g906 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g32 g72 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg32) (by exact @boundg72) (by decide) (by decide)

def g69p6 : Rule (edge g69) :=
  labelled_rule g69 g26 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @boundg26) (by exact @boundg9) (by decide) (by decide)

def g73 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0)]

theorem boundg73 : Universal (edge g73) 9 :=
  LeafCertificates.relabel g73 PureSites.g1385 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg1385) (by decide)

def g69p7 : Rule (edge g69) :=
  labelled_rule g69 g10 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg10) (by exact @boundg73) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 14 :=
  by_window ([g69p8, g69p1, g69p6, g69p7] : List (Rule (edge g69))).get 14 0 7 (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 17 :=
  combine_pieces g68 g69 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @boundg69) (by exact @boundg26) (by decide) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g1 g68 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg68) (by decide) (by decide)

theorem targetg65at30 : Universal (edge g65) 30 :=
  ScoreSeed.by_scores ([g65p0, g65p1] : List (Rule (edge g65))).get 30 14 16 (by decide) targetg65at30mid

theorem case5 : Universal (edge g65) 30 :=
  LeafCertificates.relabel g65 g65 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg65at30) (by decide)

def g74 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def targetg74at32grade : Fin 17 → ℕ := ([16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg74at32mid : PortOrder.Middle (edge g74) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g74) targetg74at32grade 32 15 17 {0}
    [(1,0,false,0), (6,0,false,0), (11,0,false,0), (2,1,true,0), (7,6,false,0), (12,11,false,0), (3,2,false,0), (8,7,false,0), (14,12,false,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (10,8,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g74) (edge g19) targetg74at32grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g75 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g76 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

def g77 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg77 : Universal (edge g77) 8 :=
  LeafCertificates.relabel g77 g17 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg76 : Universal (edge g76) 12 :=
  combine_pieces g76 g77 g23 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg77) (by exact @boundg23) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 17 :=
  combine_pieces g75 g21 g76 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg21) (by exact @boundg76) (by decide) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g75 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg75) (by exact @boundg1) (by decide) (by decide)

def g78 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg78 : Universal (edge g78) 18 :=
  combine_pieces g78 g3 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg3) (by exact @boundg26) (by decide) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g1 g78 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg78) (by decide) (by decide)

theorem targetg74at32 : Universal (edge g74) 32 :=
  ScoreSeed.by_scores ([g74p0, g74p1] : List (Rule (edge g74))).get 32 15 17 (by decide) targetg74at32mid

theorem case6 : Universal (edge g74) 32 :=
  LeafCertificates.relabel g74 g74 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg74at32) (by decide)

def g79 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g80 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g81 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg81 : Universal (edge g81) 13 :=
  combine_pieces g81 g15 g23 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg15) (by exact @boundg23) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 18 :=
  combine_pieces g80 g21 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 13 (by exact @boundg21) (by exact @boundg81) (by decide) (by decide)

def g79p0 : Rule (edge g79) :=
  labelled_rule g79 g80 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg80) (by exact @boundg1) (by decide) (by decide)

def g82 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg82 : Universal (edge g82) 15 :=
  combine_pieces g82 g21 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg21) (by exact @boundg15) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g79) :=
  PortOrder.labelled g79 (PortOrder.four 4 0 12 0) (PortOrder.four 5 0 15 0) (PortOrder.four 17 0 15 0)
    (PortOrder.forests g32 g1 g82 g1) (PortOrder.four_bounds g32 g1 g82 g1 (by exact @boundg32) (by exact @boundg1) (by exact @boundg82) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g32 g1 g82 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed7 : Universal (edge g79) 34 :=
  SingleCatalog.equal_score ([g79p0] : List (Rule (edge g79))).get a1 17 true (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g79) 34 :=
  LeafCertificates.relabel g79 g79 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @fixed7) (by decide)

def g83 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (13,12), (14,13), (15,13)]

def roottargetg83at30 : Rooting (rev (edge g83)) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 0, 6, 7, 8, 7, 0, 11, 12, 13, 13]).get,([0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 3, 1, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg83at30 : Universal (edge g83) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g83) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg83at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case8 : Universal (edge g83) 30 :=
  LeafCertificates.relabel g83 g83 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg83at30) (by decide)

def g84 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def roottargetg84at32 : Rooting (rev (edge g84)) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 0, 6, 7, 8, 7, 0, 11, 12, 12, 14, 14]).get,([0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 3, 1, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg84at32 : Universal (edge g84) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g84) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg84at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case9 : Universal (edge g84) 32 :=
  LeafCertificates.relabel g84 g84 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg84at32) (by decide)

def g85 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g86 : Edges 4 := [(1,0), (1,2), (3,0)]

def g87 : Edges 12 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg86 : Universal (edge g86) 4 :=
  LeafCertificates.relabel g86 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g88 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

theorem boundg88 : Universal (edge g88) 7 :=
  LeafCertificates.relabel g88 g8 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg8) (by decide)

theorem boundg87 : Universal (edge g87) 14 :=
  combine_pieces g87 g63 g88 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg63) (by exact @boundg88) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g85) :=
  PortOrder.labelled g85 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g1 g86 g87 g1) (PortOrder.four_bounds g1 g86 g87 g1 (by exact @boundg1) (by exact @boundg86) (by exact @boundg87) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g85.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g86 g87 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg85at34 : Universal (edge g85) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g85))).get ([a2] : List (PortOrder.Rule (edge g85))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g85) 34 :=
  LeafCertificates.relabel g85 g85 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg85at34) (by decide)

def g89 : Edges 19 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g90 : Edges 13 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g91 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg91 : Universal (edge g91) 12 :=
  LeafCertificates.relabel g91 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg90 : Universal (edge g90) 15 :=
  combine_pieces g90 g91 g88 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 7 (by exact @boundg91) (by exact @boundg88) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g89) :=
  PortOrder.labelled g89 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g1 g86 g90 g1) (PortOrder.four_bounds g1 g86 g90 g1 (by exact @boundg1) (by exact @boundg86) (by exact @boundg90) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g89.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g86 g90 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg89at36 : Universal (edge g89) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g89))).get ([a3] : List (PortOrder.Rule (edge g89))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g89) 36 :=
  LeafCertificates.relabel g89 g89 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg89at36) (by decide)

def g92 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (13,12), (13,14), (13,15)]

def g93 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg93 : Universal (edge g93) 12 :=
  LeafCertificates.relabel g93 PortBatch.g575 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg575) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g92) :=
  PortOrder.labelled g92 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g86 g93 g1) (PortOrder.four_bounds g1 g86 g93 g1 (by exact @boundg1) (by exact @boundg86) (by exact @boundg93) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g92.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g86 g93 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg92at30 : Universal (edge g92) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g92))).get ([a4] : List (PortOrder.Rule (edge g92))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g92) 30 :=
  LeafCertificates.relabel g92 g92 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg92at30) (by decide)

def g94 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g95 : Edges 11 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

theorem boundg95 : Universal (edge g95) 13 :=
  combine_pieces g95 g88 g77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 8 (by exact @boundg88) (by exact @boundg77) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g94) :=
  PortOrder.labelled g94 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g86 g95 g1) (PortOrder.four_bounds g1 g86 g95 g1 (by exact @boundg1) (by exact @boundg86) (by exact @boundg95) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g94.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g86 g95 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg94at32 : Universal (edge g94) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g94))).get ([a5] : List (PortOrder.Rule (edge g94))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g94) 32 :=
  LeafCertificates.relabel g94 g94 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg94at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow14
