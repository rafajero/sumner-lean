import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren06
import Sumner_PilotChildren10
import Sumner_PilotChildren24
import Sumner_PortCases01
import Sumner_PortCases10
import Sumner_PortCases14
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer07x02
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow28
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (13,14), (13,15)]

def targetg0at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1 : Edges 1 := []

theorem boundg1 : Universal (edge g1) 1 :=
  LeafCertificates.relabel g1 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg0at30mid : PortOrder.Middle (edge g0) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g0) targetg0at30grade 30 14 16 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (8,0,false,0), (12,7,false,0), (9,8,true,0), (13,12,false,0), (10,9,false,0), (14,13,true,0), (15,13,true,0), (11,10,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g0) (edge g1) targetg0at30grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g2 : Edges 15 := [(0,1), (2,1), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (12,11), (12,13), (12,14)]

def g3 : Edges 0 := []

def g4 : Edges 12 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7), (8,3), (9,8), (9,10), (9,11)]

def g5 : Edges 3 := [(0,1), (0,2)]

theorem boundg4 : Universal (edge g4) 16 :=
  LeafCertificates.relabel g4 SingleBranchCases.c5bfca1efc9fbb3dd ([0, 1, 7, 2, 8, 9, 10, 11, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.c9d9a82458c12a760) (by decide)

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg2 : Universal (edge g2) 16 :=
  combine_pieces g2 g4 g5 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g0p3 : Rule (edge g0) :=
  labelled_rule g0 g2 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

def g6 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (12,11), (12,13), (12,14)]

def g7 : Edges 11 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (8,7), (8,9), (8,10)]

def g8 : Edges 4 := [(1,0), (1,2), (1,3)]

def g9 : Edges 10 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2)]

def g10 : Edges 8 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2)]

def g11 : Edges 2 := []

theorem boundg10 : Universal (edge g10) 10 :=
  LeafCertificates.relabel g10 SingleBranchCases.cf62085cb20f99b0f ([1, 2, 3, 4, 5, 6, 7, 0]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8a25717cdad9f157) (by decide)

theorem boundg11 : Universal (edge g11) 2 :=
  LeafCertificates.relabel g11 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg9 : Universal (edge g9) 10 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g7p8 : Rule (edge g7) :=
  labelled_rule g7 g3 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg9) (by decide) (by decide)

def g12 : Edges 4 := [(0,1), (2,1), (2,3)]

def g13 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

theorem boundg12 : Universal (edge g12) 4 :=
  LeafCertificates.relabel g12 PortBatch.g8 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem boundg13 : Universal (edge g13) 8 :=
  LeafCertificates.relabel g13 PilotChildren.g906 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

def g7p0 : Rule (edge g7) :=
  labelled_rule g7 g12 g13 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 16 :=
  by_window ([g7p8, g7p0] : List (Rule (edge g7))).get 16 0 8 (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg6 : Universal (edge g6) 17 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g3 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg3) (by exact @boundg6) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  ScoreSeed.by_scores ([g0p3, g0p2] : List (Rule (edge g0))).get 30 14 16 (by decide) targetg0at30mid

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g14 : Edges 17 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (14,12), (14,15), (14,16)]

def targetg14at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg14at32mid : PortOrder.Middle (edge g14) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g14) targetg14at32grade 32 14 17 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (8,0,false,0), (12,7,false,0), (9,8,true,0), (14,12,false,0), (10,9,false,0), (15,14,true,0), (16,14,true,0), (11,10,true,0), (13,12,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g14) (edge g1) targetg14at32grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g15 : Edges 16 := [(1,2), (3,2), (3,4), (3,5), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (13,14), (13,15)]

def g16 : Edges 5 := [(1,0), (1,2), (3,2), (3,4)]

def g17 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (8,9), (8,10)]

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 NearLeaf.g35 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg35) (by decide)

def g18 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

def g19 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem boundg19 : Universal (edge g19) 8 :=
  LeafCertificates.relabel g19 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg17 : Universal (edge g17) 13 :=
  combine_pieces g17 g18 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 18 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g15 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg15) (by exact @boundg3) (by decide) (by decide)

def g20 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (13,14), (13,15)]

def g21 : Edges 12 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (7,8), (9,7), (9,10), (9,11)]

def g22 : Edges 11 := [(0,1), (2,1), (4,3), (4,5), (6,2), (6,7), (8,6), (8,9), (8,10)]

def g23 : Edges 8 := [(0,1), (2,1), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g24 : Edges 3 := [(1,0), (1,2)]

def g25 : Edges 7 := [(0,1), (2,1), (3,2), (3,4)]

theorem boundg25 : Universal (edge g25) 7 :=
  LeafCertificates.relabel g25 SingleBranchCases.c2f47caf7cc521968 ([1, 0, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7510264fea5dbd70) (by decide)

def g23p5 : Rule (edge g23) :=
  labelled_rule g23 g3 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg25) (by decide) (by decide)

def g26 : Edges 4 := [(0,1), (2,1)]

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 DeferredCases.g56 ([2, 1, 3, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def g23p3 : Rule (edge g23) :=
  labelled_rule g23 g5 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg5) (by exact @boundg26) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 11 :=
  by_window ([g23p5, g23p3] : List (Rule (edge g23))).get 11 0 4 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 4 :=
  LeafCertificates.relabel g24 g5 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg22 : Universal (edge g22) 12 :=
  combine_pieces g22 g23 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

def g21p3 : Rule (edge g21) :=
  labelled_rule g21 g3 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

def g27 : Edges 8 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 SingleBranchCases.ceffb5f764ef9e56f ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c45cc1cbc7225561e) (by decide)

def g21p7 : Rule (edge g21) :=
  labelled_rule g21 g5 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg5) (by exact @boundg27) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 16 :=
  by_window ([g21p3, g21p7] : List (Rule (edge g21))).get 16 0 8 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 18 :=
  combine_pieces g20 g21 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg21) (by exact @boundg8) (by decide) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g3 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg20) (by decide) (by decide)

theorem targetg14at32 : Universal (edge g14) 32 :=
  ScoreSeed.by_scores ([g14p1, g14p2] : List (Rule (edge g14))).get 32 14 17 (by decide) targetg14at32mid

theorem case1 : Universal (edge g14) 32 :=
  LeafCertificates.relabel g14 g14 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg14at32) (by decide)

def g28 : Edges 18 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg28at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg28at34mid : PortOrder.Middle (edge g28) 34 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g28) targetg28at34grade 34 14 18 {4}
    [(3,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (8,0,false,0), (12,7,false,0), (9,8,true,0), (13,12,true,0), (15,12,false,0), (10,9,false,0), (16,15,true,0), (17,15,true,0), (11,10,true,0), (14,12,true,0), (5,4,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g28) (edge g1) targetg28at34grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g29 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g30 : Edges 13 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g31 : Edges 12 := [(0,1), (2,1), (4,3), (4,5), (6,2), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g32 : Edges 9 := [(0,1), (2,1), (3,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g33 : Edges 8 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 SingleBranchCases.c851ea67f6066d784 ([1, 0, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8516f48ec7bd556e) (by decide)

def g32p6 : Rule (edge g32) :=
  labelled_rule g32 g3 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg33) (by decide) (by decide)

def g34 : Edges 5 := [(0,1), (2,1)]

theorem boundg34 : Universal (edge g34) 5 :=
  LeafCertificates.relabel g34 PilotChildren.g356 ([3, 0, 4, 1, 2]).get true (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

def g32p3 : Rule (edge g32) :=
  labelled_rule g32 g5 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg34) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 12 :=
  by_window ([g32p6, g32p3] : List (Rule (edge g32))).get 12 0 5 (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 13 :=
  combine_pieces g31 g32 g24 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg32) (by exact @boundg24) (by decide) (by decide)

def g30p3 : Rule (edge g30) :=
  labelled_rule g30 g3 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg3) (by exact @boundg31) (by decide) (by decide)

def g35 : Edges 9 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

theorem boundg35 : Universal (edge g35) 9 :=
  LeafCertificates.relabel g35 PureSites.g2006 ([4, 5, 6, 3, 0, 1, 2, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2006) (by decide)

def g30p7 : Rule (edge g30) :=
  labelled_rule g30 g5 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg5) (by exact @boundg35) (by decide) (by decide)

def g36 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

def g37 : Edges 6 := [(0,1), (2,0), (2,3), (4,3), (4,5)]

theorem boundg36 : Universal (edge g36) 8 :=
  LeafCertificates.relabel g36 g19 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg19) (by decide)

theorem boundg37 : Universal (edge g37) 8 :=
  LeafCertificates.relabel g37 PureSites.g1457 ([1, 2, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1457) (by decide)

def g30p2 : Rule (edge g30) :=
  labelled_rule g30 g36 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 17 :=
  by_window ([g30p3, g30p7, g30p2] : List (Rule (edge g30))).get 17 0 8 (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 19 :=
  combine_pieces g29 g30 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @boundg30) (by exact @boundg8) (by decide) (by decide)

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g3 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg3) (by exact @boundg29) (by decide) (by decide)

def g38 : Edges 17 := [(1,2), (3,2), (3,4), (3,5), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g39 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g40 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg40 : Universal (edge g40) 10 :=
  LeafCertificates.relabel g40 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg39 : Universal (edge g39) 15 :=
  combine_pieces g39 g18 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 10 (by exact @boundg18) (by exact @boundg40) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 20 :=
  combine_pieces g38 g16 g39 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 15 (by exact @boundg16) (by exact @boundg39) (by decide) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g38 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg38) (by exact @boundg3) (by decide) (by decide)

theorem targetg28at34 : Universal (edge g28) 34 :=
  ScoreSeed.by_scores ([g28p2, g28p1] : List (Rule (edge g28))).get 34 14 18 (by decide) targetg28at34mid

theorem case2 : Universal (edge g28) 34 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg28at34) (by decide)

def g41 : Edges 19 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g42 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

def g43 : Edges 11 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,0), (7,8), (9,8), (9,10)]

theorem boundg42 : Universal (edge g42) 10 :=
  LeafCertificates.relabel g42 g40 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg40) (by decide)

theorem boundg43 : Universal (edge g43) 19 :=
  LeafCertificates.relabel g43 PureSites.g1788 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1788) (by decide)

def g41p7 : Rule (edge g41) :=
  labelled_rule g41 g42 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 19 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

def g44 : Edges 13 := [(2,0), (2,3), (4,3), (4,5), (6,1), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

def g45 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg45 : Universal (edge g45) 12 :=
  LeafCertificates.relabel g45 PendantCases.g56 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg44 : Universal (edge g44) 16 :=
  combine_pieces g44 g45 g16 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg45) (by exact @boundg16) (by decide) (by decide)

noncomputable def a0roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests g3 g8 g44 g3) (PortOrder.four_bounds g3 g8 g44 g3 (by exact @boundg3) (by exact @boundg8) (by exact @boundg44) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g8 g44 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g46 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,8), (6,9), (10,6), (10,11), (10,12)]

theorem boundg46 : Universal (edge g46) 16 :=
  combine_pieces g46 g45 g18 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg45) (by exact @boundg18) (by decide) (by decide)

noncomputable def a1roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 4 0 13 0) (PortOrder.four 4 0 16 0) (PortOrder.four 17 0 16 0)
    (PortOrder.forests g12 g3 g46 g3) (PortOrder.four_bounds g12 g3 g46 g3 (by exact @boundg12) (by exact @boundg3) (by exact @boundg46) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g12 g3 g46 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at36 : Universal (edge g41) 36 :=
  PortOrder.by_crossing ([g41p7] : List (Rule (edge g41))).get ([a0, a1] : List (PortOrder.Rule (edge g41))).get 36 18 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g41) 36 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg41at36) (by decide)

def g47 : Edges 16 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (14,13), (15,13)]

def roottargetg47at30 : Rooting (rev (edge g47)) :=
  ⟨1,([1, 1, 1, 2, 3, 4, 4, 1, 0, 8, 9, 10, 7, 12, 13, 13]).get,([1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg47at30 : Universal (edge g47) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g47) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg47at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case4 : Universal (edge g47) 30 :=
  LeafCertificates.relabel g47 g47 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg47at30) (by decide)

def g48 : Edges 16 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (13,14), (13,15)]

def g49 : Edges 15 := [(0,1), (2,1), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (12,11), (12,13), (12,14)]

def g50 : Edges 3 := [(1,0), (2,0)]

theorem boundg50 : Universal (edge g50) 4 :=
  LeafCertificates.relabel g50 g24 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

theorem boundg49 : Universal (edge g49) 16 :=
  combine_pieces g49 g4 g50 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg4) (by exact @boundg50) (by decide) (by decide)

def g48p3 : Rule (edge g48) :=
  labelled_rule g48 g3 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg3) (by exact @boundg49) (by decide) (by decide)

def g51 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg51 : Universal (edge g51) 12 :=
  LeafCertificates.relabel g51 PortBatch.g572 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg572) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g48) :=
  PortOrder.labelled g48 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g12 g3 g51 g3) (PortOrder.four_bounds g12 g3 g51 g3 (by exact @boundg12) (by exact @boundg3) (by exact @boundg51) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g48.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g12 g3 g51 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg48at30 : Universal (edge g48) 30 :=
  PortOrder.by_crossing ([g48p3] : List (Rule (edge g48))).get ([a2] : List (PortOrder.Rule (edge g48))).get 30 15 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g48) 30 :=
  LeafCertificates.relabel g48 g48 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg48at30) (by decide)

def g52 : Edges 16 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (14,13), (15,13)]

def g53 : Edges 11 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g54 : Edges 10 := [(1,0), (2,1), (5,0), (6,5), (7,6), (8,7), (9,7)]

def g55 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5), (7,5)]

def g56 : Edges 5 := [(1,0), (2,1), (3,0), (4,3)]

theorem boundg56 : Universal (edge g56) 5 :=
  LeafCertificates.relabel g56 PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

def g55p5 : Rule (edge g55) :=
  labelled_rule g55 g11 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg11) (by exact @boundg56) (by decide) (by decide)

def g57 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,5)]

theorem boundg57 : Universal (edge g57) 7 :=
  LeafCertificates.relabel g57 SingleBranchCases.c9d600f894d57c86a ([0, 5, 6, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.c33bb640c5a97a604) (by decide)

def g55p6 : Rule (edge g55) :=
  labelled_rule g55 g3 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg57) (by decide) (by decide)

def g58 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg58 : Universal (edge g58) 4 :=
  LeafCertificates.relabel g58 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g55p4 : Rule (edge g55) :=
  labelled_rule g55 g50 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg50) (by exact @boundg58) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 9 :=
  by_window ([g55p5, g55p6, g55p4] : List (Rule (edge g55))).get 9 0 4 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  combine_pieces g54 g55 g11 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 2 (by exact @boundg55) (by exact @boundg11) (by decide) (by decide)

def g53p3 : Rule (edge g53) :=
  labelled_rule g53 g3 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg54) (by decide) (by decide)

def g59 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg59 : Universal (edge g59) 7 :=
  LeafCertificates.relabel g59 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g53p1 : Rule (edge g53) :=
  labelled_rule g53 g8 g59 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 7 (by exact @boundg8) (by exact @boundg59) (by decide) (by decide)

def g60 : Edges 7 := [(1,0), (2,0), (3,2), (4,3), (5,4), (6,4)]

theorem boundg60 : Universal (edge g60) 9 :=
  LeafCertificates.relabel g60 PureSites.g1385 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1385) (by decide)

def g53p2 : Rule (edge g53) :=
  labelled_rule g53 g5 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @boundg5) (by exact @boundg60) (by decide) (by decide)

def g61 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg61 : Universal (edge g61) 5 :=
  LeafCertificates.relabel g61 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

def g53p6 : Rule (edge g53) :=
  labelled_rule g53 g61 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg61) (by exact @boundg13) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 14 :=
  by_window ([g53p3, g53p1, g53p2, g53p6] : List (Rule (edge g53))).get 14 0 7 (by decide) (by decide)

def g52p0 : Rule (edge g52) :=
  labelled_rule g52 g12 g53 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 14 (by exact @boundg12) (by exact @boundg53) (by decide) (by decide)

def g62 : Edges 15 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,7), (12,11), (13,12), (14,12)]

def g63 : Edges 12 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,7), (9,8), (10,9), (11,9)]

def g64 : Edges 11 := [(0,1), (2,1), (3,2), (6,1), (7,6), (8,7), (9,8), (10,8)]

def g65 : Edges 9 := [(0,1), (2,1), (3,2), (4,1), (5,4), (6,5), (7,6), (8,6)]

def g66 : Edges 8 := [(2,1), (4,3), (5,4), (6,5), (7,5)]

theorem boundg66 : Universal (edge g66) 8 :=
  LeafCertificates.relabel g66 SingleBranchCases.c8974e957b1f102b9 ([7, 1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.c2f53c3349e9ba537) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g66 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg66) (by exact @boundg3) (by decide) (by decide)

def g67 : Edges 4 := [(0,1), (2,1), (3,2)]

theorem boundg67 : Universal (edge g67) 4 :=
  LeafCertificates.relabel g67 g58 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg58) (by decide)

def g65p4 : Rule (edge g65) :=
  labelled_rule g65 g61 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg61) (by exact @boundg67) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 12 :=
  by_window ([g65p1, g65p4] : List (Rule (edge g65))).get 12 5 0 (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 12 :=
  combine_pieces g64 g65 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg65) (by exact @boundg11) (by decide) (by decide)

def g63p4 : Rule (edge g63) :=
  labelled_rule g63 g3 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg64) (by decide) (by decide)

def g68 : Edges 7 := [(0,1), (2,1), (3,2), (4,3), (5,4), (6,4)]

theorem boundg68 : Universal (edge g68) 9 :=
  LeafCertificates.relabel g68 g60 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg60) (by decide)

def g63p2 : Rule (edge g63) :=
  labelled_rule g63 g8 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 9 (by exact @boundg8) (by exact @boundg68) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 18 :=
  by_window ([g63p4, g63p2] : List (Rule (edge g63))).get 18 0 9 (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 18 :=
  combine_pieces g62 g63 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @boundg63) (by exact @boundg24) (by decide) (by decide)

def g52p8 : Rule (edge g52) :=
  labelled_rule g52 g3 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg62) (by decide) (by decide)

theorem targetg52at30 : Universal (edge g52) 30 :=
  by_window ([g52p0, g52p8] : List (Rule (edge g52))).get 30 0 14 (by decide) (by decide)

theorem case6 : Universal (edge g52) 30 :=
  LeafCertificates.relabel g52 g52 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg52at30) (by decide)

def g69 : Edges 16 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (13,12), (13,14), (13,15)]

def g70 : Edges 15 := [(2,1), (3,2), (3,4), (3,5), (7,0), (7,8), (9,8), (9,10), (11,6), (12,11), (12,13), (12,14)]

def g71 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9)]

theorem boundg71 : Universal (edge g71) 12 :=
  LeafCertificates.relabel g71 PortBatch.g756 ([2, 1, 0, 3, 4, 7, 6, 5, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg756) (by decide)

theorem boundg70 : Universal (edge g70) 17 :=
  combine_pieces g70 g16 g71 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg16) (by exact @boundg71) (by decide) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g70 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg70) (by exact @boundg3) (by decide) (by decide)

def g72 : Edges 11 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g73 : Edges 10 := [(1,0), (2,1), (5,0), (6,5), (7,6), (7,8), (7,9)]

def g74 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,4), (5,6), (5,7)]

theorem boundg74 : Universal (edge g74) 10 :=
  LeafCertificates.relabel g74 SingleBranchCases.ccdce5709991bdf62 ([1, 7, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.c06936391081e7b9e) (by decide)

theorem boundg73 : Universal (edge g73) 10 :=
  combine_pieces g73 g74 g11 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg74) (by exact @boundg11) (by decide) (by decide)

def g72p3 : Rule (edge g72) :=
  labelled_rule g72 g3 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg73) (by decide) (by decide)

def g72p1 : Rule (edge g72) :=
  labelled_rule g72 g8 g13 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @boundg8) (by exact @boundg13) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 16 :=
  by_window ([g72p3, g72p1] : List (Rule (edge g72))).get 16 0 8 (by decide) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g12 g72 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @boundg12) (by exact @boundg72) (by decide) (by decide)

def g75 : Edges 15 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,7), (12,11), (12,13), (12,14)]

def g76 : Edges 12 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,7), (9,8), (9,10), (9,11)]

def g77 : Edges 11 := [(0,1), (2,1), (3,2), (6,1), (7,6), (8,7), (8,9), (8,10)]

def g78 : Edges 9 := [(0,1), (2,1), (3,2), (4,1), (5,4), (6,5), (6,7), (6,8)]

def g79 : Edges 8 := [(2,1), (4,3), (5,4), (5,6), (5,7)]

theorem boundg79 : Universal (edge g79) 8 :=
  LeafCertificates.relabel g79 PilotChildren.g232 ([7, 6, 5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg232) (by decide)

def g78p1 : Rule (edge g78) :=
  labelled_rule g78 g79 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg79) (by exact @boundg3) (by decide) (by decide)

def g78p4 : Rule (edge g78) :=
  labelled_rule g78 g8 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg8) (by exact @boundg67) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 12 :=
  by_window ([g78p1, g78p4] : List (Rule (edge g78))).get 12 6 0 (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 12 :=
  combine_pieces g77 g78 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg78) (by exact @boundg11) (by decide) (by decide)

def g76p4 : Rule (edge g76) :=
  labelled_rule g76 g3 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg77) (by decide) (by decide)

def g80 : Edges 7 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6)]

theorem boundg80 : Universal (edge g80) 10 :=
  LeafCertificates.relabel g80 PureSites.g1337 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1337) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g8 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @boundg8) (by exact @boundg80) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 20 :=
  by_window ([g76p4, g76p2] : List (Rule (edge g76))).get 20 0 10 (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 20 :=
  combine_pieces g75 g76 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @boundg76) (by exact @boundg24) (by decide) (by decide)

def g69p8 : Rule (edge g69) :=
  labelled_rule g69 g3 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg3) (by exact @boundg75) (by decide) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g69) :=
  PortOrder.labelled g69 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g12 g3 g71 g3) (PortOrder.four_bounds g12 g3 g71 g3 (by exact @boundg12) (by exact @boundg3) (by exact @boundg71) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g69.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g12 g3 g71 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg69at30 : Universal (edge g69) 30 :=
  PortOrder.by_crossing ([g69p1, g69p0, g69p8] : List (Rule (edge g69))).get ([a3] : List (PortOrder.Rule (edge g69))).get 30 15 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g69) 30 :=
  LeafCertificates.relabel g69 g69 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg69at30) (by decide)

def g81 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (14,13), (15,13)]

def roottargetg81at30 : Rooting (rev (edge g81)) :=
  ⟨1,([1, 1, 1, 2, 3, 4, 4, 1, 0, 8, 9, 10, 7, 12, 13, 13]).get,([1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg81at30 : Universal (edge g81) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g81) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg81at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case8 : Universal (edge g81) 30 :=
  LeafCertificates.relabel g81 g81 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg81at30) (by decide)

def g82 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (15,14), (16,14)]

def roottargetg82at32 : Rooting (rev (edge g82)) :=
  ⟨1,([1, 1, 1, 2, 3, 4, 4, 1, 0, 8, 9, 10, 7, 12, 12, 14, 14]).get,([1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg82at32 : Universal (edge g82) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g82) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg82at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case9 : Universal (edge g82) 32 :=
  LeafCertificates.relabel g82 g82 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg82at32) (by decide)

def g83 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g84 : Edges 4 := [(1,0), (1,2), (3,2)]

def g85 : Edges 12 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg84 : Universal (edge g84) 4 :=
  LeafCertificates.relabel g84 g12 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

def g86 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

def g87 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

theorem boundg86 : Universal (edge g86) 10 :=
  LeafCertificates.relabel g86 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg87 : Universal (edge g87) 7 :=
  LeafCertificates.relabel g87 PortPilot.g64 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg85 : Universal (edge g85) 14 :=
  combine_pieces g85 g86 g87 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg86) (by exact @boundg87) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g83) :=
  PortOrder.labelled g83 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g3 g84 g85 g3) (PortOrder.four_bounds g3 g84 g85 g3 (by exact @boundg3) (by exact @boundg84) (by exact @boundg85) (by exact @boundg3))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g83.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g84 g85 g3) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg83at34 : Universal (edge g83) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g83))).get ([a4] : List (PortOrder.Rule (edge g83))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g83) 34 :=
  LeafCertificates.relabel g83 g83 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg83at34) (by decide)

def g88 : Edges 19 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g89 : Edges 13 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,6), (11,10), (12,10)]

def g90 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg90 : Universal (edge g90) 12 :=
  LeafCertificates.relabel g90 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg89 : Universal (edge g89) 15 :=
  combine_pieces g89 g90 g87 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 7 (by exact @boundg90) (by exact @boundg87) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 13 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g88) :=
  PortOrder.labelled g88 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g3 g84 g89 g3) (PortOrder.four_bounds g3 g84 g89 g3 (by exact @boundg3) (by exact @boundg84) (by exact @boundg89) (by exact @boundg3))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g88.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g84 g89 g3) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg88at36 : Universal (edge g88) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g88))).get ([a5] : List (PortOrder.Rule (edge g88))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g88) 36 :=
  LeafCertificates.relabel g88 g88 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg88at36) (by decide)

def g91 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (13,12), (13,14), (13,15)]

def g92 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg92 : Universal (edge g92) 12 :=
  LeafCertificates.relabel g92 PortBatch.g575 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg575) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g91) :=
  PortOrder.labelled g91 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g3 g84 g92 g3) (PortOrder.four_bounds g3 g84 g92 g3 (by exact @boundg3) (by exact @boundg84) (by exact @boundg92) (by exact @boundg3))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g91.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g84 g92 g3) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg91at30 : Universal (edge g91) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g91))).get ([a6] : List (PortOrder.Rule (edge g91))).get 30 15 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g91) 30 :=
  LeafCertificates.relabel g91 g91 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg91at30) (by decide)

def g93 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g94 : Edges 11 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

theorem boundg94 : Universal (edge g94) 13 :=
  combine_pieces g94 g87 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 8 (by exact @boundg87) (by exact @boundg19) (by decide) (by decide)

noncomputable def a7roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g93) :=
  PortOrder.labelled g93 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g3 g84 g94 g3) (PortOrder.four_bounds g3 g84 g94 g3 (by exact @boundg3) (by exact @boundg84) (by exact @boundg94) (by exact @boundg3))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g93.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g84 g94 g3) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg93at32 : Universal (edge g93) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g93))).get ([a7] : List (PortOrder.Rule (edge g93))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g93) 32 :=
  LeafCertificates.relabel g93 g93 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg93at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow28
