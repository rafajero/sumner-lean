import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren23
import Sumner_PilotChildren24
import Sumner_PortCases01
import Sumner_PortCases04
import Sumner_PortCases10
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSites02
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer07x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow13
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg0at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

def g1 : Edges 1 := []

theorem boundg1 : Universal (edge g1) 1 :=
  LeafCertificates.relabel g1 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg0at34mid : PortOrder.Middle (edge g0) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g0) targetg0at34grade 34 15 19 {12}
    [(2,12,true,0), (15,12,false,0), (1,2,false,0), (16,15,false,0), (17,15,false,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (5,4,true,0), (6,4,true,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g0) (edge g1) targetg0at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g2 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g3 : Edges 0 := []

def g4 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g5 : Edges 9 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4), (8,4)]

def g6 : Edges 3 := [(1,0), (2,0)]

def g7 : Edges 4 := [(0,1)]

theorem boundg6 : Universal (edge g6) 4 :=
  LeafCertificates.relabel g6 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

def g4p2 : Rule (edge g4) :=
  labelled_rule g4 g6 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g8 : Edges 2 := []

def g9 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg8 : Universal (edge g8) 2 :=
  LeafCertificates.relabel g8 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg9 : Universal (edge g9) 8 :=
  LeafCertificates.relabel g9 NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

def g4p5 : Rule (edge g4) :=
  labelled_rule g4 g8 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  by_window ([g4p2, g4p5] : List (Rule (edge g4))).get 12 2 4 (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 11 :=
  LeafCertificates.relabel g5 PureSites.g2075 ([5, 6, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem boundg2 : Universal (edge g2) 19 :=
  combine_pieces g2 g4 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g2 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

def g10 : Edges 17 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g11 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g12 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg11 : Universal (edge g11) 14 :=
  LeafCertificates.relabel g11 SingleBranchCases.cc531cd430a192b5d ([1, 0, 6, 7, 8, 2, 3, 4, 5, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb600129dadb8cf53) (by decide)

theorem boundg12 : Universal (edge g12) 10 :=
  LeafCertificates.relabel g12 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg10 : Universal (edge g10) 20 :=
  combine_pieces g10 g11 g12 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 10 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g10 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

theorem targetg0at34 : Universal (edge g0) 34 :=
  ScoreSeed.by_scores ([g0p0, g0p1] : List (Rule (edge g0))).get 34 15 19 (by decide) targetg0at34mid

theorem case0 : Universal (edge g0) 34 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg0at34) (by decide)

def g13 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (13,14), (13,15)]

def targetg13at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg13at30mid : PortOrder.Middle (edge g13) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g13) targetg13at30grade 30 13 16 {4}
    [(3,4,true,0), (5,4,true,0), (0,3,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (12,2,false,0), (13,12,false,0), (14,13,true,0), (15,13,true,0), (11,7,false,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g13) (edge g1) targetg13at30grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g14 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

def g15 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g16 : Edges 10 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,6), (7,8), (7,9)]

theorem boundg15 : Universal (edge g15) 8 :=
  LeafCertificates.relabel g15 DeferredCases.g20 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem boundg16 : Universal (edge g16) 12 :=
  LeafCertificates.relabel g16 SingleBranchCases.c7b9a91b3ed185f58 ([2, 1, 4, 3, 5, 6, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c2af4b64d9fd99651) (by decide)

theorem boundg14 : Universal (edge g14) 17 :=
  combine_pieces g14 g15 g16 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g13p0 : Rule (edge g13) :=
  labelled_rule g13 g14 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg14) (by exact @boundg3) (by decide) (by decide)

def g17 : Edges 15 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

def g18 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg18 : Universal (edge g18) 7 :=
  LeafCertificates.relabel g18 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg17 : Universal (edge g17) 17 :=
  combine_pieces g17 g11 g18 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 7 (by exact @boundg11) (by exact @boundg18) (by decide) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g3 g17 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg3) (by exact @boundg17) (by decide) (by decide)

theorem targetg13at30 : Universal (edge g13) 30 :=
  ScoreSeed.by_scores ([g13p0, g13p1] : List (Rule (edge g13))).get 30 13 16 (by decide) targetg13at30mid

theorem case1 : Universal (edge g13) 30 :=
  LeafCertificates.relabel g13 g13 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg13at30) (by decide)

def g19 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (14,15), (14,16)]

def targetg19at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg19at32mid : PortOrder.Middle (edge g19) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g19) targetg19at32grade 32 14 17 {4}
    [(3,4,true,0), (5,4,true,0), (0,3,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (12,2,false,0), (14,12,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g19) (edge g1) targetg19at32grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g21 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g22 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g21p4 : Rule (edge g21) :=
  labelled_rule g21 g3 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

def g23 : Edges 3 := [(0,1), (0,2)]

def g24 : Edges 3 := [(0,1)]

theorem boundg23 : Universal (edge g23) 4 :=
  LeafCertificates.relabel g23 g6 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg6) (by decide)

theorem boundg24 : Universal (edge g24) 3 :=
  LeafCertificates.relabel g24 DeferredCases.g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g23 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  by_window ([g21p4, g21p2] : List (Rule (edge g21))).get 10 0 3 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 18 :=
  combine_pieces g20 g21 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg21) (by exact @boundg5) (by decide) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g20 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg20) (by exact @boundg3) (by decide) (by decide)

def g25 : Edges 16 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g26 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg25 : Universal (edge g25) 18 :=
  combine_pieces g25 g11 g26 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 8 (by exact @boundg11) (by exact @boundg26) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g3 g25 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg25) (by decide) (by decide)

theorem targetg19at32 : Universal (edge g19) 32 :=
  ScoreSeed.by_scores ([g19p0, g19p1] : List (Rule (edge g19))).get 32 14 17 (by decide) targetg19at32mid

theorem case2 : Universal (edge g19) 32 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg19at32) (by decide)

def g27 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg27at34grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0]).get

theorem targetg27at34mid : PortOrder.Middle (edge g27) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g27) targetg27at34grade 34 15 19 {12}
    [(2,12,true,0), (15,12,false,0), (1,2,false,0), (16,15,true,0), (17,15,true,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (5,4,true,0), (6,4,true,0), (13,12,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g27) (edge g1) targetg27at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g28 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g29 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g29p2 : Rule (edge g29) :=
  labelled_rule g29 g23 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg23) (by exact @boundg7) (by decide) (by decide)

def g30 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg30 : Universal (edge g30) 8 :=
  LeafCertificates.relabel g30 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g29p5 : Rule (edge g29) :=
  labelled_rule g29 g3 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg3) (by exact @boundg30) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 12 :=
  by_window ([g29p2, g29p5] : List (Rule (edge g29))).get 12 0 4 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 19 :=
  combine_pieces g28 g29 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg29) (by exact @boundg5) (by decide) (by decide)

def g27p0 : Rule (edge g27) :=
  labelled_rule g27 g28 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg28) (by exact @boundg3) (by decide) (by decide)

def g31 : Edges 17 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g32 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg32 : Universal (edge g32) 10 :=
  LeafCertificates.relabel g32 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg31 : Universal (edge g31) 20 :=
  combine_pieces g31 g11 g32 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 10 (by exact @boundg11) (by exact @boundg32) (by decide) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g3 g31 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg31) (by decide) (by decide)

theorem targetg27at34 : Universal (edge g27) 34 :=
  ScoreSeed.by_scores ([g27p0, g27p1] : List (Rule (edge g27))).get 34 15 19 (by decide) targetg27at34mid

theorem case3 : Universal (edge g27) 34 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg27at34) (by decide)

def g33 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (13,12), (14,13), (15,13)]

def g34 : Edges 4 := []

def g35 : Edges 10 := [(0,1), (3,2), (4,3), (5,3), (6,1), (7,6), (8,7), (9,7)]

theorem boundg34 : Universal (edge g34) 4 :=
  LeafCertificates.relabel g34 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

def g36 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g37 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg36 : Universal (edge g36) 8 :=
  LeafCertificates.relabel g36 SingleBranchCases.c799c2a9c2039b151 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2d8d0798cef3c69) (by decide)

theorem boundg37 : Universal (edge g37) 5 :=
  LeafCertificates.relabel g37 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg35 : Universal (edge g35) 11 :=
  combine_pieces g35 g36 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g33) :=
  PortOrder.labelled g33 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g3 g34 g35 g3) (PortOrder.four_bounds g3 g34 g35 g3 (by exact @boundg3) (by exact @boundg34) (by exact @boundg35) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g34 g35 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg33at30 : Universal (edge g33) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g33))).get ([a0] : List (PortOrder.Rule (edge g33))).get 30 15 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g33) 30 :=
  LeafCertificates.relabel g33 g33 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg33at30) (by decide)

def g38 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g39 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (11,2), (11,12), (13,11), (14,13), (15,13)]

def g40 : Edges 12 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,2), (7,8), (9,7), (10,9), (11,9)]

def g41 : Edges 11 := [(2,0), (3,2), (4,3), (5,3), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g42 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

def g43 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg43 : Universal (edge g43) 6 :=
  LeafCertificates.relabel g43 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg41 : Universal (edge g41) 12 :=
  combine_pieces g41 g42 g43 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g3 g41 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg41) (by decide) (by decide)

def g44 : Edges 8 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4)]

theorem boundg44 : Universal (edge g44) 8 :=
  LeafCertificates.relabel g44 SingleBranchCases.c8e97f942233fd057 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.c682204822f707709) (by decide)

def g40p7 : Rule (edge g40) :=
  labelled_rule g40 g6 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg6) (by exact @boundg44) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 16 :=
  by_window ([g40p1, g40p7] : List (Rule (edge g40))).get 16 0 8 (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 16 :=
  combine_pieces g39 g40 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg40) (by exact @boundg34) (by decide) (by decide)

def g38p7 : Rule (edge g38) :=
  labelled_rule g38 g3 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg3) (by exact @boundg39) (by decide) (by decide)

theorem targetg38at32 : Universal (edge g38) 32 := by
  intro V _ R law room; exact single g38p7 R law (by change 32≤_; omega)

theorem case5 : Universal (edge g38) 32 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg38at32) (by decide)

def g45 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g46 : Edges 12 := [(0,1), (3,2), (4,3), (5,3), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg46 : Universal (edge g46) 13 :=
  combine_pieces g46 g4 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 5 (by exact @boundg4) (by exact @boundg37) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g45) :=
  PortOrder.labelled g45 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g3 g34 g46 g3) (PortOrder.four_bounds g3 g34 g46 g3 (by exact @boundg3) (by exact @boundg34) (by exact @boundg46) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g45.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g34 g46 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg45at34 : Universal (edge g45) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g45))).get ([a1] : List (PortOrder.Rule (edge g45))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g45) 34 :=
  LeafCertificates.relabel g45 g45 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg45at34) (by decide)

def g47 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (13,12), (13,14), (13,15)]

def g48 : Edges 10 := [(0,1), (3,2), (4,3), (5,3), (6,1), (7,6), (7,8), (7,9)]

def g49 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg49 : Universal (edge g49) 8 :=
  LeafCertificates.relabel g49 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem boundg48 : Universal (edge g48) 11 :=
  combine_pieces g48 g49 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg49) (by exact @boundg37) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests g3 g34 g48 g3) (PortOrder.four_bounds g3 g34 g48 g3 (by exact @boundg3) (by exact @boundg34) (by exact @boundg48) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g34 g48 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg47at30 : Universal (edge g47) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g47))).get ([a2] : List (PortOrder.Rule (edge g47))).get 30 15 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g47) 30 :=
  LeafCertificates.relabel g47 g47 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg47at30) (by decide)

def g50 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g51 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (11,2), (11,12), (13,11), (13,14), (13,15)]

def g52 : Edges 12 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,2), (7,8), (9,7), (9,10), (9,11)]

def g53 : Edges 11 := [(2,0), (3,2), (4,3), (5,3), (6,1), (6,7), (8,6), (8,9), (8,10)]

theorem boundg53 : Universal (edge g53) 12 :=
  combine_pieces g53 g26 g43 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg26) (by exact @boundg43) (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g3 g53 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg3) (by exact @boundg53) (by decide) (by decide)

def g52p7 : Rule (edge g52) :=
  labelled_rule g52 g23 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg23) (by exact @boundg44) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 16 :=
  by_window ([g52p1, g52p7] : List (Rule (edge g52))).get 16 0 8 (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 16 :=
  combine_pieces g51 g52 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg52) (by exact @boundg34) (by decide) (by decide)

def g50p7 : Rule (edge g50) :=
  labelled_rule g50 g3 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg3) (by exact @boundg51) (by decide) (by decide)

theorem targetg50at32 : Universal (edge g50) 32 := by
  intro V _ R law room; exact single g50p7 R law (by change 32≤_; omega)

theorem case8 : Universal (edge g50) 32 :=
  LeafCertificates.relabel g50 g50 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg50at32) (by decide)

def g54 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g55 : Edges 12 := [(0,1), (3,2), (4,3), (5,3), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg55 : Universal (edge g55) 13 :=
  combine_pieces g55 g29 g37 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 5 (by exact @boundg29) (by exact @boundg37) (by decide) (by decide)

noncomputable def a3roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g54) :=
  PortOrder.labelled g54 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g3 g34 g55 g3) (PortOrder.four_bounds g3 g34 g55 g3 (by exact @boundg3) (by exact @boundg34) (by exact @boundg55) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g34 g55 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg54at34 : Universal (edge g54) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g54))).get ([a3] : List (PortOrder.Rule (edge g54))).get 34 17 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g54) 34 :=
  LeafCertificates.relabel g54 g54 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg54at34) (by decide)

def g56 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (13,12), (14,13), (15,13)]

def roottargetg56at30 : Rooting (rev (edge g56)) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 0, 6, 7, 8, 8, 0, 11, 12, 13, 13]).get,([0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 4, 1, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg56at30 : Universal (edge g56) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g56) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg56at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case10 : Universal (edge g56) 30 :=
  LeafCertificates.relabel g56 g56 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg56at30) (by decide)

def g57 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def roottargetg57at32 : Rooting (rev (edge g57)) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 0, 6, 7, 8, 8, 0, 11, 12, 12, 14, 14]).get,([0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 4, 1, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg57at32 : Universal (edge g57) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g57) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg57at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case11 : Universal (edge g57) 32 :=
  LeafCertificates.relabel g57 g57 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg57at32) (by decide)

def g58 : Edges 18 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g59 : Edges 17 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g60 : Edges 10 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg60 : Universal (edge g60) 11 :=
  LeafCertificates.relabel g60 PortBatch.g580 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg580) (by decide)

theorem boundg59 : Universal (edge g59) 18 :=
  combine_pieces g59 g12 g60 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg12) (by exact @boundg60) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g59 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg59) (by exact @boundg3) (by decide) (by decide)

def g61 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g62 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

theorem boundg61 : Universal (edge g61) 8 :=
  LeafCertificates.relabel g61 g42 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg42) (by decide)

theorem boundg62 : Universal (edge g62) 16 :=
  LeafCertificates.relabel g62 SingleBranchCases.c39efeaa98b4e0e9f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c85c747cb9cbae0bb) (by decide)

def g58p11 : Rule (edge g58) :=
  labelled_rule g58 g61 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 16 (by exact @boundg61) (by exact @boundg62) (by decide) (by decide)

theorem targetg58at34 : Universal (edge g58) 34 :=
  by_window ([g58p0, g58p11] : List (Rule (edge g58))).get 34 8 0 (by decide) (by decide)

theorem case12 : Universal (edge g58) 34 :=
  LeafCertificates.relabel g58 g58 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg58at34) (by decide)

def g63 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (13,12), (13,14), (13,15)]

def targetg63at30grade : Fin 16 → ℕ := ([15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg63at30mid : PortOrder.Middle (edge g63) 30 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g63) targetg63at30grade 30 14 15 {0}
    [(1,0,false,0), (6,0,false,0), (11,0,false,0), (2,1,true,0), (7,6,false,0), (12,11,false,0), (3,2,true,0), (8,7,false,0), (13,12,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (14,13,true,0), (15,13,true,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g63) (edge g1) targetg63at30grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g64 : Edges 15 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7), (11,10), (12,11), (12,13), (12,14)]

def g65 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

def g66 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg65 : Universal (edge g65) 7 :=
  LeafCertificates.relabel g65 g18 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg18) (by decide)

theorem boundg66 : Universal (edge g66) 11 :=
  LeafCertificates.relabel g66 PureSites.g625 ([9, 5, 6, 7, 8, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg625) (by decide)

theorem boundg64 : Universal (edge g64) 16 :=
  combine_pieces g64 g65 g66 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    7 11 (by exact @boundg65) (by exact @boundg66) (by decide) (by decide)

def g63p0 : Rule (edge g63) :=
  labelled_rule g63 g64 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg64) (by exact @boundg3) (by decide) (by decide)

def g67 : Edges 15 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (12,11), (12,13), (12,14)]

def g68 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g69 : Edges 4 := [(0,1), (2,1), (3,1)]

def g70 : Edges 10 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6)]

def g71 : Edges 8 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6)]

def g72 : Edges 5 := [(1,0), (2,1), (3,0), (4,3)]

theorem boundg72 : Universal (edge g72) 5 :=
  LeafCertificates.relabel g72 PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

def g71p3 : Rule (edge g71) :=
  labelled_rule g71 g8 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg8) (by exact @boundg72) (by decide) (by decide)

def g73 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5)]

theorem boundg73 : Universal (edge g73) 7 :=
  LeafCertificates.relabel g73 SingleBranchCases.c9d600f894d57c86a ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.c33bb640c5a97a604) (by decide)

def g71p4 : Rule (edge g71) :=
  labelled_rule g71 g3 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg73) (by decide) (by decide)

def g74 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg74 : Universal (edge g74) 4 :=
  LeafCertificates.relabel g74 PortPilot.g29 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g71p2 : Rule (edge g71) :=
  labelled_rule g71 g6 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg6) (by exact @boundg74) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 9 :=
  by_window ([g71p3, g71p4, g71p2] : List (Rule (edge g71))).get 9 0 4 (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 10 :=
  combine_pieces g70 g71 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    9 2 (by exact @boundg71) (by exact @boundg8) (by decide) (by decide)

def g68p8 : Rule (edge g68) :=
  labelled_rule g68 g3 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg70) (by decide) (by decide)

def g75 : Edges 6 := [(1,0), (2,1), (3,2), (3,4), (3,5)]

theorem boundg75 : Universal (edge g75) 8 :=
  LeafCertificates.relabel g75 PilotChildren.g906 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

def g68p1 : Rule (edge g68) :=
  labelled_rule g68 g37 g75 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg37) (by exact @boundg75) (by decide) (by decide)

def g76 : Edges 4 := [(1,0), (1,2), (1,3)]

def g77 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg76 : Universal (edge g76) 6 :=
  LeafCertificates.relabel g76 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg77 : Universal (edge g77) 7 :=
  LeafCertificates.relabel g77 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g68p6 : Rule (edge g68) :=
  labelled_rule g68 g76 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @boundg76) (by exact @boundg77) (by decide) (by decide)

def g78 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0)]

theorem boundg78 : Universal (edge g78) 9 :=
  LeafCertificates.relabel g78 PureSites.g1385 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg1385) (by decide)

def g68p7 : Rule (edge g68) :=
  labelled_rule g68 g23 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg23) (by exact @boundg78) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 14 :=
  by_window ([g68p8, g68p1, g68p6, g68p7] : List (Rule (edge g68))).get 14 0 7 (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 6 :=
  LeafCertificates.relabel g69 g76 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg76) (by decide)

theorem boundg67 : Universal (edge g67) 17 :=
  combine_pieces g67 g68 g69 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @boundg68) (by exact @boundg69) (by decide) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g3 g67 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg3) (by exact @boundg67) (by decide) (by decide)

def g79 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (8,9), (8,10)]

def g80 : Edges 10 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6)]

def g81 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6)]

def g82 : Edges 7 := [(1,2), (3,2), (4,2), (5,0), (6,5)]

theorem boundg82 : Universal (edge g82) 7 :=
  LeafCertificates.relabel g82 NearLeaf.g26 ([1, 3, 2, 4, 5, 0, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g3 g82 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg82) (by decide) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g74 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 4 (by exact @boundg74) (by exact @boundg6) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 11 :=
  by_window ([g81p1, g81p2] : List (Rule (edge g81))).get 11 0 4 (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 11 :=
  combine_pieces g80 g81 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg81) (by exact @boundg8) (by decide) (by decide)

def g79p8 : Rule (edge g79) :=
  labelled_rule g79 g3 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg80) (by decide) (by decide)

def g83 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,3)]

theorem boundg83 : Universal (edge g83) 8 :=
  LeafCertificates.relabel g83 g49 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg49) (by decide)

def g79p6 : Rule (edge g79) :=
  labelled_rule g79 g76 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg76) (by exact @boundg83) (by decide) (by decide)

def g84 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

theorem boundg84 : Universal (edge g84) 10 :=
  LeafCertificates.relabel g84 PureSites.g137 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg137) (by decide)

def g79p7 : Rule (edge g79) :=
  labelled_rule g79 g23 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg23) (by exact @boundg84) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 16 :=
  by_window ([g79p8, g79p6, g79p7] : List (Rule (edge g79))).get 16 0 8 (by decide) (by decide)

def g63p6 : Rule (edge g63) :=
  labelled_rule g63 g37 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 16 (by exact @boundg37) (by exact @boundg79) (by decide) (by decide)

theorem targetg63at30 : Universal (edge g63) 30 :=
  ScoreSeed.by_scores ([g63p0, g63p1, g63p6] : List (Rule (edge g63))).get 30 14 15 (by decide) targetg63at30mid

theorem case13 : Universal (edge g63) 30 :=
  LeafCertificates.relabel g63 g63 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg63at30) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow13
