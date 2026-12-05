import Sumner_EqualScore
import Sumner_LeafTrials
import Sumner_NearPieces
import Sumner_PendantCorners24
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren23
import Sumner_PortCases01
import Sumner_PortCases04
import Sumner_PortCases15
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer07x02
import Sumner_ShortGapsLayer03x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow30
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (14,12), (14,15), (14,16)]

def targetg0at32grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1 : Edges 1 := []

theorem boundg1 : Universal (edge g1) 1 :=
  LeafCertificates.relabel g1 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg0at32mid : PortOrder.Middle (edge g0) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g0) targetg0at32grade 32 14 17 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (14,12,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g0) (edge g1) targetg0at32grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g2 : Edges 0 := []

def g3 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g4 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9)]

def g5 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg4 : Universal (edge g4) 15 :=
  LeafCertificates.relabel g4 SingleBranchCases.c984fbe2bdbb875da ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c49165c70851ff5e1) (by decide)

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg3 : Universal (edge g3) 18 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    15 8 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g2 g3 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

def g6 : Edges 16 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g7 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g8 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8)]

def g9 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg9 : Universal (edge g9) 6 :=
  LeafCertificates.relabel g9 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g7p4 : Rule (edge g7) :=
  labelled_rule g7 g2 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg2) (by exact @boundg9) (by decide) (by decide)

def g10 : Edges 3 := [(0,1), (0,2)]

def g11 : Edges 3 := [(0,1)]

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg11 : Universal (edge g11) 3 :=
  LeafCertificates.relabel g11 DeferredCases.g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g10 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 10 :=
  by_window ([g7p4, g7p2] : List (Rule (edge g7))).get 10 0 3 (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 11 :=
  LeafCertificates.relabel g8 NearLeaf.g145 ([0, 1, 2, 3, 8, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem boundg6 : Universal (edge g6) 18 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g6 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg6) (by exact @boundg2) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  ScoreSeed.by_scores ([g0p0, g0p1] : List (Rule (edge g0))).get 32 14 17 (by decide) targetg0at32mid

theorem case0 : Universal (edge g0) 32 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def g12 : Edges 18 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg12at34grade : Fin 18 → ℕ := ([0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg12at34mid : PortOrder.Middle (edge g12) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g12) targetg12at34grade 34 15 19 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (13,12,true,0), (15,12,false,0), (16,15,true,0), (17,15,true,0), (14,12,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g12) (edge g1) targetg12at34grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g13 : Edges 17 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g14 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g15 : Edges 4 := [(0,1)]

theorem boundg15 : Universal (edge g15) 4 :=
  LeafCertificates.relabel g15 DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g10 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg10) (by exact @boundg15) (by decide) (by decide)

def g16 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g14p5 : Rule (edge g14) :=
  labelled_rule g14 g2 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg2) (by exact @boundg16) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 12 :=
  by_window ([g14p2, g14p5] : List (Rule (edge g14))).get 12 0 4 (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 19 :=
  combine_pieces g13 g14 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg14) (by exact @boundg8) (by decide) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g13 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg13) (by exact @boundg2) (by decide) (by decide)

def g17 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g18 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg18 : Universal (edge g18) 10 :=
  LeafCertificates.relabel g18 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg17 : Universal (edge g17) 20 :=
  combine_pieces g17 g4 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    15 10 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g2 g17 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg2) (by exact @boundg17) (by decide) (by decide)

theorem targetg12at34 : Universal (edge g12) 34 :=
  ScoreSeed.by_scores ([g12p1, g12p0] : List (Rule (edge g12))).get 34 15 19 (by decide) targetg12at34mid

theorem case1 : Universal (edge g12) 34 :=
  LeafCertificates.relabel g12 g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg12at34) (by decide)

def g19 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8), (12,11), (13,12), (14,13), (15,13)]

def targetg19at30grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg19at30mid : PortOrder.Middle (edge g19) 30 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g19) targetg19at30grade 30 14 15 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,false,0), (10,8,false,0), (13,12,false,0), (14,13,false,0), (15,13,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g19) (edge g1) targetg19at30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 15 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7), (11,10), (12,11), (13,12), (14,12)]

def g21 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

def g22 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg21 : Universal (edge g21) 15 :=
  LeafCertificates.relabel g21 SingleBranchCases.c0d1c8fdaaaf87102 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c9f613cd9203b165b) (by decide)

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg20 : Universal (edge g20) 16 :=
  combine_pieces g20 g21 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 6 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g2 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg2) (by exact @boundg20) (by decide) (by decide)

def g23 : Edges 15 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (8,7), (9,7), (11,10), (12,11), (13,12), (14,12)]

def g24 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g25 : Edges 10 := [(0,5), (2,1), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7)]

theorem boundg24 : Universal (edge g24) 8 :=
  LeafCertificates.relabel g24 DeferredCases.g20 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

def g26 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g27 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 SingleBranchCases.c799c2a9c2039b151 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb2d8d0798cef3c69) (by decide)

theorem boundg27 : Universal (edge g27) 5 :=
  LeafCertificates.relabel g27 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg25 : Universal (edge g25) 11 :=
  combine_pieces g25 g26 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 16 :=
  combine_pieces g23 g24 g25 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g23 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

theorem targetg19at30 : Universal (edge g19) 30 :=
  ScoreSeed.by_scores ([g19p0, g19p1] : List (Rule (edge g19))).get 30 14 15 (by decide) targetg19at30mid

theorem case2 : Universal (edge g19) 30 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg19at30) (by decide)

def g28 : Edges 16 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8), (12,11), (13,12), (13,14), (13,15)]

def targetg28at30grade : Fin 16 → ℕ := ([0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg28at30mid : PortOrder.Middle (edge g28) 30 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g28) targetg28at30grade 30 14 15 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,false,0), (13,12,false,0), (14,13,true,0), (15,13,true,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g28) (edge g1) targetg28at30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g29 : Edges 15 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (8,7), (9,7), (11,10), (12,11), (12,13), (12,14)]

def g30 : Edges 10 := [(0,5), (2,1), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

def g31 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

theorem boundg31 : Universal (edge g31) 8 :=
  LeafCertificates.relabel g31 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem boundg30 : Universal (edge g30) 11 :=
  combine_pieces g30 g31 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg31) (by exact @boundg27) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 16 :=
  combine_pieces g29 g24 g30 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg24) (by exact @boundg30) (by decide) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g29 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g32 : Edges 15 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7), (11,10), (12,11), (12,13), (12,14)]

def g33 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg33 : Universal (edge g33) 7 :=
  LeafCertificates.relabel g33 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg32 : Universal (edge g32) 17 :=
  combine_pieces g32 g21 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 7 (by exact @boundg21) (by exact @boundg33) (by decide) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g2 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg2) (by exact @boundg32) (by decide) (by decide)

def g34 : Edges 4 := [(0,1), (0,2), (0,3)]

def g35 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,3), (5,3), (7,6), (8,7), (8,9), (8,10)]

theorem boundg34 : Universal (edge g34) 6 :=
  LeafCertificates.relabel g34 DeferredCases.g6 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g36 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,6), (7,8), (7,9)]

theorem boundg36 : Universal (edge g36) 11 :=
  LeafCertificates.relabel g36 PureSites.g625 ([9, 5, 6, 7, 8, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg625) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g2 g36 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg2) (by exact @boundg36) (by decide) (by decide)

def g37 : Edges 7 := [(0,1), (0,6), (2,1), (3,2), (4,3), (5,3)]

theorem boundg37 : Universal (edge g37) 8 :=
  LeafCertificates.relabel g37 PureSites.g1855 ([5, 0, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1855) (by decide)

def g35p7 : Rule (edge g35) :=
  labelled_rule g35 g10 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg10) (by exact @boundg37) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 16 :=
  by_window ([g35p0, g35p7] : List (Rule (edge g35))).get 16 0 8 (by decide) (by decide)

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g34 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    6 16 (by exact @boundg34) (by exact @boundg35) (by decide) (by decide)

theorem targetg28at30 : Universal (edge g28) 30 :=
  ScoreSeed.by_scores ([g28p1, g28p0, g28p2] : List (Rule (edge g28))).get 30 14 15 (by decide) targetg28at30mid

theorem case3 : Universal (edge g28) 30 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg28at30) (by decide)

def g38 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (14,13), (15,13)]

def g39 : Edges 4 := []

def g40 : Edges 11 := [(0,1), (0,4), (0,5), (0,6), (7,0), (8,7), (9,8), (10,8)]

theorem boundg39 : Universal (edge g39) 4 :=
  LeafCertificates.relabel g39 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

def g41 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,5), (7,6), (8,6)]

def g42 : Edges 2 := []

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g27 g39 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg27) (by exact @boundg39) (by decide) (by decide)

def g43 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (5,0)]

theorem boundg42 : Universal (edge g42) 2 :=
  LeafCertificates.relabel g42 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg43 : Universal (edge g43) 9 :=
  LeafCertificates.relabel g43 DeferredCases.g16 ([0, 2, 3, 4, 5, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

def g41p6 : Rule (edge g41) :=
  labelled_rule g41 g42 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

def g44 : Edges 3 := [(1,0), (2,0)]

def g45 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg44 : Universal (edge g44) 4 :=
  LeafCertificates.relabel g44 g10 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg45 : Universal (edge g45) 8 :=
  LeafCertificates.relabel g45 g24 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg24) (by decide)

def g41p5 : Rule (edge g41) :=
  labelled_rule g41 g44 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg44) (by exact @boundg45) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 13 :=
  by_window ([g41p0, g41p6, g41p5] : List (Rule (edge g41))).get 13 2 4 (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 13 :=
  combine_pieces g40 g41 g42 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 2 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

def g38p2 : Rule (edge g38) :=
  labelled_rule g38 g39 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 13 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

def g46 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0)]

def g47 : Edges 8 := [(0,1), (0,4), (0,5), (0,6), (7,0)]

theorem boundg47 : Universal (edge g47) 9 :=
  LeafCertificates.relabel g47 ShortGaps.g437 ([2, 1, 0, 6, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @ShortGaps.boundg437) (by decide)

def g46p2 : Rule (edge g46) :=
  labelled_rule g46 g39 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 9 (by exact @boundg39) (by exact @boundg47) (by decide) (by decide)

def g48 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,1)]

theorem boundg48 : Universal (edge g48) 13 :=
  LeafCertificates.relabel g48 SingleBranchCases.cee5cdd75a79d5953 ([0, 1, 8, 9, 2, 3, 4, 10, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.c00fcb6c5654e6848) (by decide)

def g46p0 : Rule (edge g46) :=
  labelled_rule g46 g1 g48 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg1) (by exact @boundg48) (by decide) (by decide)

def g49 : Edges 12 := [(0,1), (0,8), (0,9), (0,10), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (11,0)]

noncomputable def middle0grade : Fin 12 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g49) 17 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) middle0grade 17 4 8 {0}
    [(1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g1) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

theorem boundg50 : Universal (edge g50) 11 :=
  LeafCertificates.relabel g50 SingleBranchCases.ce0d6f4434fd4c1a2 ([2, 1, 3, 4, 0, 8, 9, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.cf9128c349402e635) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g1 g50 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg1) (by exact @boundg50) (by decide) (by decide)

def g51 : Edges 11 := [(0,7), (0,8), (0,9), (1,2), (1,3), (4,1), (5,1), (6,1), (10,0)]

theorem boundg51 : Universal (edge g51) 13 :=
  LeafCertificates.relabel g51 SingleBranchCases.c61865d147e01438e ([6, 1, 0, 2, 3, 4, 5, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.ccda6fa3a7854fb3b) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g51 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg51) (by exact @boundg2) (by decide) (by decide)

def g52 : Edges 3 := []

theorem boundg52 : Universal (edge g52) 3 :=
  LeafCertificates.relabel g52 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g52 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 9 (by exact @boundg52) (by exact @boundg47) (by decide) (by decide)

def g53 : Edges 11 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (10,0)]

theorem boundg53 : Universal (edge g53) 16 :=
  LeafCertificates.relabel g53 PendantCorners24.g3 ([6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PendantCorners24.boundg3) (by decide)

def g49p5 : Rule (edge g49) :=
  labelled_rule g49 g2 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg2) (by exact @boundg53) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 17 :=
  ScoreSeed.by_scores ([g49p0, g49p1, g49p2, g49p5] : List (Rule (edge g49))).get 17 4 8 (by decide) middle0

def g46p5 : Rule (edge g46) :=
  labelled_rule g46 g2 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg2) (by exact @boundg49) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 18 :=
  by_window ([g46p2, g46p0, g46p5] : List (Rule (edge g46))).get 18 0 9 (by decide) (by decide)

def g38p13 : Rule (edge g38) :=
  labelled_rule g38 g42 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @boundg42) (by exact @boundg46) (by decide) (by decide)

theorem targetg38at30 : Universal (edge g38) 30 :=
  by_window ([g38p2, g38p13] : List (Rule (edge g38))).get 30 2 13 (by decide) (by decide)

theorem case4 : Universal (edge g38) 30 :=
  LeafCertificates.relabel g38 g38 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg38at30) (by decide)

def g54 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (13,14), (13,15)]

def g55 : Edges 11 := [(0,1), (0,4), (0,5), (0,6), (7,0), (8,7), (8,9), (8,10)]

def g56 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (5,0), (6,5), (6,7), (6,8)]

theorem boundg56 : Universal (edge g56) 14 :=
  LeafCertificates.relabel g56 SingleBranchCases.c41056e094091da24 ([4, 5, 6, 7, 8, 3, 1, 0, 2]).get true (by decide) (by decide) (by exact @SingleBranchCases.c7da7725d8e1b7b69) (by decide)

theorem boundg55 : Universal (edge g55) 14 :=
  combine_pieces g55 g56 g42 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg56) (by exact @boundg42) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g39 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 14 (by exact @boundg39) (by exact @boundg55) (by decide) (by decide)

def g57 : Edges 15 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0)]

theorem boundg57 : Universal (edge g57) 18 :=
  combine_pieces g57 g46 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg46) (by exact @boundg42) (by decide) (by decide)

def g54p13 : Rule (edge g54) :=
  labelled_rule g54 g2 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg2) (by exact @boundg57) (by decide) (by decide)

theorem targetg54at30 : Universal (edge g54) 30 :=
  by_window ([g54p2, g54p13] : List (Rule (edge g54))).get 30 0 14 (by decide) (by decide)

theorem case5 : Universal (edge g54) 30 :=
  LeafCertificates.relabel g54 g54 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg54at30) (by decide)

def g58 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (14,13), (15,13)]

def g59 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg59 : Universal (edge g59) 13 :=
  LeafCertificates.relabel g59 SingleBranchCases.c26d46c90d56aa6a7 ([0, 1, 8, 2, 3, 4, 9, 10, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.c84434fb3b4808ec5) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g27 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg27) (by exact @boundg59) (by decide) (by decide)

def g60 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0)]

theorem boundg60 : Universal (edge g60) 18 :=
  LeafCertificates.relabel g60 SingleBranchCases.c90251641c63f1fff ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c04ee1d9cdd822ebc) (by decide)

def g58p13 : Rule (edge g58) :=
  labelled_rule g58 g42 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @boundg42) (by exact @boundg60) (by decide) (by decide)

theorem targetg58at30 : Universal (edge g58) 30 :=
  by_window ([g58p0, g58p13] : List (Rule (edge g58))).get 30 2 13 (by decide) (by decide)

theorem case6 : Universal (edge g58) 30 :=
  LeafCertificates.relabel g58 g58 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg58at30) (by decide)

def g61 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g62 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg62 : Universal (edge g62) 6 :=
  LeafCertificates.relabel g62 g22 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g62 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg62) (by exact @boundg59) (by decide) (by decide)

def g63 : Edges 16 := [(0,8), (0,9), (0,10), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g64 : Edges 7 := [(0,1), (2,0), (3,0), (4,0), (5,0), (6,0)]

def g65 : Edges 9 := [(0,1), (0,2), (0,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg64 : Universal (edge g64) 11 :=
  LeafCertificates.relabel g64 LeafTrials.g25 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

theorem boundg65 : Universal (edge g65) 12 :=
  LeafCertificates.relabel g65 SingleBranchCases.ced01f9c9b5c59624 ([2, 3, 4, 5, 0, 1, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c9b8a4269e72ceaf0) (by decide)

theorem boundg63 : Universal (edge g63) 19 :=
  combine_pieces g63 g64 g65 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 12 (by exact @boundg64) (by exact @boundg65) (by decide) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g63 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg63) (by exact @boundg2) (by decide) (by decide)

theorem targetg61at32 : Universal (edge g61) 32 :=
  by_window ([g61p0, g61p1] : List (Rule (edge g61))).get 32 6 0 (by decide) (by decide)

theorem case7 : Universal (edge g61) 32 :=
  LeafCertificates.relabel g61 g61 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg61at32) (by decide)

def g66 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (13,14), (13,15)]

def g67 : Edges 15 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0)]

theorem boundg67 : Universal (edge g67) 18 :=
  combine_pieces g67 g60 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg60) (by exact @boundg42) (by decide) (by decide)

def g66p13 : Rule (edge g66) :=
  labelled_rule g66 g2 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg2) (by exact @boundg67) (by decide) (by decide)

def g68 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg68 : Universal (edge g68) 6 :=
  LeafCertificates.relabel g68 g34 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg34) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g68 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg68) (by exact @boundg59) (by decide) (by decide)

theorem targetg66at30 : Universal (edge g66) 30 :=
  by_window ([g66p13, g66p0] : List (Rule (edge g66))).get 30 0 13 (by decide) (by decide)

theorem case8 : Universal (edge g66) 30 :=
  LeafCertificates.relabel g66 g66 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg66at30) (by decide)

def g69 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g70 : Edges 16 := [(0,8), (0,9), (0,10), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g71 : Edges 9 := [(0,1), (0,2), (0,3), (4,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg71 : Universal (edge g71) 12 :=
  LeafCertificates.relabel g71 SingleBranchCases.cf928ea669e1068fe ([3, 4, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.cc24390ce309d60d4) (by decide)

theorem boundg70 : Universal (edge g70) 19 :=
  combine_pieces g70 g64 g71 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 12 (by exact @boundg64) (by exact @boundg71) (by decide) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g70 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

def g72 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg72 : Universal (edge g72) 7 :=
  LeafCertificates.relabel g72 g33 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg33) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g72 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg72) (by exact @boundg59) (by decide) (by decide)

theorem targetg69at32 : Universal (edge g69) 32 :=
  by_window ([g69p1, g69p0] : List (Rule (edge g69))).get 32 7 0 (by decide) (by decide)

theorem case9 : Universal (edge g69) 32 :=
  LeafCertificates.relabel g69 g69 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg69at32) (by decide)

def g73 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (14,13), (15,13)]

def g74 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg74 : Universal (edge g74) 13 :=
  LeafCertificates.relabel g74 SingleBranchCases.c7117a70d9d2704e7 ([0, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb45e006870120d03) (by decide)

def g73p0 : Rule (edge g73) :=
  labelled_rule g73 g27 g74 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg27) (by exact @boundg74) (by decide) (by decide)

def g75 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0)]

theorem boundg75 : Universal (edge g75) 19 :=
  LeafCertificates.relabel g75 SingleBranchCases.c510a1c125df20bf2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c00a8e337f3549a12) (by decide)

def g73p13 : Rule (edge g73) :=
  labelled_rule g73 g42 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inl 1]).get
    2 19 (by exact @boundg42) (by exact @boundg75) (by decide) (by decide)

theorem targetg73at30 : Universal (edge g73) 30 :=
  by_window ([g73p0, g73p13] : List (Rule (edge g73))).get 30 2 13 (by decide) (by decide)

theorem case10 : Universal (edge g73) 30 :=
  LeafCertificates.relabel g73 g73 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg73at30) (by decide)

def g76 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g76p0 : Rule (edge g76) :=
  labelled_rule g76 g62 g74 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg62) (by exact @boundg74) (by decide) (by decide)

def g77 : Edges 16 := [(0,8), (0,9), (0,10), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g78 : Edges 7 := [(1,0), (2,0), (3,0), (4,0), (5,0), (6,0)]

theorem boundg78 : Universal (edge g78) 12 :=
  LeafCertificates.relabel g78 LeafTrials.g30 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @LeafTrials.boundg30) (by decide)

theorem boundg77 : Universal (edge g77) 19 :=
  combine_pieces g77 g78 g65 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 12 (by exact @boundg78) (by exact @boundg65) (by decide) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g77 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg77) (by exact @boundg2) (by decide) (by decide)

theorem targetg76at32 : Universal (edge g76) 32 :=
  by_window ([g76p0, g76p1] : List (Rule (edge g76))).get 32 6 0 (by decide) (by decide)

theorem case11 : Universal (edge g76) 32 :=
  LeafCertificates.relabel g76 g76 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg76at32) (by decide)

def g79 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (13,12), (13,14), (13,15)]

def g79p0 : Rule (edge g79) :=
  labelled_rule g79 g68 g74 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg68) (by exact @boundg74) (by decide) (by decide)

def g80 : Edges 15 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0)]

theorem boundg80 : Universal (edge g80) 19 :=
  combine_pieces g80 g75 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg75) (by exact @boundg42) (by decide) (by decide)

def g79p13 : Rule (edge g79) :=
  labelled_rule g79 g2 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg2) (by exact @boundg80) (by decide) (by decide)

theorem targetg79at30 : Universal (edge g79) 30 :=
  by_window ([g79p0, g79p13] : List (Rule (edge g79))).get 30 0 13 (by decide) (by decide)

theorem case12 : Universal (edge g79) 30 :=
  LeafCertificates.relabel g79 g79 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg79at30) (by decide)

def g81 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g82 : Edges 16 := [(0,8), (0,9), (0,10), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1), (11,0), (11,12), (13,11), (13,14), (13,15)]

theorem boundg82 : Universal (edge g82) 19 :=
  combine_pieces g82 g78 g71 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 12 (by exact @boundg78) (by exact @boundg71) (by decide) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g82 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg82) (by exact @boundg2) (by decide) (by decide)

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g72 g74 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg72) (by exact @boundg74) (by decide) (by decide)

theorem targetg81at32 : Universal (edge g81) 32 :=
  by_window ([g81p1, g81p0] : List (Rule (edge g81))).get 32 7 0 (by decide) (by decide)

theorem case13 : Universal (edge g81) 32 :=
  LeafCertificates.relabel g81 g81 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg81at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow30
