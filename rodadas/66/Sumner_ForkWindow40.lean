import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PilotChildren07
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases15
import Sumner_PortCases16
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow40
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def roottargetg0at34 : Rooting (edge g0) :=
  ⟨16,([1, 12, 1, 0, 3, 4, 4, 4, 0, 8, 8, 8, 15, 12, 12, 16, 16, 15]).get,([4, 3, 4, 5, 6, 7, 7, 7, 5, 6, 6, 6, 2, 3, 3, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg0at34 : Universal (edge g0) 34 := by
  intro V _ R ht size
  exact roottargetg0at34.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case0 : Universal (edge g0) 34 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg0at34) (by decide)

def g1 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (13,12), (13,14), (13,15)]

def roottargetg1at30 : Rooting (edge g1) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 4, 0, 8, 8, 8, 1, 12, 13, 13]).get,([0, 1, 2, 1, 2, 3, 3, 3, 1, 2, 2, 2, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg1at30 : Universal (edge g1) 30 := by
  intro V _ R ht size
  exact roottargetg1at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case1 : Universal (edge g1) 30 :=
  LeafCertificates.relabel g1 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg1at30) (by decide)

def g2 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def roottargetg2at32 : Rooting (edge g2) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 4, 0, 8, 8, 8, 1, 12, 12, 14, 14]).get,([0, 1, 2, 1, 2, 3, 3, 3, 1, 2, 2, 2, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg2at32 : Universal (edge g2) 32 := by
  intro V _ R ht size
  exact roottargetg2at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case2 : Universal (edge g2) 32 :=
  LeafCertificates.relabel g2 g2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg2at32) (by decide)

def g3 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def roottargetg3at34 : Rooting (edge g3) :=
  ⟨0,([0, 0, 1, 0, 3, 4, 4, 4, 0, 8, 8, 8, 1, 12, 12, 12, 15, 15]).get,([0, 1, 2, 1, 2, 3, 3, 3, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg3at34 : Universal (edge g3) 34 := by
  intro V _ R ht size
  exact roottargetg3at34.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case3 : Universal (edge g3) 34 :=
  LeafCertificates.relabel g3 g3 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg3at34) (by decide)

def g4 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def targetg4at30grade : Fin 16 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g5 : Edges 1 := []

theorem boundg5 : Universal (edge g5) 1 :=
  LeafCertificates.relabel g5 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg4at30mid : PortOrder.Middle (edge g4) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g4) targetg4at30grade 30 14 16 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g4) (edge g5) targetg4at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g6 : Edges 15 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (12,11), (13,12), (14,12)]

def g7 : Edges 0 := []

def g8 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g9 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (7,6), (8,7), (9,7)]

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 DeferredCases.g20 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

def g10 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

def g11 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg10 : Universal (edge g10) 8 :=
  LeafCertificates.relabel g10 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg11 : Universal (edge g11) 5 :=
  LeafCertificates.relabel g11 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg9 : Universal (edge g9) 11 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 5 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 16 :=
  combine_pieces g6 g8 g9 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 0 :=
  LeafCertificates.relabel g7 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g4p0 : Rule (edge g4) :=
  labelled_rule g4 g6 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g12 : Edges 15 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (12,11), (13,12), (14,12)]

def g13 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (8,7), (9,8), (10,8)]

def g14 : Edges 4 := [(1,0), (2,0), (3,0)]

def g13p0 : Rule (edge g13) :=
  labelled_rule g13 g9 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg9) (by exact @boundg7) (by decide) (by decide)

def g15 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,4)]

def g16 : Edges 3 := []

theorem boundg15 : Universal (edge g15) 8 :=
  LeafCertificates.relabel g15 SingleBranchCases.c4aaedb00071d6d67 ([1, 2, 3, 0, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cd5c538e2ec6f897e) (by decide)

theorem boundg16 : Universal (edge g16) 3 :=
  LeafCertificates.relabel g16 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g13p2 : Rule (edge g13) :=
  labelled_rule g13 g15 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 16 :=
  by_window ([g13p0, g13p2] : List (Rule (edge g13))).get 16 8 0 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 6 :=
  LeafCertificates.relabel g14 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg12 : Universal (edge g12) 17 :=
  combine_pieces g12 g13 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g4p7 : Rule (edge g4) :=
  labelled_rule g4 g7 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg7) (by exact @boundg12) (by decide) (by decide)

theorem targetg4at30 : Universal (edge g4) 30 :=
  ScoreSeed.by_scores ([g4p0, g4p7] : List (Rule (edge g4))).get 30 14 16 (by decide) targetg4at30mid

theorem case4 : Universal (edge g4) 30 :=
  LeafCertificates.relabel g4 g4 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg4at30) (by decide)

def g17 : Edges 17 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def targetg17at32grade : Fin 17 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg17at32mid : PortOrder.Middle (edge g17) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g17) targetg17at32grade 32 15 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,false,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,14,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g17) (edge g5) targetg17at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g18 : Edges 16 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (14,13), (15,13)]

def g19 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,6), (9,8), (10,8)]

def g20 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg20 : Universal (edge g20) 6 :=
  LeafCertificates.relabel g20 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg19 : Universal (edge g19) 12 :=
  combine_pieces g19 g10 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg10) (by exact @boundg20) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 17 :=
  combine_pieces g18 g8 g19 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg8) (by exact @boundg19) (by decide) (by decide)

def g17p0 : Rule (edge g17) :=
  labelled_rule g17 g18 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg18) (by exact @boundg7) (by decide) (by decide)

def g21 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g22 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g23 : Edges 10 := [(1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g24 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

def g25 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg24 : Universal (edge g24) 8 :=
  LeafCertificates.relabel g24 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg25 : Universal (edge g25) 6 :=
  LeafCertificates.relabel g25 g14 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg14) (by decide)

theorem boundg23 : Universal (edge g23) 12 :=
  combine_pieces g23 g24 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g5 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg5) (by exact @boundg23) (by decide) (by decide)

def g26 : Edges 3 := [(1,0), (2,0)]

def g27 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg27 : Universal (edge g27) 9 :=
  LeafCertificates.relabel g27 SingleBranchCases.ca65fae623a737205 ([2, 1, 4, 5, 6, 7, 0, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.ce68911e1060ea9bc) (by decide)

def g22p7 : Rule (edge g22) :=
  labelled_rule g22 g26 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

def g28 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g7 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg7) (by exact @boundg23) (by decide) (by decide)

def g29 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

theorem boundg29 : Universal (edge g29) 8 :=
  LeafCertificates.relabel g29 SingleBranchCases.c3165e793cc359389 ([1, 0, 3, 4, 5, 6, 2]).get false (by decide) (by decide) (by exact @SingleBranchCases.c60b695e6a2a53ae8) (by decide)

def g28p6 : Rule (edge g28) :=
  labelled_rule g28 g26 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg26) (by exact @boundg29) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 16 :=
  by_window ([g28p1, g28p6] : List (Rule (edge g28))).get 16 0 8 (by decide) (by decide)

def g22p6 : Rule (edge g22) :=
  labelled_rule g22 g7 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg7) (by exact @boundg28) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 18 :=
  by_window ([g22p1, g22p7, g22p6] : List (Rule (edge g22))).get 18 0 9 (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 18 :=
  combine_pieces g21 g22 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg22) (by exact @boundg14) (by decide) (by decide)

def g17p7 : Rule (edge g17) :=
  labelled_rule g17 g7 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg7) (by exact @boundg21) (by decide) (by decide)

theorem targetg17at32 : Universal (edge g17) 32 :=
  ScoreSeed.by_scores ([g17p0, g17p7] : List (Rule (edge g17))).get 32 15 17 (by decide) targetg17at32mid

theorem case5 : Universal (edge g17) 32 :=
  LeafCertificates.relabel g17 g17 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg17at32) (by decide)

def g30 : Edges 18 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g31 : Edges 2 := []

def g32 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7)]

theorem boundg31 : Universal (edge g31) 2 :=
  LeafCertificates.relabel g31 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg32 : Universal (edge g32) 13 :=
  LeafCertificates.relabel g32 PortBatch.g872 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg872) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g26 g31 g32 g7) (PortOrder.four_bounds g26 g31 g32 g7 (by exact @boundg26) (by exact @boundg31) (by exact @boundg32) (by exact @boundg7))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g26 g31 g32 g7) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g33 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g34 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg34 : Universal (edge g34) 8 :=
  LeafCertificates.relabel g34 g24 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg24) (by decide)

theorem boundg33 : Universal (edge g33) 14 :=
  combine_pieces g33 g10 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg10) (by exact @boundg34) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests g7 g14 g33 g7) (PortOrder.four_bounds g7 g14 g33 g7 (by exact @boundg7) (by exact @boundg14) (by exact @boundg33) (by exact @boundg7))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g14 g33 g7) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg30at34 : Universal (edge g30) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g30))).get ([a0, a1] : List (PortOrder.Rule (edge g30))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g30) 34 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg30at34) (by decide)

def g35 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

theorem case7 : Universal (edge g35) 30 :=
  LeafCertificates.relabel g35 SingleBranchCases.c353dd986b1952a4e ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c8d7fece22d3390b4) (by decide)

def g36 : Edges 17 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def targetg36at32grade : Fin 17 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg36at32mid : PortOrder.Middle (edge g36) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g36) targetg36at32grade 32 14 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g36) (edge g5) targetg36at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g37 : Edges 16 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g38 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,6), (8,9), (8,10)]

def g39 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg39 : Universal (edge g39) 7 :=
  LeafCertificates.relabel g39 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg38 : Universal (edge g38) 13 :=
  combine_pieces g38 g10 g39 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg10) (by exact @boundg39) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 18 :=
  combine_pieces g37 g8 g38 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg8) (by exact @boundg38) (by decide) (by decide)

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g37 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg37) (by exact @boundg7) (by decide) (by decide)

def g40 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g41 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g42 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8)]

def g43 : Edges 9 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8)]

def g44 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7)]

theorem boundg44 : Universal (edge g44) 8 :=
  LeafCertificates.relabel g44 PureSites.g413 ([2, 3, 4, 5, 6, 7, 1, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg413) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g44 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg44) (by exact @boundg7) (by decide) (by decide)

def g45 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg45 : Universal (edge g45) 5 :=
  LeafCertificates.relabel g45 PilotChildren.g277 ([0, 2, 3, 1, 4]).get true (by decide) (by decide) (by exact @PilotChildren.boundg277) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g45 g16 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg45) (by exact @boundg16) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 11 :=
  by_window ([g43p0, g43p2] : List (Rule (edge g43))).get 11 5 0 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 11 :=
  combine_pieces g42 g43 g31 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg43) (by exact @boundg31) (by decide) (by decide)

def g41p9 : Rule (edge g41) :=
  labelled_rule g41 g7 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg7) (by exact @boundg42) (by decide) (by decide)

def g46 : Edges 3 := [(0,1), (0,2)]

theorem boundg46 : Universal (edge g46) 4 :=
  LeafCertificates.relabel g46 g26 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg26) (by decide)

def g41p7 : Rule (edge g41) :=
  labelled_rule g41 g46 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg46) (by exact @boundg27) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 18 :=
  by_window ([g41p9, g41p7] : List (Rule (edge g41))).get 18 0 9 (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 18 :=
  combine_pieces g40 g41 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg41) (by exact @boundg14) (by decide) (by decide)

def g36p7 : Rule (edge g36) :=
  labelled_rule g36 g7 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg7) (by exact @boundg40) (by decide) (by decide)

theorem targetg36at32 : Universal (edge g36) 32 :=
  ScoreSeed.by_scores ([g36p0, g36p7] : List (Rule (edge g36))).get 32 14 17 (by decide) targetg36at32mid

theorem case8 : Universal (edge g36) 32 :=
  LeafCertificates.relabel g36 g36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg36at32) (by decide)

def g47 : Edges 18 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g46 g31 g32 g7) (PortOrder.four_bounds g46 g31 g32 g7 (by exact @boundg46) (by exact @boundg31) (by exact @boundg32) (by exact @boundg7))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g46 g31 g32 g7) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g48 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g49 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg49 : Universal (edge g49) 8 :=
  LeafCertificates.relabel g49 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg48 : Universal (edge g48) 14 :=
  combine_pieces g48 g10 g49 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg10) (by exact @boundg49) (by decide) (by decide)

noncomputable def a3roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g47) :=
  PortOrder.labelled g47 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests g7 g14 g48 g7) (PortOrder.four_bounds g7 g14 g48 g7 (by exact @boundg7) (by exact @boundg14) (by exact @boundg48) (by exact @boundg7))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g47.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g14 g48 g7) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg47at34 : Universal (edge g47) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g47))).get ([a2, a3] : List (PortOrder.Rule (edge g47))).get 34 17 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g47) 34 :=
  LeafCertificates.relabel g47 g47 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg47at34) (by decide)

def g50 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def roottargetg50at30 : Rooting (rev (edge g50)) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 1, 0, 7, 8, 8, 8, 0, 12, 13, 13]).get,([0, 1, 2, 3, 3, 3, 2, 1, 2, 3, 3, 3, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg50at30 : Universal (edge g50) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g50) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg50at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case10 : Universal (edge g50) 30 :=
  LeafCertificates.relabel g50 g50 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg50at30) (by decide)

def g51 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg51at32 : Rooting (rev (edge g51)) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 1, 0, 7, 8, 8, 8, 0, 12, 12, 14, 14]).get,([0, 1, 2, 3, 3, 3, 2, 1, 2, 3, 3, 3, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg51at32 : Universal (edge g51) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g51) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg51at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case11 : Universal (edge g51) 32 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg51at32) (by decide)

def g52 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g53 : Edges 12 := [(0,1), (2,1), (3,1), (4,1), (5,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g54 : Edges 6 := [(0,1), (2,1), (3,1), (4,1), (5,0)]

theorem boundg54 : Universal (edge g54) 10 :=
  LeafCertificates.relabel g54 DeferredCases.g95 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @DeferredCases.boundg95) (by decide)

theorem boundg53 : Universal (edge g53) 14 :=
  combine_pieces g53 g54 g34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg54) (by exact @boundg34) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g52) :=
  PortOrder.labelled g52 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests g7 g14 g53 g7) (PortOrder.four_bounds g7 g14 g53 g7 (by exact @boundg7) (by exact @boundg14) (by exact @boundg53) (by exact @boundg7))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g7 g14 g53 g7) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g55 : Edges 11 := [(0,1), (2,1), (3,1), (4,1), (5,0), (6,7), (8,7), (9,7), (10,7)]

theorem boundg55 : Universal (edge g55) 14 :=
  LeafCertificates.relabel g55 SingleBranchCases.c3ea16248a07e8794 ([1, 0, 8, 9, 10, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.cec5b66470580bc69) (by decide)

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g52) :=
  PortOrder.labelled g52 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 14 0) (PortOrder.four 15 16 14 0)
    (PortOrder.forests g26 g31 g55 g7) (PortOrder.four_bounds g26 g31 g55 g7 (by exact @boundg26) (by exact @boundg31) (by exact @boundg55) (by exact @boundg7))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g26 g31 g55 g7) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg52at34 : Universal (edge g52) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g52))).get ([a4, a5] : List (PortOrder.Rule (edge g52))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g52) 34 :=
  LeafCertificates.relabel g52 g52 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg52at34) (by decide)

def g56 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

theorem case13 : Universal (edge g56) 30 :=
  LeafCertificates.relabel g56 SingleBranchCases.caaa6dadfcdc068ae ([1, 2, 0, 13, 14, 15, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get true
    (by decide) (by decide) (by exact @SingleBranchCases.c9625adceb71b25ef) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow40
