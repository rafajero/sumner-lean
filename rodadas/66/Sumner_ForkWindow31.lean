import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PortCases04
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x04
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow31
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13), (15,13)]

def roottargetg0at30 : Rooting (edge g0) :=
  ⟨14,([7, 0, 1, 2, 2, 2, 2, 12, 7, 8, 8, 8, 13, 14, 14, 13]).get,([4, 5, 6, 7, 7, 7, 7, 3, 4, 5, 5, 5, 2, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg0at30 : Universal (edge g0) 30 := by
  intro V _ R ht size
  exact roottargetg0at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g1 : Edges 16 := [(0,1), (0,7), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14), (13,15)]

def roottargetg1at30 : Rooting (edge g1) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 0, 7, 8, 8, 8, 7, 12, 13, 13]).get,([0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg1at30 : Universal (edge g1) 30 := by
  intro V _ R ht size
  exact roottargetg1at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case1 : Universal (edge g1) 30 :=
  LeafCertificates.relabel g1 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg1at30) (by decide)

def g2 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13), (15,13)]

def g3 : Edges 4 := [(1,0), (2,1), (3,1)]

def g4 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

theorem boundg3 : Universal (edge g3) 5 :=
  LeafCertificates.relabel g3 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg4 : Universal (edge g4) 13 :=
  LeafCertificates.relabel g4 SingleBranchCases.c052d6f4e540d081b ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.ce16744db55a06610) (by decide)

def g2p7 : Rule (edge g2) :=
  labelled_rule g2 g3 g4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g5 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (8,7), (9,8), (10,9), (11,9)]

def g6 : Edges 3 := []

theorem boundg5 : Universal (edge g5) 16 :=
  LeafCertificates.relabel g5 SingleBranchCases.c6913c19c9a9957fa ([0, 6, 7, 11, 8, 9, 10, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.c2db9d6dbcc0af4bc) (by decide)

theorem boundg6 : Universal (edge g6) 3 :=
  LeafCertificates.relabel g6 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g2p8 : Rule (edge g2) :=
  labelled_rule g2 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem targetg2at30 : Universal (edge g2) 30 :=
  by_window ([g2p7, g2p8] : List (Rule (edge g2))).get 30 5 3 (by decide) (by decide)

theorem case2 : Universal (edge g2) 30 :=
  LeafCertificates.relabel g2 g2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg2at30) (by decide)

def g7 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14), (13,15)]

def g8 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

def g7p7 : Rule (edge g7) :=
  labelled_rule g7 g8 g4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

def g9 : Edges 12 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (8,7), (9,8), (9,10), (9,11)]

theorem boundg9 : Universal (edge g9) 16 :=
  LeafCertificates.relabel g9 SingleBranchCases.ccbbd32d2a5d90fcf ([0, 6, 7, 11, 8, 9, 10, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.c8a88f5428e751195) (by decide)

def g7p8 : Rule (edge g7) :=
  labelled_rule g7 g9 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg9) (by exact @boundg6) (by decide) (by decide)

theorem targetg7at30 : Universal (edge g7) 30 :=
  by_window ([g7p7, g7p8] : List (Rule (edge g7))).get 30 6 3 (by decide) (by decide)

theorem case3 : Universal (edge g7) 30 :=
  LeafCertificates.relabel g7 g7 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg7at30) (by decide)

def g10 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (14,13), (15,13)]

def roottargetg10at30 : Rooting (rev (edge g10)) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 0, 7, 8, 8, 8, 7, 12, 13, 13]).get,([0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg10at30 : Universal (edge g10) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g10) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg10at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case4 : Universal (edge g10) 30 :=
  LeafCertificates.relabel g10 g10 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg10at30) (by decide)

def g11 : Edges 17 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (14,12), (15,14), (16,14)]

def roottargetg11at32 : Rooting (rev (edge g11)) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 0, 7, 8, 8, 8, 7, 12, 12, 14, 14]).get,([0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg11at32 : Universal (edge g11) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g11) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg11at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case5 : Universal (edge g11) 32 :=
  LeafCertificates.relabel g11 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg11at32) (by decide)

def g12 : Edges 16 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (13,14), (13,15)]

def g13 : Edges 15 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (11,7), (12,11), (12,13), (12,14)]

def g14 : Edges 0 := []

theorem boundg13 : Universal (edge g13) 16 :=
  combine_pieces g13 g9 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg9) (by exact @boundg6) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 0 :=
  LeafCertificates.relabel g14 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g12p8 : Rule (edge g12) :=
  labelled_rule g12 g13 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g15 : Edges 11 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg15 : Universal (edge g15) 13 :=
  LeafCertificates.relabel g15 SingleBranchCases.cdb9cc232a856da6e ([0, 5, 6, 10, 7, 8, 9, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb43e51dcf9c85564) (by decide)

def g12p7 : Rule (edge g12) :=
  labelled_rule g12 g8 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg8) (by exact @boundg15) (by decide) (by decide)

theorem targetg12at30 : Universal (edge g12) 30 :=
  by_window ([g12p8, g12p7] : List (Rule (edge g12))).get 30 6 0 (by decide) (by decide)

theorem case6 : Universal (edge g12) 30 :=
  LeafCertificates.relabel g12 g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg12at30) (by decide)

def g16 : Edges 17 := [(1,0), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g17 : Edges 13 := [(1,0), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3), (8,9), (10,8), (10,11), (10,12)]

def g18 : Edges 12 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2), (7,8), (9,7), (9,10), (9,11)]

def g19 : Edges 1 := []

def g20 : Edges 11 := [(1,0), (2,0), (6,2), (6,7), (8,6), (8,9), (8,10)]

def g21 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (5,6), (5,7)]

def g22 : Edges 7 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg22 : Universal (edge g22) 7 :=
  LeafCertificates.relabel g22 SingleBranchCases.c2f47caf7cc521968 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7510264fea5dbd70) (by decide)

def g21p5 : Rule (edge g21) :=
  labelled_rule g21 g14 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg14) (by exact @boundg22) (by decide) (by decide)

def g23 : Edges 3 := [(0,1), (0,2)]

def g24 : Edges 4 := [(1,0), (2,0)]

theorem boundg23 : Universal (edge g23) 4 :=
  LeafCertificates.relabel g23 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg24 : Universal (edge g24) 4 :=
  LeafCertificates.relabel g24 DeferredCases.g56 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def g21p3 : Rule (edge g21) :=
  labelled_rule g21 g23 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 11 :=
  by_window ([g21p5, g21p3] : List (Rule (edge g21))).get 11 0 4 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 11 :=
  combine_pieces g20 g21 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg21) (by exact @boundg6) (by decide) (by decide)

def g18p3 : Rule (edge g18) :=
  labelled_rule g18 g20 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg20) (by exact @boundg14) (by decide) (by decide)

def g25 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

def g26 : Edges 6 := [(1,0), (3,2), (4,2), (5,2)]

theorem boundg25 : Universal (edge g25) 7 :=
  LeafCertificates.relabel g25 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg26 : Universal (edge g26) 6 :=
  LeafCertificates.relabel g26 NearLeaf.g44 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

def g18p2 : Rule (edge g18) :=
  labelled_rule g18 g25 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 17 :=
  by_window ([g18p3, g18p2] : List (Rule (edge g18))).get 17 7 0 (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 1 :=
  LeafCertificates.relabel g19 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem boundg17 : Universal (edge g17) 17 :=
  combine_pieces g17 g18 g19 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g6 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 17 (by exact @boundg6) (by exact @boundg17) (by decide) (by decide)

def g16p7 : Rule (edge g16) :=
  labelled_rule g16 g25 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg25) (by exact @boundg15) (by decide) (by decide)

theorem targetg16at32 : Universal (edge g16) 32 :=
  by_window ([g16p2, g16p7] : List (Rule (edge g16))).get 32 3 13 (by decide) (by decide)

theorem case7 : Universal (edge g16) 32 :=
  LeafCertificates.relabel g16 g16 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg16at32) (by decide)

def g27 : Edges 16 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13), (15,13)]

def roottargetg27at30 : Rooting (edge g27) :=
  ⟨14,([7, 0, 1, 2, 2, 2, 2, 12, 7, 8, 8, 8, 13, 14, 14, 13]).get,([4, 5, 6, 7, 7, 7, 7, 3, 4, 5, 5, 5, 2, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg27at30 : Universal (edge g27) 30 := by
  intro V _ R ht size
  exact roottargetg27at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case8 : Universal (edge g27) 30 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg27at30) (by decide)

def g28 : Edges 17 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def roottargetg28at32 : Rooting (edge g28) :=
  ⟨15,([7, 0, 1, 2, 2, 2, 2, 12, 7, 8, 8, 8, 14, 12, 15, 15, 14]).get,([4, 5, 6, 7, 7, 7, 7, 3, 4, 5, 5, 5, 2, 3, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg28at32 : Universal (edge g28) 32 := by
  intro V _ R ht size
  exact roottargetg28at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case9 : Universal (edge g28) 32 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg28at32) (by decide)

def g29 : Edges 16 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14), (13,15)]

def roottargetg29at30 : Rooting (edge g29) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 0, 7, 8, 8, 8, 7, 12, 13, 13]).get,([0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg29at30 : Universal (edge g29) 30 := by
  intro V _ R ht size
  exact roottargetg29at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case10 : Universal (edge g29) 30 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg29at30) (by decide)

def g30 : Edges 17 := [(0,1), (0,7), (1,2), (2,3), (2,4), (2,5), (2,6), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (14,15), (14,16)]

def roottargetg30at32 : Rooting (edge g30) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 0, 7, 8, 8, 8, 7, 12, 12, 14, 14]).get,([0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg30at32 : Universal (edge g30) 32 := by
  intro V _ R ht size
  exact roottargetg30at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case11 : Universal (edge g30) 32 :=
  LeafCertificates.relabel g30 g30 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg30at32) (by decide)

def g31 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (14,13), (15,13)]

def g32 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

theorem boundg32 : Universal (edge g32) 13 :=
  LeafCertificates.relabel g32 SingleBranchCases.cc19ad976470ed717 ([0, 5, 6, 7, 8, 9, 10, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.cae0b225e563c4b23) (by decide)

def g31p7 : Rule (edge g31) :=
  labelled_rule g31 g3 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

def g33 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (8,7), (9,8), (10,9), (11,9)]

theorem boundg33 : Universal (edge g33) 17 :=
  LeafCertificates.relabel g33 SingleBranchCases.caf1eff80f7cefc7c ([0, 6, 7, 8, 9, 10, 11, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.c693499efd46f5699) (by decide)

def g31p8 : Rule (edge g31) :=
  labelled_rule g31 g33 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg33) (by exact @boundg6) (by decide) (by decide)

theorem targetg31at30 : Universal (edge g31) 30 :=
  by_window ([g31p7, g31p8] : List (Rule (edge g31))).get 30 5 3 (by decide) (by decide)

theorem case12 : Universal (edge g31) 30 :=
  LeafCertificates.relabel g31 g31 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg31at30) (by decide)

def g34 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g35 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (7,8), (7,9), (7,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g36 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g37 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

def g38 : Edges 3 := [(1,0), (2,0)]

def g39 : Edges 6 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg38 : Universal (edge g38) 4 :=
  LeafCertificates.relabel g38 g23 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg23) (by decide)

theorem boundg39 : Universal (edge g39) 7 :=
  LeafCertificates.relabel g39 DeferredCases.g37 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

def g36p5 : Rule (edge g36) :=
  labelled_rule g36 g38 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg38) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 2 := []

def g41 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6)]

theorem boundg40 : Universal (edge g40) 2 :=
  LeafCertificates.relabel g40 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg41 : Universal (edge g41) 10 :=
  LeafCertificates.relabel g41 PureSites.g1860 ([2, 3, 4, 5, 6, 1, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg1860) (by decide)

def g36p7 : Rule (edge g36) :=
  labelled_rule g36 g40 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg40) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (8,7)]

def g43 : Edges 5 := [(1,0), (1,2), (3,1), (4,3)]

theorem boundg43 : Universal (edge g43) 6 :=
  LeafCertificates.relabel g43 PortBatch.g245 ([2, 1, 3, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

def g42p1 : Rule (edge g42) :=
  labelled_rule g42 g43 g6 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg43) (by exact @boundg6) (by decide) (by decide)

def g44 : Edges 2 := [(1,0)]

theorem boundg44 : Universal (edge g44) 2 :=
  LeafCertificates.relabel g44 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g42p5 : Rule (edge g42) :=
  labelled_rule g42 g44 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 7 (by exact @boundg44) (by exact @boundg39) (by decide) (by decide)

def g45 : Edges 4 := [(0,1), (2,0), (3,2)]

def g46 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg45 : Universal (edge g45) 4 :=
  LeafCertificates.relabel g45 PortPilot.g12 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem boundg46 : Universal (edge g46) 6 :=
  LeafCertificates.relabel g46 g8 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g45 g46 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg45) (by exact @boundg46) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 12 :=
  by_window ([g42p1, g42p5, g42p0] : List (Rule (edge g42))).get 12 2 3 (by decide) (by decide)

def g36p8 : Rule (edge g36) :=
  labelled_rule g36 g14 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg14) (by exact @boundg42) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 14 :=
  by_window ([g36p5, g36p7, g36p8] : List (Rule (edge g36))).get 14 0 7 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 9 :=
  LeafCertificates.relabel g37 DeferredCases.g16 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem boundg35 : Universal (edge g35) 19 :=
  combine_pieces g35 g36 g37 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 9 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g35 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg35) (by exact @boundg14) (by decide) (by decide)

def g47 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg47 : Universal (edge g47) 6 :=
  LeafCertificates.relabel g47 g43 ([3, 4, 1, 0, 2]).get true (by decide) (by decide) (by exact @boundg43) (by decide)

def g34p7 : Rule (edge g34) :=
  labelled_rule g34 g47 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg47) (by exact @boundg32) (by decide) (by decide)

theorem targetg34at32 : Universal (edge g34) 32 :=
  by_window ([g34p0, g34p7] : List (Rule (edge g34))).get 32 6 0 (by decide) (by decide)

theorem case13 : Universal (edge g34) 32 :=
  LeafCertificates.relabel g34 g34 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg34at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow31
