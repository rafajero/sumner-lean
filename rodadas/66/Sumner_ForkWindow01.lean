import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PilotChildren20
import Sumner_PilotChildren24
import Sumner_PortCases10
import Sumner_PortPilotPieces
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x05
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow01
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def roottargetg0at30 : Rooting (edge g0) :=
  ⟨14,([12, 0, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 13, 14, 14, 13]).get,([3, 4, 5, 6, 6, 6, 6, 6, 4, 5, 5, 5, 2, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg0at30 : Universal (edge g0) 30 := by
  intro V _ R ht size
  exact roottargetg0at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g1 : Edges 17 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg1at32 : Rooting (edge g1) :=
  ⟨15,([12, 0, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 14, 12, 15, 15, 14]).get,([3, 4, 5, 6, 6, 6, 6, 6, 4, 5, 5, 5, 2, 3, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg1at32 : Universal (edge g1) 32 := by
  intro V _ R ht size
  exact roottargetg1at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case1 : Universal (edge g1) 32 :=
  LeafCertificates.relabel g1 g1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg1at32) (by decide)

def g2 : Edges 16 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def roottargetg2at30 : Rooting (edge g2) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 13, 13]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg2at30 : Universal (edge g2) 30 := by
  intro V _ R ht size
  exact roottargetg2at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case2 : Universal (edge g2) 30 :=
  LeafCertificates.relabel g2 g2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg2at30) (by decide)

def g3 : Edges 17 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def roottargetg3at32 : Rooting (edge g3) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 12, 14, 14]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg3at32 : Universal (edge g3) 32 := by
  intro V _ R ht size
  exact roottargetg3at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case3 : Universal (edge g3) 32 :=
  LeafCertificates.relabel g3 g3 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg3at32) (by decide)

def g4 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g5 : Edges 4 := []

def g6 : Edges 11 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0), (8,7), (9,8), (10,8)]

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

def g7 : Edges 10 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

def g8 : Edges 1 := []

def g9 : Edges 6 := [(0,1), (2,0), (3,2), (4,3), (5,3)]

def g10 : Edges 3 := []

theorem boundg9 : Universal (edge g9) 7 :=
  LeafCertificates.relabel g9 PortBatch.g584 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

theorem boundg10 : Universal (edge g10) 3 :=
  LeafCertificates.relabel g10 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g9 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 4 := [(1,0), (2,1), (3,1)]

def g12 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg11 : Universal (edge g11) 5 :=
  LeafCertificates.relabel g11 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg12 : Universal (edge g12) 6 :=
  LeafCertificates.relabel g12 DeferredCases.g5 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

def g7p0 : Rule (edge g7) :=
  labelled_rule g7 g11 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 3 := [(1,0), (2,0)]

def g14 : Edges 6 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  LeafCertificates.relabel g14 PilotChildren.g773 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg773) (by decide)

def g7p6 : Rule (edge g7) :=
  labelled_rule g7 g13 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 13 :=
  by_window ([g7p2, g7p0, g7p6] : List (Rule (edge g7))).get 13 4 3 (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 1 :=
  LeafCertificates.relabel g8 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem boundg6 : Universal (edge g6) 13 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g4p2 : Rule (edge g4) :=
  labelled_rule g4 g5 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 13 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g15 : Edges 12 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (9,8), (10,9), (11,9)]

def g16 : Edges 7 := [(0,1), (3,0), (4,3), (5,4), (6,4)]

theorem boundg16 : Universal (edge g16) 7 :=
  LeafCertificates.relabel g16 PureSites.g1377 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg1377) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g5 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 7 (by exact @boundg5) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 2 := []

def g18 : Edges 9 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0)]

theorem boundg17 : Universal (edge g17) 2 :=
  LeafCertificates.relabel g17 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg18 : Universal (edge g18) 13 :=
  LeafCertificates.relabel g18 SingleBranchCases.c82cacb787819a799 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c7895fb0bc624bf6e) (by decide)

def g15p9 : Rule (edge g15) :=
  labelled_rule g15 g17 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 13 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 17 :=
  by_window ([g15p2, g15p9] : List (Rule (edge g15))).get 17 2 7 (by decide) (by decide)

def g4p8 : Rule (edge g4) :=
  labelled_rule g4 g15 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg15) (by exact @boundg10) (by decide) (by decide)

theorem targetg4at30 : Universal (edge g4) 30 :=
  by_window ([g4p2, g4p8] : List (Rule (edge g4))).get 30 4 3 (by decide) (by decide)

theorem case4 : Universal (edge g4) 30 :=
  LeafCertificates.relabel g4 g4 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg4at30) (by decide)

def g19 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g20 : Edges 4 := [(1,0), (1,2), (1,3)]

def g21 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

theorem boundg20 : Universal (edge g20) 6 :=
  LeafCertificates.relabel g20 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg21 : Universal (edge g21) 13 :=
  LeafCertificates.relabel g21 SingleBranchCases.c26c2f5e644e1f587 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c5f490811c59181a9) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g20 g21 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

def g22 : Edges 12 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (9,8), (9,10), (9,11)]

def g23 : Edges 7 := [(0,1), (3,0), (4,3), (4,5), (4,6)]

def g24 : Edges 6 := [(0,1), (2,0), (3,2), (3,4), (3,5)]

theorem boundg24 : Universal (edge g24) 8 :=
  LeafCertificates.relabel g24 PilotChildren.g906 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

theorem boundg23 : Universal (edge g23) 8 :=
  combine_pieces g23 g24 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg24) (by exact @boundg8) (by decide) (by decide)

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g5 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg5) (by exact @boundg23) (by decide) (by decide)

def g25 : Edges 0 := []

def g26 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0)]

theorem boundg25 : Universal (edge g25) 0 :=
  LeafCertificates.relabel g25 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem boundg26 : Universal (edge g26) 13 :=
  combine_pieces g26 g18 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    13 2 (by exact @boundg18) (by exact @boundg17) (by decide) (by decide)

def g22p9 : Rule (edge g22) :=
  labelled_rule g22 g25 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 17 :=
  by_window ([g22p2, g22p9] : List (Rule (edge g22))).get 17 0 8 (by decide) (by decide)

def g19p8 : Rule (edge g19) :=
  labelled_rule g19 g22 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg22) (by exact @boundg10) (by decide) (by decide)

theorem targetg19at30 : Universal (edge g19) 30 :=
  by_window ([g19p0, g19p8] : List (Rule (edge g19))).get 30 6 3 (by decide) (by decide)

theorem case5 : Universal (edge g19) 30 :=
  LeafCertificates.relabel g19 g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg19at30) (by decide)

def g27 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def roottargetg27at30 : Rooting (rev (edge g27)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 13, 13]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg27at30 : Universal (edge g27) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g27) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg27at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case6 : Universal (edge g27) 30 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg27at30) (by decide)

def g28 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg28at32 : Rooting (rev (edge g28)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 12, 14, 14]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg28at32 : Universal (edge g28) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g28) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg28at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case7 : Universal (edge g28) 32 :=
  LeafCertificates.relabel g28 g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg28at32) (by decide)

def g29 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def g30 : Edges 15 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (11,0), (12,11), (12,13), (12,14)]

theorem boundg30 : Universal (edge g30) 17 :=
  combine_pieces g30 g22 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg22) (by exact @boundg10) (by decide) (by decide)

def g29p8 : Rule (edge g29) :=
  labelled_rule g29 g30 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg30) (by exact @boundg25) (by decide) (by decide)

def g31 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

theorem boundg31 : Universal (edge g31) 13 :=
  LeafCertificates.relabel g31 SingleBranchCases.c504016e2976c850d ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c33f6a052777f8ce8) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g20 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg20) (by exact @boundg31) (by decide) (by decide)

theorem targetg29at30 : Universal (edge g29) 30 :=
  by_window ([g29p8, g29p0] : List (Rule (edge g29))).get 30 6 0 (by decide) (by decide)

theorem case8 : Universal (edge g29) 30 :=
  LeafCertificates.relabel g29 g29 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg29at30) (by decide)

def g32 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g33 : Edges 16 := [(0,7), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g34 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g35 : Edges 6 := [(0,1), (2,0), (3,0), (4,0), (5,0)]

def g36 : Edges 9 := [(4,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg36 : Universal (edge g36) 9 :=
  LeafCertificates.relabel g36 PureSites.g2662 ([7, 4, 5, 6, 0, 8, 1, 2, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg2662) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g36 g25 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg36) (by exact @boundg25) (by decide) (by decide)

def g37 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

def g38 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg37 : Universal (edge g37) 7 :=
  LeafCertificates.relabel g37 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg38 : Universal (edge g38) 6 :=
  LeafCertificates.relabel g38 g20 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g37 g38 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg37) (by exact @boundg38) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 15 :=
  by_window ([g34p1, g34p0] : List (Rule (edge g34))).get 15 7 0 (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 9 :=
  LeafCertificates.relabel g35 DeferredCases.g16 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem boundg33 : Universal (edge g33) 19 :=
  combine_pieces g33 g34 g35 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 9 (by exact @boundg34) (by exact @boundg35) (by decide) (by decide)

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g33 g25 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg33) (by exact @boundg25) (by decide) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g37 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg37) (by exact @boundg31) (by decide) (by decide)

theorem targetg32at32 : Universal (edge g32) 32 :=
  by_window ([g32p1, g32p0] : List (Rule (edge g32))).get 32 7 0 (by decide) (by decide)

theorem case9 : Universal (edge g32) 32 :=
  LeafCertificates.relabel g32 g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg32at32) (by decide)

def g39 : Edges 16 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def roottargetg39at30 : Rooting (edge g39) :=
  ⟨14,([12, 0, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 13, 14, 14, 13]).get,([3, 4, 5, 6, 6, 6, 6, 6, 4, 5, 5, 5, 2, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg39at30 : Universal (edge g39) 30 := by
  intro V _ R ht size
  exact roottargetg39at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case10 : Universal (edge g39) 30 :=
  LeafCertificates.relabel g39 g39 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg39at30) (by decide)

def g40 : Edges 17 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg40at32 : Rooting (edge g40) :=
  ⟨15,([12, 0, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 14, 12, 15, 15, 14]).get,([3, 4, 5, 6, 6, 6, 6, 6, 4, 5, 5, 5, 2, 3, 1, 0, 2]).get,rfl,by decide,by decide,by decide⟩

theorem targetg40at32 : Universal (edge g40) 32 := by
  intro V _ R ht size
  exact roottargetg40at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case11 : Universal (edge g40) 32 :=
  LeafCertificates.relabel g40 g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg40at32) (by decide)

def g41 : Edges 16 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def roottargetg41at30 : Rooting (edge g41) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 13, 13]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg41at30 : Universal (edge g41) 30 := by
  intro V _ R ht size
  exact roottargetg41at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case12 : Universal (edge g41) 30 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg41at30) (by decide)

def g42 : Edges 17 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def roottargetg42at32 : Rooting (edge g42) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 12, 14, 14]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg42at32 : Universal (edge g42) 32 := by
  intro V _ R ht size
  exact roottargetg42at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case13 : Universal (edge g42) 32 :=
  LeafCertificates.relabel g42 g42 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg42at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow01
