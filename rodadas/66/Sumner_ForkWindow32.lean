import Sumner_EqualScore
import Sumner_PendantCorners06
import Sumner_PendantCorners07
import Sumner_PilotChildren12
import Sumner_PilotChildren19
import Sumner_PortCases04
import Sumner_PortCases07
import Sumner_PortCases12
import Sumner_PortCases15
import Sumner_PortCases16
import Sumner_PortPilotPieces
import Sumner_PureSites03
import Sumner_PureSitesLayer03x05
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer09x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow32
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (13,12), (13,14), (13,15)]

def g1 : Edges 4 := [(1,0), (1,2), (1,3)]

def g2 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10)]

theorem boundg1 : Universal (edge g1) 6 :=
  LeafCertificates.relabel g1 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg2 : Universal (edge g2) 13 :=
  LeafCertificates.relabel g2 SingleBranchCases.cc19ad976470ed717 ([0, 5, 6, 7, 8, 9, 10, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.cae0b225e563c4b23) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g3 : Edges 0 := []

def g4 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7)]

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g5 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7)]

def g6 : Edges 2 := []

def g7 : Edges 4 := []

def g8 : Edges 8 := [(1,0), (2,0), (2,3), (3,4), (3,5), (3,6), (7,2)]

theorem boundg7 : Universal (edge g7) 4 :=
  LeafCertificates.relabel g7 DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

theorem boundg8 : Universal (edge g8) 10 :=
  LeafCertificates.relabel g8 PendantCorners06.g121 ([2, 3, 1, 0, 5, 6, 7, 4]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg121) (by decide)

def g5p2 : Rule (edge g5) :=
  labelled_rule g5 g7 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g9 : Edges 1 := []

theorem boundg9 : Universal (edge g9) 1 :=
  LeafCertificates.relabel g9 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

def g5p7 : Rule (edge g5) :=
  labelled_rule g5 g9 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g10 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g11 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg10 : Universal (edge g10) 8 :=
  LeafCertificates.relabel g10 DeferredCases.g20 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem boundg11 : Universal (edge g11) 9 :=
  LeafCertificates.relabel g11 PendantCorners07.g48 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

def g5p1 : Rule (edge g5) :=
  labelled_rule g5 g10 g11 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    8 9 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 19 :=
  by_window ([g5p2, g5p7, g5p1] : List (Rule (edge g5))).get 19 1 9 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 2 :=
  LeafCertificates.relabel g6 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg4 : Universal (edge g4) 19 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p13 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  by_window ([g0p7, g0p13] : List (Rule (edge g0))).get 30 0 13 (by decide) (by decide)

theorem case0 : Universal (edge g0) 30 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def g12 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (8,9), (8,10), (8,11), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g13 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (7,8), (7,9), (7,10), (11,6), (11,12), (13,11), (13,14), (13,15)]

def g14 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g15 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

def g16 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (5,6)]

theorem boundg16 : Universal (edge g16) 10 :=
  LeafCertificates.relabel g16 SingleBranchCases.c7ab5dbcb8b854047 ([2, 5, 6, 7, 8, 0, 1, 3, 4]).get true (by decide) (by decide) (by exact @SingleBranchCases.c9e1bcb3785514853) (by decide)

def g14p7 : Rule (edge g14) :=
  labelled_rule g14 g3 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg16) (by decide) (by decide)

def g17 : Edges 3 := [(0,1), (0,2)]

def g18 : Edges 6 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg17 : Universal (edge g17) 4 :=
  LeafCertificates.relabel g17 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg18 : Universal (edge g18) 7 :=
  LeafCertificates.relabel g18 DeferredCases.g37 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

def g14p5 : Rule (edge g14) :=
  labelled_rule g14 g17 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  by_window ([g14p7, g14p5] : List (Rule (edge g14))).get 14 0 7 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 9 :=
  LeafCertificates.relabel g15 DeferredCases.g16 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem boundg13 : Universal (edge g13) 19 :=
  combine_pieces g13 g14 g15 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 9 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g13 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg13) (by exact @boundg3) (by decide) (by decide)

def g19 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg19 : Universal (edge g19) 7 :=
  LeafCertificates.relabel g19 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g12p7 : Rule (edge g12) :=
  labelled_rule g12 g19 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg19) (by exact @boundg2) (by decide) (by decide)

theorem targetg12at32 : Universal (edge g12) 32 :=
  by_window ([g12p0, g12p7] : List (Rule (edge g12))).get 32 7 0 (by decide) (by decide)

theorem case1 : Universal (edge g12) 32 :=
  LeafCertificates.relabel g12 g12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg12at32) (by decide)

def g20 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (14,13), (15,13)]

def roottargetg20at30 : Rooting (rev (edge g20)) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 0, 7, 8, 8, 8, 7, 12, 13, 13]).get,([0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 2, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg20at30 : Universal (edge g20) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g20) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg20at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case2 : Universal (edge g20) 30 :=
  LeafCertificates.relabel g20 g20 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg20at30) (by decide)

def g21 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (14,12), (15,14), (16,14)]

def roottargetg21at32 : Rooting (rev (edge g21)) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 0, 7, 8, 8, 8, 7, 12, 12, 14, 14]).get,([0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 2, 3, 3, 4, 4]).get,rfl,by decide,by decide,by decide⟩

theorem targetg21at32 : Universal (edge g21) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g21) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg21at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case3 : Universal (edge g21) 32 :=
  LeafCertificates.relabel g21 g21 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg21at32) (by decide)

def g22 : Edges 18 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g23 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

def g24 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7)]

theorem boundg23 : Universal (edge g23) 8 :=
  LeafCertificates.relabel g23 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg24 : Universal (edge g24) 13 :=
  LeafCertificates.relabel g24 SingleBranchCases.c033f7108dab239b7 ([0, 5, 6, 7, 8, 9, 10, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.cbf0e37adfb4fcdb2) (by decide)

def g22p7 : Rule (edge g22) :=
  labelled_rule g22 g23 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg23) (by exact @boundg24) (by decide) (by decide)

def g25 : Edges 3 := [(1,0), (2,0)]

def g26 : Edges 14 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8)]

theorem boundg25 : Universal (edge g25) 4 :=
  LeafCertificates.relabel g25 g17 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg26 : Universal (edge g26) 20 :=
  LeafCertificates.relabel g26 SingleBranchCases.c0ad81d9c1db4ee67 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @SingleBranchCases.c228929d32efa8a9d) (by decide)

def g22p12 : Rule (edge g22) :=
  labelled_rule g22 g25 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

theorem targetg22at34 : Universal (edge g22) 34 :=
  by_window ([g22p7, g22p12] : List (Rule (edge g22))).get 34 4 13 (by decide) (by decide)

theorem case4 : Universal (edge g22) 34 :=
  LeafCertificates.relabel g22 g22 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg22at34) (by decide)

def g27 : Edges 16 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (13,12), (13,14), (13,15)]

def g27p7 : Rule (edge g27) :=
  labelled_rule g27 g1 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

def g28 : Edges 15 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7)]

def g29 : Edges 13 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7)]

def g29p7 : Rule (edge g29) :=
  labelled_rule g29 g9 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg9) (by exact @boundg24) (by decide) (by decide)

def g30 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

theorem boundg30 : Universal (edge g30) 10 :=
  LeafCertificates.relabel g30 PortBatch.g898 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g10 g30 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    8 10 (by exact @boundg10) (by exact @boundg30) (by decide) (by decide)

def g31 : Edges 8 := [(1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (7,2)]

theorem boundg31 : Universal (edge g31) 12 :=
  LeafCertificates.relabel g31 PureSites.g1104 ([0, 7, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1104) (by decide)

def g29p2 : Rule (edge g29) :=
  labelled_rule g29 g7 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 12 (by exact @boundg7) (by exact @boundg31) (by decide) (by decide)

def g32 : Edges 12 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,6)]

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g32) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g32) middle0grade 19 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,2,false,0), (11,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g32) (edge g9) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g33 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (10,6)]

def g34 : Edges 8 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,0), (7,6)]

def g35 : Edges 3 := []

theorem boundg34 : Universal (edge g34) 10 :=
  LeafCertificates.relabel g34 SingleBranchCases.c5a892628da37567a ([1, 0, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.c66b682fdcb75905e) (by decide)

theorem boundg35 : Universal (edge g35) 3 :=
  LeafCertificates.relabel g35 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

theorem boundg33 : Universal (edge g33) 11 :=
  combine_pieces g33 g34 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg34) (by exact @boundg35) (by decide) (by decide)

def g32p7 : Rule (edge g32) :=
  labelled_rule g32 g33 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg33) (by exact @boundg3) (by decide) (by decide)

def g36 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6)]

theorem boundg36 : Universal (edge g36) 12 :=
  LeafCertificates.relabel g36 SingleBranchCases.c6ab0015bd0a80c81 ([0, 5, 6, 7, 8, 9, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @SingleBranchCases.c5fd3cbe875b839ce) (by decide)

def g32p6 : Rule (edge g32) :=
  labelled_rule g32 g9 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 12 (by exact @boundg9) (by exact @boundg36) (by decide) (by decide)

def g37 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg37 : Universal (edge g37) 6 :=
  LeafCertificates.relabel g37 g1 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg1) (by decide)

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g37 g30 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @boundg37) (by exact @boundg30) (by decide) (by decide)

def g38 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6), (9,6), (10,5)]

noncomputable def middle1grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g38) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g38) middle1grade 18 8 9 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (0,5,true,0), (1,0,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (10,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g38) (edge g9) middle1grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g39 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,0), (9,5)]

def g40 : Edges 7 := [(1,0), (2,1), (3,2), (4,2), (5,0), (6,5)]

theorem boundg40 : Universal (edge g40) 8 :=
  LeafCertificates.relabel g40 SingleBranchCases.c4aaedb00071d6d67 ([1, 0, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cd5c538e2ec6f897e) (by decide)

theorem boundg39 : Universal (edge g39) 10 :=
  combine_pieces g39 g40 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6]).get
    8 3 (by exact @boundg40) (by exact @boundg35) (by decide) (by decide)

def g38p6 : Rule (edge g38) :=
  labelled_rule g38 g39 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg39) (by exact @boundg3) (by decide) (by decide)

def g41 : Edges 9 := [(1,0), (2,1), (3,2), (4,2), (6,5), (7,5), (8,5)]

theorem boundg41 : Universal (edge g41) 10 :=
  LeafCertificates.relabel g41 PilotChildren.g462 ([7, 0, 1, 2, 8, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

def g38p5 : Rule (edge g38) :=
  labelled_rule g38 g9 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg9) (by exact @boundg41) (by decide) (by decide)

def g42 : Edges 10 := [(1,0), (2,1), (3,2), (4,0), (4,5), (6,5), (7,5), (8,5), (9,4)]

noncomputable def middle2grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g42) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g42) middle2grade 15 6 7 {5}
    [(4,5,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (0,4,true,0), (1,0,false,0), (2,1,false,0), (3,2,false,0), (9,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g42) (edge g9) middle2grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg9) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g43 : Edges 8 := [(1,0), (2,1), (3,2), (5,4), (6,4), (7,4)]

theorem boundg43 : Universal (edge g43) 8 :=
  LeafCertificates.relabel g43 PortPilot.g56 ([7, 0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortPilot.boundg56) (by decide)

def g42p4 : Rule (edge g42) :=
  labelled_rule g42 g9 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg9) (by exact @boundg43) (by decide) (by decide)

def g44 : Edges 9 := [(1,0), (2,1), (3,2), (4,0), (8,4)]

def g45 : Edges 6 := [(1,0), (2,1), (3,2), (4,0), (5,4)]

theorem boundg45 : Universal (edge g45) 6 :=
  LeafCertificates.relabel g45 PilotChildren.g738 ([1, 2, 3, 5, 0, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg738) (by decide)

theorem boundg44 : Universal (edge g44) 9 :=
  combine_pieces g44 g45 g35 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    6 3 (by exact @boundg45) (by exact @boundg35) (by decide) (by decide)

def g42p5 : Rule (edge g42) :=
  labelled_rule g42 g44 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg44) (by exact @boundg3) (by decide) (by decide)

def g46 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3)]

theorem boundg46 : Universal (edge g46) 13 :=
  LeafCertificates.relabel g46 PureSites.g331 ([0, 7, 8, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg331) (by decide)

def g42p3 : Rule (edge g42) :=
  labelled_rule g42 g3 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 15 :=
  ScoreSeed.by_scores ([g42p4, g42p5, g42p3] : List (Rule (edge g42))).get 15 6 7 (by decide) middle2

def g38p3 : Rule (edge g38) :=
  labelled_rule g38 g3 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg3) (by exact @boundg42) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 18 :=
  ScoreSeed.by_scores ([g38p6, g38p5, g38p3] : List (Rule (edge g38))).get 18 8 9 (by decide) middle1

def g32p3 : Rule (edge g32) :=
  labelled_rule g32 g3 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @boundg3) (by exact @boundg38) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 19 :=
  ScoreSeed.by_scores ([g32p7, g32p6, g32p1, g32p3] : List (Rule (edge g32))).get 19 8 9 (by decide) middle0

def g29p3 : Rule (edge g29) :=
  labelled_rule g29 g3 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 19 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 20 :=
  by_window ([g29p7, g29p1, g29p2, g29p3] : List (Rule (edge g29))).get 20 0 10 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 20 :=
  combine_pieces g28 g29 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    20 2 (by exact @boundg29) (by exact @boundg6) (by decide) (by decide)

def g27p13 : Rule (edge g27) :=
  labelled_rule g27 g3 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg3) (by exact @boundg28) (by decide) (by decide)

theorem targetg27at30 : Universal (edge g27) 30 :=
  by_window ([g27p7, g27p13] : List (Rule (edge g27))).get 30 0 13 (by decide) (by decide)

theorem case5 : Universal (edge g27) 30 :=
  LeafCertificates.relabel g27 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg27at30) (by decide)

def g47 : Edges 17 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (14,12), (14,15), (14,16)]

def g48 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,7), (9,7), (10,7), (11,6), (11,12), (13,11), (13,14), (13,15)]

def g49 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g50 : Edges 9 := [(4,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg50 : Universal (edge g50) 9 :=
  LeafCertificates.relabel g50 PureSites.g2662 ([7, 4, 5, 6, 0, 8, 1, 2, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg2662) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g50 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg50) (by exact @boundg3) (by decide) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g19 g37 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg19) (by exact @boundg37) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 15 :=
  by_window ([g49p1, g49p0] : List (Rule (edge g49))).get 15 7 0 (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 19 :=
  combine_pieces g48 g49 g15 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 9 (by exact @boundg49) (by exact @boundg15) (by decide) (by decide)

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g48 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg48) (by exact @boundg3) (by decide) (by decide)

def g47p7 : Rule (edge g47) :=
  labelled_rule g47 g19 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg19) (by exact @boundg24) (by decide) (by decide)

theorem targetg47at32 : Universal (edge g47) 32 :=
  by_window ([g47p0, g47p7] : List (Rule (edge g47))).get 32 7 0 (by decide) (by decide)

theorem case6 : Universal (edge g47) 32 :=
  LeafCertificates.relabel g47 g47 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg47at32) (by decide)

def g51 : Edges 18 := [(1,0), (2,1), (3,2), (4,2), (5,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,8), (12,7), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g52 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg52 : Universal (edge g52) 8 :=
  LeafCertificates.relabel g52 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

def g51p7 : Rule (edge g51) :=
  labelled_rule g51 g52 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg52) (by exact @boundg24) (by decide) (by decide)

def g51p12 : Rule (edge g51) :=
  labelled_rule g51 g17 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg17) (by exact @boundg26) (by decide) (by decide)

theorem targetg51at34 : Universal (edge g51) 34 :=
  by_window ([g51p7, g51p12] : List (Rule (edge g51))).get 34 4 13 (by decide) (by decide)

theorem case7 : Universal (edge g51) 34 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg51at34) (by decide)

def g53 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,0), (13,12), (14,13), (15,13)]

def g54 : Edges 11 := [(0,1), (0,2), (0,3), (4,5), (4,6), (8,7), (9,8), (10,8)]

def g55 : Edges 4 := [(0,1), (0,2), (0,3)]

def g56 : Edges 7 := [(0,1), (0,2), (4,3), (5,4), (6,4)]

theorem boundg55 : Universal (edge g55) 6 :=
  LeafCertificates.relabel g55 g37 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg37) (by decide)

theorem boundg56 : Universal (edge g56) 8 :=
  LeafCertificates.relabel g56 PortBatch.g391 ([0, 5, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem boundg54 : Universal (edge g54) 12 :=
  combine_pieces g54 g55 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg55) (by exact @boundg56) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g53) :=
  PortOrder.labelled g53 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g3 g35 g54 g3) (PortOrder.four_bounds g3 g35 g54 g3 (by exact @boundg3) (by exact @boundg35) (by exact @boundg54) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g53.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g35 g54 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg53at30 : Universal (edge g53) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g53))).get ([a0] : List (PortOrder.Rule (edge g53))).get 30 15 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g53) 30 :=
  LeafCertificates.relabel g53 g53 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg53at30) (by decide)

def g57 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g58 : Edges 12 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

def g59 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (6,5), (7,5)]

def g60 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg60 : Universal (edge g60) 6 :=
  LeafCertificates.relabel g60 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg59 : Universal (edge g59) 9 :=
  combine_pieces g59 g17 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg17) (by exact @boundg60) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 13 :=
  combine_pieces g58 g55 g59 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg55) (by exact @boundg59) (by decide) (by decide)

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g57) :=
  PortOrder.labelled g57 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g3 g35 g58 g3) (PortOrder.four_bounds g3 g35 g58 g3 (by exact @boundg3) (by exact @boundg35) (by exact @boundg58) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g57.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g35 g58 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg57at32 : Universal (edge g57) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g57))).get ([a1] : List (PortOrder.Rule (edge g57))).get 32 16 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g57) 32 :=
  LeafCertificates.relabel g57 g57 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg57at32) (by decide)

def g61 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g62 : Edges 13 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g63 : Edges 9 := [(0,1), (0,2), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg63 : Universal (edge g63) 10 :=
  combine_pieces g63 g23 g17 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg23) (by exact @boundg17) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 14 :=
  combine_pieces g62 g55 g63 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg55) (by exact @boundg63) (by decide) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g61) :=
  PortOrder.labelled g61 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests g3 g35 g62 g3) (PortOrder.four_bounds g3 g35 g62 g3 (by exact @boundg3) (by exact @boundg35) (by exact @boundg62) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g61.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g35 g62 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg61at34 : Universal (edge g61) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g61))).get ([a2] : List (PortOrder.Rule (edge g61))).get 34 17 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g61) 34 :=
  LeafCertificates.relabel g61 g61 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg61at34) (by decide)

def g64 : Edges 19 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g65 : Edges 14 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g66 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g67 : Edges 7 := [(0,1), (0,2), (0,3), (4,5), (4,6)]

theorem boundg66 : Universal (edge g66) 10 :=
  LeafCertificates.relabel g66 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg67 : Universal (edge g67) 8 :=
  LeafCertificates.relabel g67 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg65 : Universal (edge g65) 15 :=
  combine_pieces g65 g66 g67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 8 (by exact @boundg66) (by exact @boundg67) (by decide) (by decide)

noncomputable def a3roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g64) :=
  PortOrder.labelled g64 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests g3 g35 g65 g3) (PortOrder.four_bounds g3 g35 g65 g3 (by exact @boundg3) (by exact @boundg35) (by exact @boundg65) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g64.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g35 g65 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg64at36 : Universal (edge g64) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g64))).get ([a3] : List (PortOrder.Rule (edge g64))).get 36 18 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g64) 36 :=
  LeafCertificates.relabel g64 g64 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg64at36) (by decide)

def g68 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,0), (13,12), (13,14), (13,15)]

theorem case12 : Universal (edge g68) 30 :=
  LeafCertificates.relabel g68 SingleBranchCases.cc902be42e07fdc9b ([2, 0, 13, 14, 15, 3, 4, 5, 6, 7, 8, 9, 1, 10, 11, 12]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c360ff1ae0804c0db) (by decide)

def g69 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g70 : Edges 12 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (9,7), (9,10), (9,11)]

def g71 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg71 : Universal (edge g71) 9 :=
  LeafCertificates.relabel g71 PureSites.g1500 ([1, 0, 2, 5, 6, 4, 3, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1500) (by decide)

theorem boundg70 : Universal (edge g70) 13 :=
  combine_pieces g70 g55 g71 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg55) (by exact @boundg71) (by decide) (by decide)

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g69) :=
  PortOrder.labelled g69 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g3 g35 g70 g3) (PortOrder.four_bounds g3 g35 g70 g3 (by exact @boundg3) (by exact @boundg35) (by exact @boundg70) (by exact @boundg3))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g69.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g35 g70 g3) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg69at32 : Universal (edge g69) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g69))).get ([a4] : List (PortOrder.Rule (edge g69))).get 32 16 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g69) 32 :=
  LeafCertificates.relabel g69 g69 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg69at32) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow32
