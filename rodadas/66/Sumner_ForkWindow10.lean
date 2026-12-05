import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PilotChildren07
import Sumner_PilotChildren12
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases06
import Sumner_PortCases07
import Sumner_PortCases11
import Sumner_PortCases15
import Sumner_PureSites02
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer05x01
import Sumner_ShortGapsLayer04x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow10
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 0 := []

def g2 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g3 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g4 : Edges 3 := []

def g5 : Edges 3 := [(1,0), (2,0)]

def g6 : Edges 10 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg6 : Universal (edge g6) 10 :=
  LeafCertificates.relabel g6 PureSites.g962 ([0, 1, 2, 3, 4, 5, 6, 9, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg962) (by decide)

def g3p8 : Rule (edge g3) :=
  labelled_rule g3 g5 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 1 := []

def g8 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg7 : Universal (edge g7) 1 :=
  LeafCertificates.relabel g7 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

def g9 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g10 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg10 : Universal (edge g10) 7 :=
  LeafCertificates.relabel g10 DeferredCases.g41 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @DeferredCases.boundg41) (by decide)

def g9p5 : Rule (edge g9) :=
  labelled_rule g9 g5 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg5) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g12 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg12 : Universal (edge g12) 6 :=
  LeafCertificates.relabel g12 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g11p4 : Rule (edge g11) :=
  labelled_rule g11 g5 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg5) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 2 := []

def g14 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg13 : Universal (edge g13) 2 :=
  LeafCertificates.relabel g13 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg14 : Universal (edge g14) 10 :=
  LeafCertificates.relabel g14 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

def g11p1 : Rule (edge g11) :=
  labelled_rule g11 g13 g14 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g15 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g16 : Edges 2 := [(1,0)]

theorem boundg16 : Universal (edge g16) 2 :=
  LeafCertificates.relabel g16 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

def g15p4 : Rule (edge g15) :=
  labelled_rule g15 g16 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg16) (by exact @boundg12) (by decide) (by decide)

def g17 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g18 : Edges 5 := [(1,0), (2,1)]

theorem boundg18 : Universal (edge g18) 5 :=
  LeafCertificates.relabel g18 PortBatch.g393 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g17p3 : Rule (edge g17) :=
  labelled_rule g17 g16 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg16) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg19 : Universal (edge g19) 8 :=
  LeafCertificates.relabel g19 PortBatch.g119 ([2, 1, 3, 4, 0, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g7 g19 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg7) (by exact @boundg19) (by decide) (by decide)

def g20 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg20 : Universal (edge g20) 9 :=
  LeafCertificates.relabel g20 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g17p7 : Rule (edge g17) :=
  labelled_rule g17 g1 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg1) (by exact @boundg20) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 10 :=
  by_window ([g17p3, g17p1, g17p7] : List (Rule (edge g17))).get 10 0 5 (by decide) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g1 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg17) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  by_window ([g15p4, g15p2] : List (Rule (edge g15))).get 12 0 6 (by decide) (by decide)

def g11p8 : Rule (edge g11) :=
  labelled_rule g11 g1 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg15) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 14 :=
  by_window ([g11p4, g11p1, g11p8] : List (Rule (edge g11))).get 14 0 6 (by decide) (by decide)

def g9p2 : Rule (edge g9) :=
  labelled_rule g9 g1 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg11) (by decide) (by decide)

def g21 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg21 : Universal (edge g21) 12 :=
  LeafCertificates.relabel g21 SingleBranchCases.cd6549060a0192647 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca31f54ecd36a256c) (by decide)

def g9p8 : Rule (edge g9) :=
  labelled_rule g9 g13 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg13) (by exact @boundg21) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 16 :=
  by_window ([g9p5, g9p2, g9p8] : List (Rule (edge g9))).get 16 0 7 (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 16 :=
  combine_pieces g8 g9 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg9) (by exact @boundg7) (by decide) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g7 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 16 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g22 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g23 : Edges 9 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0)]

theorem boundg23 : Universal (edge g23) 9 :=
  LeafCertificates.relabel g23 PureSites.g959 ([0, 1, 2, 3, 4, 5, 8, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg959) (by decide)

def g22p7 : Rule (edge g22) :=
  labelled_rule g22 g5 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg5) (by exact @boundg23) (by decide) (by decide)

def g24 : Edges 11 := [(1,0), (2,1), (3,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

theorem boundg24 : Universal (edge g24) 14 :=
  combine_pieces g24 g11 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg11) (by exact @boundg7) (by decide) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g7 g24 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 14 (by exact @boundg7) (by exact @boundg24) (by decide) (by decide)

def g25 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (5,0), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g26 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (5,0)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PortBatch.g428 ([0, 1, 2, 3, 4, 7, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg428) (by decide)

def g25p6 : Rule (edge g25) :=
  labelled_rule g25 g5 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg5) (by exact @boundg26) (by decide) (by decide)

def g27 : Edges 10 := [(1,0), (2,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g28 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g28p3 : Rule (edge g28) :=
  labelled_rule g28 g5 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg18) (by decide) (by decide)

def g29 : Edges 6 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

theorem boundg29 : Universal (edge g29) 9 :=
  LeafCertificates.relabel g29 PureSites.g726 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg726) (by decide)

def g28p6 : Rule (edge g28) :=
  labelled_rule g28 g13 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg13) (by exact @boundg29) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 13 :=
  by_window ([g28p3, g28p6] : List (Rule (edge g28))).get 13 2 5 (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 13 :=
  combine_pieces g27 g28 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg28) (by exact @boundg7) (by decide) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g7 g27 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @boundg7) (by exact @boundg27) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 17 :=
  by_window ([g25p6, g25p0] : List (Rule (edge g25))).get 17 1 8 (by decide) (by decide)

def g22p3 : Rule (edge g22) :=
  labelled_rule g22 g1 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg25) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 18 :=
  by_window ([g22p7, g22p0, g22p3] : List (Rule (edge g22))).get 18 0 9 (by decide) (by decide)

def g3p3 : Rule (edge g3) :=
  labelled_rule g3 g1 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg1) (by exact @boundg22) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 20 :=
  by_window ([g3p8, g3p0, g3p3] : List (Rule (edge g3))).get 20 0 10 (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 3 :=
  LeafCertificates.relabel g4 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

theorem boundg2 : Universal (edge g2) 20 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g30 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0)]

theorem boundg30 : Universal (edge g30) 13 :=
  LeafCertificates.relabel g30 SingleBranchCases.cae77c5f32ce736ce ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @SingleBranchCases.c269ef270b9f2d1d3) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g5 g13 g30 g1) (PortOrder.four_bounds g5 g13 g30 g1 (by exact @boundg5) (by exact @boundg13) (by exact @boundg30) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g5 g13 g30 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg0at34 : Universal (edge g0) 34 :=
  PortOrder.by_crossing ([g0p7] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 34 17 (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 34 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg0at34) (by decide)

def g31 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (13,12), (13,14), (13,15)]

def targetg31at30grade : Fin 16 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg31at30mid : PortOrder.Middle (edge g31) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) targetg31at30grade 30 13 16 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (0,1,false,0), (12,1,false,0), (6,0,true,0), (13,12,false,0), (7,6,false,0), (14,13,true,0), (15,13,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g7) targetg31at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g32 : Edges 15 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (12,11), (12,13), (12,14)]

def g33 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0)]

def g34 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (5,6), (5,7)]

theorem boundg33 : Universal (edge g33) 11 :=
  LeafCertificates.relabel g33 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg34 : Universal (edge g34) 10 :=
  LeafCertificates.relabel g34 PureSites.g1989 ([5, 4, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem boundg32 : Universal (edge g32) 17 :=
  combine_pieces g32 g33 g34 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    11 10 (by exact @boundg33) (by exact @boundg34) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g32 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg32) (by exact @boundg1) (by decide) (by decide)

def g35 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12), (11,13)]

def g36 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (6,7), (6,8)]

def g37 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg36 : Universal (edge g36) 14 :=
  LeafCertificates.relabel g36 SingleBranchCases.c9f92b8c721cb06d1 ([1, 2, 3, 4, 5, 0, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.c68135df548ab6eb0) (by decide)

theorem boundg37 : Universal (edge g37) 8 :=
  LeafCertificates.relabel g37 DeferredCases.g20 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem boundg35 : Universal (edge g35) 17 :=
  combine_pieces g35 g36 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g7 g35 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 17 (by exact @boundg7) (by exact @boundg35) (by decide) (by decide)

def g38 : Edges 15 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (12,11), (12,13), (12,14)]

def g39 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (9,8), (9,10), (9,11)]

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g39) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g39) middle0grade 19 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (0,1,false,0), (8,1,false,0), (6,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (4,2,false,0), (5,2,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g39) (edge g7) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g40 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,0), (8,7), (8,9), (8,10)]

def g41 : Edges 4 := [(1,0), (2,0), (3,0)]

def g42 : Edges 7 := [(0,1), (2,0), (4,3), (4,5), (4,6)]

theorem boundg41 : Universal (edge g41) 6 :=
  LeafCertificates.relabel g41 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg42 : Universal (edge g42) 7 :=
  LeafCertificates.relabel g42 NearLeaf.g26 ([0, 6, 1, 3, 2, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

theorem boundg40 : Universal (edge g40) 11 :=
  combine_pieces g40 g41 g42 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

def g39p1 : Rule (edge g39) :=
  labelled_rule g39 g40 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg40) (by exact @boundg1) (by decide) (by decide)

def g43 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1)]

def g44 : Edges 9 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1)]

theorem boundg44 : Universal (edge g44) 11 :=
  LeafCertificates.relabel g44 SingleBranchCases.c63ab3e7fed651959 ([1, 2, 3, 4, 5, 6, 7, 8, 0]).get false (by decide) (by decide) (by exact @SingleBranchCases.c011d042ad0cedf24) (by decide)

theorem boundg43 : Universal (edge g43) 11 :=
  combine_pieces g43 g44 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg44) (by exact @boundg13) (by decide) (by decide)

def g39p9 : Rule (edge g39) :=
  labelled_rule g39 g1 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg43) (by decide) (by decide)

def g45 : Edges 3 := [(0,1), (0,2)]

def g46 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

theorem boundg45 : Universal (edge g45) 4 :=
  LeafCertificates.relabel g45 g5 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg46 : Universal (edge g46) 10 :=
  LeafCertificates.relabel g46 PortBatch.g375 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

def g39p8 : Rule (edge g39) :=
  labelled_rule g39 g45 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg45) (by exact @boundg46) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 19 :=
  ScoreSeed.by_scores ([g39p1, g39p9, g39p8] : List (Rule (edge g39))).get 19 8 9 (by decide) middle0

theorem boundg38 : Universal (edge g38) 19 :=
  combine_pieces g38 g39 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 3 (by exact @boundg39) (by exact @boundg4) (by decide) (by decide)

def g31p7 : Rule (edge g31) :=
  labelled_rule g31 g1 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg1) (by exact @boundg38) (by decide) (by decide)

theorem targetg31at30 : Universal (edge g31) 30 :=
  ScoreSeed.by_scores ([g31p1, g31p0, g31p7] : List (Rule (edge g31))).get 30 13 16 (by decide) targetg31at30mid

theorem case1 : Universal (edge g31) 30 :=
  LeafCertificates.relabel g31 g31 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg31at30) (by decide)

def g47 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (14,12), (14,15), (14,16)]

def targetg47at32grade : Fin 17 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg47at32mid : PortOrder.Middle (edge g47) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g47) targetg47at32grade 32 14 17 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (12,1,false,0), (6,0,true,0), (14,12,false,0), (7,6,false,0), (15,14,true,0), (16,14,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,12,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g47) (edge g7) targetg47at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g48 : Edges 16 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,12), (13,11), (13,14), (13,15)]

def g49 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg49 : Universal (edge g49) 11 :=
  LeafCertificates.relabel g49 PureSites.g1363 ([6, 5, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem boundg48 : Universal (edge g48) 18 :=
  combine_pieces g48 g33 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 11 (by exact @boundg33) (by exact @boundg49) (by decide) (by decide)

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g48 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg48) (by exact @boundg1) (by decide) (by decide)

def g50 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (12,13), (12,14)]

def g51 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g52 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg52 : Universal (edge g52) 10 :=
  LeafCertificates.relabel g52 SingleBranchCases.c81d5432ff34a94c6 ([2, 3, 4, 5, 6, 1, 0, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.ca4980fadb163d9d1) (by decide)

def g51p7 : Rule (edge g51) :=
  labelled_rule g51 g1 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg1) (by exact @boundg52) (by decide) (by decide)

def g53 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg53 : Universal (edge g53) 7 :=
  LeafCertificates.relabel g53 DeferredCases.g37 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

def g51p5 : Rule (edge g51) :=
  labelled_rule g51 g45 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg45) (by exact @boundg53) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 14 :=
  by_window ([g51p7, g51p5] : List (Rule (edge g51))).get 14 0 7 (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 18 :=
  combine_pieces g50 g51 g37 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 8 (by exact @boundg51) (by exact @boundg37) (by decide) (by decide)

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g7 g50 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @boundg7) (by exact @boundg50) (by decide) (by decide)

def g54 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g55 : Edges 13 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9), (10,8), (10,11), (10,12)]

def g56 : Edges 9 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

theorem boundg56 : Universal (edge g56) 10 :=
  LeafCertificates.relabel g56 PureSites.g1015 ([0, 1, 2, 3, 4, 5, 6, 8, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg1015) (by decide)

def g55p8 : Rule (edge g55) :=
  labelled_rule g55 g45 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg45) (by exact @boundg56) (by decide) (by decide)

def g57 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9)]

def g58 : Edges 10 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9)]

theorem boundg58 : Universal (edge g58) 15 :=
  LeafCertificates.relabel g58 SingleBranchCases.cb425748fb4890963 ([0, 1, 3, 4, 5, 6, 7, 8, 2, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.c0079b7bd686a78cb) (by decide)

theorem boundg57 : Universal (edge g57) 15 :=
  combine_pieces g57 g58 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    15 2 (by exact @boundg58) (by exact @boundg13) (by decide) (by decide)

def g55p10 : Rule (edge g55) :=
  labelled_rule g55 g1 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg1) (by exact @boundg57) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 20 :=
  by_window ([g55p8, g55p10] : List (Rule (edge g55))).get 20 0 10 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 20 :=
  combine_pieces g54 g55 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg55) (by exact @boundg4) (by decide) (by decide)

def g47p7 : Rule (edge g47) :=
  labelled_rule g47 g1 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg1) (by exact @boundg54) (by decide) (by decide)

theorem targetg47at32 : Universal (edge g47) 32 :=
  ScoreSeed.by_scores ([g47p1, g47p0, g47p7] : List (Rule (edge g47))).get 32 14 17 (by decide) targetg47at32mid

theorem case2 : Universal (edge g47) 32 :=
  LeafCertificates.relabel g47 g47 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg47at32) (by decide)

def g59 : Edges 18 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g60 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g61 : Edges 14 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g61p8 : Rule (edge g61) :=
  labelled_rule g61 g45 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg45) (by exact @boundg6) (by decide) (by decide)

def g62 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g63 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g63p5 : Rule (edge g63) :=
  labelled_rule g63 g45 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg45) (by exact @boundg10) (by decide) (by decide)

def g64 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg64 : Universal (edge g64) 12 :=
  LeafCertificates.relabel g64 SingleBranchCases.cd50f6dae879f4de5 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @SingleBranchCases.caf3c2f7d500c7960) (by decide)

def g63p8 : Rule (edge g63) :=
  labelled_rule g63 g1 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg1) (by exact @boundg64) (by decide) (by decide)

def g65 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg65 : Universal (edge g65) 10 :=
  LeafCertificates.relabel g65 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g4 g65 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg4) (by exact @boundg65) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 15 :=
  by_window ([g63p5, g63p8, g63p1] : List (Rule (edge g63))).get 15 0 7 (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 15 :=
  combine_pieces g62 g63 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg63) (by exact @boundg7) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g7 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 15 (by exact @boundg7) (by exact @boundg62) (by decide) (by decide)

def g66 : Edges 13 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g66p7 : Rule (edge g66) :=
  labelled_rule g66 g45 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg45) (by exact @boundg23) (by decide) (by decide)

def g67 : Edges 11 := [(1,0), (2,1), (3,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g68 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g68p4 : Rule (edge g68) :=
  labelled_rule g68 g45 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg45) (by exact @boundg12) (by decide) (by decide)

def g69 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

def g70 : Edges 7 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6)]

theorem boundg70 : Universal (edge g70) 11 :=
  LeafCertificates.relabel g70 ShortGaps.g136 ([1, 0, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @ShortGaps.boundg136) (by decide)

theorem boundg69 : Universal (edge g69) 11 :=
  combine_pieces g69 g70 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg70) (by exact @boundg13) (by decide) (by decide)

def g68p7 : Rule (edge g68) :=
  labelled_rule g68 g1 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg1) (by exact @boundg69) (by decide) (by decide)

def g68p1 : Rule (edge g68) :=
  labelled_rule g68 g13 g65 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg13) (by exact @boundg65) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 14 :=
  by_window ([g68p4, g68p7, g68p1] : List (Rule (edge g68))).get 14 0 6 (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 14 :=
  combine_pieces g67 g68 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg68) (by exact @boundg7) (by decide) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g7 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 14 (by exact @boundg7) (by exact @boundg67) (by decide) (by decide)

def g71 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (5,0), (6,1), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g71p6 : Rule (edge g71) :=
  labelled_rule g71 g45 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg45) (by exact @boundg26) (by decide) (by decide)

def g72 : Edges 10 := [(1,0), (2,1), (4,0), (4,5), (4,6), (7,4), (7,8), (7,9)]

def g73 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g73p3 : Rule (edge g73) :=
  labelled_rule g73 g45 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg45) (by exact @boundg18) (by decide) (by decide)

def g74 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5)]

theorem boundg74 : Universal (edge g74) 9 :=
  combine_pieces g74 g29 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg29) (by exact @boundg13) (by decide) (by decide)

def g73p6 : Rule (edge g73) :=
  labelled_rule g73 g1 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg1) (by exact @boundg74) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 13 :=
  by_window ([g73p3, g73p6] : List (Rule (edge g73))).get 13 0 5 (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 13 :=
  combine_pieces g72 g73 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg73) (by exact @boundg7) (by decide) (by decide)

def g71p0 : Rule (edge g71) :=
  labelled_rule g71 g7 g72 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @boundg7) (by exact @boundg72) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 17 :=
  by_window ([g71p6, g71p0] : List (Rule (edge g71))).get 17 1 8 (by decide) (by decide)

def g66p3 : Rule (edge g66) :=
  labelled_rule g66 g1 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg1) (by exact @boundg71) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 18 :=
  by_window ([g66p7, g66p0, g66p3] : List (Rule (edge g66))).get 18 0 9 (by decide) (by decide)

def g61p3 : Rule (edge g61) :=
  labelled_rule g61 g1 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg1) (by exact @boundg66) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 20 :=
  by_window ([g61p8, g61p0, g61p3] : List (Rule (edge g61))).get 20 0 10 (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 20 :=
  combine_pieces g60 g61 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @boundg61) (by exact @boundg4) (by decide) (by decide)

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g1 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg1) (by exact @boundg60) (by decide) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g59) :=
  PortOrder.labelled g59 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g45 g13 g30 g1) (PortOrder.four_bounds g45 g13 g30 g1 (by exact @boundg45) (by exact @boundg13) (by exact @boundg30) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g59.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g45 g13 g30 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg59at34 : Universal (edge g59) 34 :=
  PortOrder.by_crossing ([g59p7] : List (Rule (edge g59))).get ([a1] : List (PortOrder.Rule (edge g59))).get 34 17 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g59) 34 :=
  LeafCertificates.relabel g59 g59 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg59at34) (by decide)

def g75 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (13,12), (14,13), (15,13)]

def targetg75at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg75at30mid : PortOrder.Middle (edge g75) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) targetg75at30grade 30 14 16 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,12,false,0), (14,13,false,0), (15,13,false,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g7) targetg75at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 15 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (12,11), (13,12), (14,12)]

def g77 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

def g78 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (6,5), (7,5)]

theorem boundg77 : Universal (edge g77) 12 :=
  LeafCertificates.relabel g77 NearLeaf.g50 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @NearLeaf.boundg50) (by decide)

theorem boundg78 : Universal (edge g78) 9 :=
  LeafCertificates.relabel g78 PortBatch.g374 ([1, 2, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

theorem boundg76 : Universal (edge g76) 16 :=
  combine_pieces g76 g77 g78 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 9 (by exact @boundg77) (by exact @boundg78) (by decide) (by decide)

def g75p1 : Rule (edge g75) :=
  labelled_rule g75 g76 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg76) (by exact @boundg1) (by decide) (by decide)

def g79 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (12,11), (13,12), (14,12)]

def g80 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

def g81 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg80 : Universal (edge g80) 12 :=
  LeafCertificates.relabel g80 SingleBranchCases.c95db5e0185c2200b ([1, 2, 3, 4, 5, 0, 6, 7, 8]).get false (by decide) (by decide) (by exact @SingleBranchCases.cb26d92e7ed5b4bef) (by decide)

theorem boundg81 : Universal (edge g81) 8 :=
  LeafCertificates.relabel g81 DeferredCases.g45 ([0, 2, 3, 4, 5, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg45) (by decide)

theorem boundg79 : Universal (edge g79) 17 :=
  combine_pieces g79 g80 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg80) (by exact @boundg81) (by decide) (by decide)

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g1 g79 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg79) (by decide) (by decide)

theorem targetg75at30 : Universal (edge g75) 30 :=
  ScoreSeed.by_scores ([g75p1, g75p0] : List (Rule (edge g75))).get 30 14 16 (by decide) targetg75at30mid

theorem case4 : Universal (edge g75) 30 :=
  LeafCertificates.relabel g75 g75 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg75at30) (by decide)

def g82 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def targetg82at32grade : Fin 17 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg82at32mid : PortOrder.Middle (edge g82) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) targetg82at32grade 32 15 17 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (12,1,false,0), (6,0,true,0), (11,0,true,0), (14,12,false,0), (7,6,false,0), (15,14,false,0), (16,14,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g7) targetg82at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 16 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,12), (13,11), (14,13), (15,13)]

def g84 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg84 : Universal (edge g84) 10 :=
  LeafCertificates.relabel g84 PilotChildren.g462 ([3, 4, 5, 6, 0, 7, 1, 2, 8]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem boundg83 : Universal (edge g83) 17 :=
  combine_pieces g83 g77 g84 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 10 (by exact @boundg77) (by exact @boundg84) (by decide) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g83 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg83) (by exact @boundg1) (by decide) (by decide)

def g85 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g86 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g87 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg87 : Universal (edge g87) 8 :=
  LeafCertificates.relabel g87 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

def g86p1 : Rule (edge g86) :=
  labelled_rule g86 g4 g87 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg4) (by exact @boundg87) (by decide) (by decide)

def g88 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g89 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg89 : Universal (edge g89) 5 :=
  LeafCertificates.relabel g89 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g88p4 : Rule (edge g88) :=
  labelled_rule g88 g5 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg5) (by exact @boundg89) (by decide) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g13 g87 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg13) (by exact @boundg87) (by decide) (by decide)

def g90 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g91 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg91 : Universal (edge g91) 5 :=
  LeafCertificates.relabel g91 PilotChildren.g277 ([0, 2, 3, 1, 4]).get true (by decide) (by decide) (by exact @PilotChildren.boundg277) (by decide)

def g90p5 : Rule (edge g90) :=
  labelled_rule g90 g13 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg13) (by exact @boundg91) (by decide) (by decide)

def g92 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg92 : Universal (edge g92) 8 :=
  LeafCertificates.relabel g92 SingleBranchCases.c927cb0b667b04fdf ([2, 3, 0, 1, 4, 5, 6]).get false (by decide) (by decide) (by exact @SingleBranchCases.cdff3f0aed8129e77) (by decide)

def g90p2 : Rule (edge g90) :=
  labelled_rule g90 g1 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg92) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 10 :=
  by_window ([g90p5, g90p2] : List (Rule (edge g90))).get 10 0 5 (by decide) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g1 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg90) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 12 :=
  by_window ([g88p4, g88p1, g88p2] : List (Rule (edge g88))).get 12 0 5 (by decide) (by decide)

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g1 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg88) (by decide) (by decide)

def g86p5 : Rule (edge g86) :=
  labelled_rule g86 g5 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg5) (by exact @boundg53) (by decide) (by decide)

def g93 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg93 : Universal (edge g93) 10 :=
  LeafCertificates.relabel g93 PendantCases.g35 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

def g86p7 : Rule (edge g86) :=
  labelled_rule g86 g13 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg13) (by exact @boundg93) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 14 :=
  by_window ([g86p1, g86p2, g86p5, g86p7] : List (Rule (edge g86))).get 14 0 7 (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 18 :=
  combine_pieces g85 g86 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 8 (by exact @boundg86) (by exact @boundg81) (by decide) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g1 g85 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg85) (by decide) (by decide)

theorem targetg82at32 : Universal (edge g82) 32 :=
  ScoreSeed.by_scores ([g82p1, g82p0] : List (Rule (edge g82))).get 32 15 17 (by decide) targetg82at32mid

theorem case5 : Universal (edge g82) 32 :=
  LeafCertificates.relabel g82 g82 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg82at32) (by decide)

def g94 : Edges 18 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g95 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg95 : Universal (edge g95) 19 :=
  combine_pieces g95 g9 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 8 (by exact @boundg9) (by exact @boundg81) (by decide) (by decide)

def g94p0 : Rule (edge g94) :=
  labelled_rule g94 g1 g95 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg1) (by exact @boundg95) (by decide) (by decide)

def g96 : Edges 11 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9)]

theorem boundg96 : Universal (edge g96) 13 :=
  LeafCertificates.relabel g96 PureSites.g116 ([1, 8, 7, 9, 10, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg116) (by decide)

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g94) :=
  PortOrder.labelled g94 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g5 g13 g96 g1) (PortOrder.four_bounds g5 g13 g96 g1 (by exact @boundg5) (by exact @boundg13) (by exact @boundg96) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g94.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g5 g13 g96 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg94at34 : Universal (edge g94) 34 :=
  PortOrder.by_crossing ([g94p0] : List (Rule (edge g94))).get ([a2] : List (PortOrder.Rule (edge g94))).get 34 17 (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g94) 34 :=
  LeafCertificates.relabel g94 g94 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg94at34) (by decide)

def g97 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (13,12), (13,14), (13,15)]

def targetg97at30grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg97at30mid : PortOrder.Middle (edge g97) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g97) targetg97at30grade 30 13 16 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,1,false,0), (3,2,false,0), (4,2,false,0), (13,12,false,0), (14,13,true,0), (15,13,true,0), (5,2,false,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g97) (edge g7) targetg97at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g98 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (12,11), (12,13), (12,14)]

theorem boundg98 : Universal (edge g98) 17 :=
  combine_pieces g98 g36 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @boundg36) (by exact @boundg81) (by decide) (by decide)

def g97p0 : Rule (edge g97) :=
  labelled_rule g97 g1 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg98) (by decide) (by decide)

def g99 : Edges 15 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (12,11), (12,13), (12,14)]

theorem boundg99 : Universal (edge g99) 17 :=
  combine_pieces g99 g77 g34 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 10 (by exact @boundg77) (by exact @boundg34) (by decide) (by decide)

def g97p1 : Rule (edge g97) :=
  labelled_rule g97 g99 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg99) (by exact @boundg1) (by decide) (by decide)

theorem targetg97at30 : Universal (edge g97) 30 :=
  ScoreSeed.by_scores ([g97p0, g97p1] : List (Rule (edge g97))).get 30 13 16 (by decide) targetg97at30mid

theorem case7 : Universal (edge g97) 30 :=
  LeafCertificates.relabel g97 g97 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg97at30) (by decide)

def g100 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (14,12), (14,15), (14,16)]

def targetg100at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg100at32mid : PortOrder.Middle (edge g100) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g100) targetg100at32grade 32 14 17 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (14,12,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g100) (edge g7) targetg100at32grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg7) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g101 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (13,11), (13,14), (13,15)]

theorem boundg101 : Universal (edge g101) 18 :=
  combine_pieces g101 g51 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 8 (by exact @boundg51) (by exact @boundg81) (by decide) (by decide)

def g100p0 : Rule (edge g100) :=
  labelled_rule g100 g1 g101 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg101) (by decide) (by decide)

def g102 : Edges 16 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,12), (13,11), (13,14), (13,15)]

theorem boundg102 : Universal (edge g102) 18 :=
  combine_pieces g102 g77 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg77) (by exact @boundg49) (by decide) (by decide)

def g100p1 : Rule (edge g100) :=
  labelled_rule g100 g102 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg102) (by exact @boundg1) (by decide) (by decide)

theorem targetg100at32 : Universal (edge g100) 32 :=
  ScoreSeed.by_scores ([g100p0, g100p1] : List (Rule (edge g100))).get 32 14 17 (by decide) targetg100at32mid

theorem case8 : Universal (edge g100) 32 :=
  LeafCertificates.relabel g100 g100 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg100at32) (by decide)

def g103 : Edges 18 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g104 : Edges 17 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg104 : Universal (edge g104) 19 :=
  combine_pieces g104 g63 g81 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 8 (by exact @boundg63) (by exact @boundg81) (by decide) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g1 g104 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg1) (by exact @boundg104) (by decide) (by decide)

noncomputable def a3roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g103) :=
  PortOrder.labelled g103 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 16 16 0)
    (PortOrder.forests g45 g13 g96 g1) (PortOrder.four_bounds g45 g13 g96 g1 (by exact @boundg45) (by exact @boundg13) (by exact @boundg96) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g103.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g45 g13 g96 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg103at34 : Universal (edge g103) 34 :=
  PortOrder.by_crossing ([g103p0] : List (Rule (edge g103))).get ([a3] : List (PortOrder.Rule (edge g103))).get 34 17 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g103) 34 :=
  LeafCertificates.relabel g103 g103 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg103at34) (by decide)

def g105 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (13,12), (14,13), (15,13)]

def g106 : Edges 11 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (8,7), (9,8), (10,8)]

def g107 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg107 : Universal (edge g107) 5 :=
  LeafCertificates.relabel g107 NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem boundg106 : Universal (edge g106) 12 :=
  combine_pieces g106 g77 g107 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 5 (by exact @boundg77) (by exact @boundg107) (by decide) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g105) :=
  PortOrder.labelled g105 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g4 g106 g1) (PortOrder.four_bounds g1 g4 g106 g1 (by exact @boundg1) (by exact @boundg4) (by exact @boundg106) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g105.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g4 g106 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg105at30 : Universal (edge g105) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g105))).get ([a4] : List (PortOrder.Rule (edge g105))).get 30 15 (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g105) 30 :=
  LeafCertificates.relabel g105 g105 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg105at30) (by decide)

def g108 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g109 : Edges 12 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,7), (10,9), (11,9)]

def g110 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg110 : Universal (edge g110) 6 :=
  LeafCertificates.relabel g110 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg109 : Universal (edge g109) 13 :=
  combine_pieces g109 g77 g110 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 6 (by exact @boundg77) (by exact @boundg110) (by decide) (by decide)

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g108) :=
  PortOrder.labelled g108 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g4 g109 g1) (PortOrder.four_bounds g1 g4 g109 g1 (by exact @boundg1) (by exact @boundg4) (by exact @boundg109) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g108.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g4 g109 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg108at32 : Universal (edge g108) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g108))).get ([a5] : List (PortOrder.Rule (edge g108))).get 32 16 (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g108) 32 :=
  LeafCertificates.relabel g108 g108 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg108at32) (by decide)

def g111 : Edges 18 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g112 : Edges 13 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g113 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg113 : Universal (edge g113) 8 :=
  LeafCertificates.relabel g113 g87 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg87) (by decide)

theorem boundg112 : Universal (edge g112) 15 :=
  combine_pieces g112 g77 g113 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg77) (by exact @boundg113) (by decide) (by decide)

noncomputable def a6roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g111) :=
  PortOrder.labelled g111 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests g1 g4 g112 g1) (PortOrder.four_bounds g1 g4 g112 g1 (by exact @boundg1) (by exact @boundg4) (by exact @boundg112) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g111.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g4 g112 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg111at34 : Universal (edge g111) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g111))).get ([a6] : List (PortOrder.Rule (edge g111))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g111) 34 :=
  LeafCertificates.relabel g111 g111 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg111at34) (by decide)

def g114 : Edges 19 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g115 : Edges 14 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,8), (7,9), (7,10), (11,7), (12,11), (13,11)]

def g116 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

theorem boundg116 : Universal (edge g116) 10 :=
  LeafCertificates.relabel g116 g14 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

theorem boundg115 : Universal (edge g115) 17 :=
  combine_pieces g115 g77 g116 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 10 (by exact @boundg77) (by exact @boundg116) (by decide) (by decide)

noncomputable def a7roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g114) :=
  PortOrder.labelled g114 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g1 g4 g115 g1) (PortOrder.four_bounds g1 g4 g115 g1 (by exact @boundg1) (by exact @boundg4) (by exact @boundg115) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g114.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g4 g115 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg114at36 : Universal (edge g114) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g114))).get ([a7] : List (PortOrder.Rule (edge g114))).get 36 18 (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g114) 36 :=
  LeafCertificates.relabel g114 g114 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg114at36) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow10
