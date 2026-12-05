import Sumner_EqualScore
import Sumner_NearPieces
import Sumner_PendantPiecesLayer06x02
import Sumner_PortCases05
import Sumner_PortCases06
import Sumner_PortCases08
import Sumner_PortCases15
import Sumner_PortCases17
import Sumner_PureSites04
import Sumner_PureSitesLayer02x04
import Sumner_ShortGapsLayer03x01
import Sumner_SingleBranchCases
import Sumner_Thirteen

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkWindow41
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def targetg0at32grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0]).get

def g1 : Edges 1 := []

theorem boundg1 : Universal (edge g1) 1 :=
  LeafCertificates.relabel g1 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem targetg0at32mid : PortOrder.Middle (edge g0) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g0) targetg0at32grade 32 14 18 {12}
    [(0,12,true,0), (14,12,false,0), (1,0,false,0), (7,0,false,0), (15,14,true,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,14,true,0), (6,1,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g0) (edge g1) targetg0at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g2 : Edges 16 := [(0,1), (2,1), (3,1), (4,1), (5,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g3 : Edges 0 := []

def g4 : Edges 6 := [(0,1), (2,1), (3,1), (4,1), (5,0)]

def g5 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,5), (7,8), (7,9)]

theorem boundg4 : Universal (edge g4) 10 :=
  LeafCertificates.relabel g4 DeferredCases.g95 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @DeferredCases.boundg95) (by decide)

theorem boundg5 : Universal (edge g5) 12 :=
  LeafCertificates.relabel g5 SingleBranchCases.c13819a047b221c28 ([6, 0, 7, 8, 9, 2, 1, 3, 4, 5]).get true (by decide) (by decide) (by exact @SingleBranchCases.ca5ecd6471b12721d) (by decide)

theorem boundg2 : Universal (edge g2) 18 :=
  combine_pieces g2 g4 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 12 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 0 :=
  LeafCertificates.relabel g3 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g2 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

def g6 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g7 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g8 : Edges 4 := [(1,0), (2,0), (3,0)]

noncomputable def middle0grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g7) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g7) middle0grade 19 8 9 {7}
    [(0,7,true,0), (9,7,false,0), (1,0,false,0), (10,9,true,0), (11,9,true,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g7) (edge g1) middle0grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g9 : Edges 11 := [(1,0), (5,1), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g10 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (5,6), (5,7)]

def g11 : Edges 3 := []

def g12 : Edges 7 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg12 : Universal (edge g12) 7 :=
  LeafCertificates.relabel g12 PureSites.g398 ([0, 3, 6, 1, 2, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg398) (by decide)

def g10p5 : Rule (edge g10) :=
  labelled_rule g10 g3 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 3 := [(0,1), (0,2)]

def g14 : Edges 4 := [(1,0), (2,1)]

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem boundg14 : Universal (edge g14) 4 :=
  LeafCertificates.relabel g14 PortBatch.g312 ([2, 0, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

def g10p3 : Rule (edge g10) :=
  labelled_rule g10 g13 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 11 :=
  by_window ([g10p5, g10p3] : List (Rule (edge g10))).get 11 0 4 (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 3 :=
  LeafCertificates.relabel g11 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

theorem boundg9 : Universal (edge g9) 11 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g9 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg9) (by exact @boundg3) (by decide) (by decide)

def g15 : Edges 10 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g16 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg16 : Universal (edge g16) 8 :=
  LeafCertificates.relabel g16 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  combine_pieces g15 g16 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg16) (by exact @boundg8) (by decide) (by decide)

def g7p1 : Rule (edge g7) :=
  labelled_rule g7 g1 g15 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg1) (by exact @boundg15) (by decide) (by decide)

def g17 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

theorem boundg17 : Universal (edge g17) 10 :=
  LeafCertificates.relabel g17 ShortGaps.g529 ([1, 2, 3, 4, 5, 6, 7, 0]).get true (by decide) (by decide) (by exact @ShortGaps.boundg529) (by decide)

def g7p7 : Rule (edge g7) :=
  labelled_rule g7 g13 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg13) (by exact @boundg17) (by decide) (by decide)

def g18 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,1), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g19 : Edges 9 := [(2,1), (3,1), (4,0), (4,5), (6,4), (6,7), (6,8)]

def g20 : Edges 3 := [(1,0), (2,0)]

theorem boundg20 : Universal (edge g20) 4 :=
  LeafCertificates.relabel g20 g13 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg13) (by decide)

theorem boundg19 : Universal (edge g19) 10 :=
  combine_pieces g19 g16 g20 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg16) (by exact @boundg20) (by decide) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g1 g19 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg1) (by exact @boundg19) (by decide) (by decide)

def g21 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,1)]

theorem boundg21 : Universal (edge g21) 8 :=
  LeafCertificates.relabel g21 PortBatch.g946 ([4, 0, 1, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg946) (by decide)

def g18p6 : Rule (edge g18) :=
  labelled_rule g18 g13 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg21) (by decide) (by decide)

def g22 : Edges 10 := [(1,0), (1,2), (3,2), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g23 : Edges 8 := [(2,1), (3,0), (3,4), (5,3), (5,6), (5,7)]

def g24 : Edges 2 := [(1,0)]

theorem boundg24 : Universal (edge g24) 2 :=
  LeafCertificates.relabel g24 DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

theorem boundg23 : Universal (edge g23) 8 :=
  combine_pieces g23 g16 g24 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg16) (by exact @boundg24) (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g1 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg1) (by exact @boundg23) (by decide) (by decide)

def g25 : Edges 6 := [(1,0), (1,2), (3,2), (4,1)]

theorem boundg25 : Universal (edge g25) 6 :=
  LeafCertificates.relabel g25 PortBatch.g482 ([3, 0, 1, 2, 5, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg482) (by decide)

def g22p5 : Rule (edge g22) :=
  labelled_rule g22 g13 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg25) (by decide) (by decide)

def g26 : Edges 9 := [(1,0), (1,2), (3,2), (4,1), (5,0), (5,6)]

def g27 : Edges 7 := [(1,0), (1,2), (3,2), (4,1), (5,0), (5,6)]

def g28 : Edges 2 := []

def g29 : Edges 5 := [(2,1), (3,0), (3,4)]

theorem boundg29 : Universal (edge g29) 5 :=
  LeafCertificates.relabel g29 NearLeaf.g106 ([2, 0, 4, 1, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg106) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g1 g29 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg1) (by exact @boundg29) (by decide) (by decide)

def g30 : Edges 6 := [(1,0), (1,2), (3,1), (4,0), (4,5)]

theorem boundg30 : Universal (edge g30) 8 :=
  LeafCertificates.relabel g30 SingleBranchCases.ca03333474b81e06e ([1, 0, 3, 4, 2, 5]).get false (by decide) (by decide) (by exact @SingleBranchCases.c3b4b12f0b79aede5) (by decide)

def g27p3 : Rule (edge g27) :=
  labelled_rule g27 g3 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg3) (by exact @boundg30) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 10 :=
  by_window ([g27p1, g27p3] : List (Rule (edge g27))).get 10 0 5 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 2 :=
  LeafCertificates.relabel g28 DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem boundg26 : Universal (edge g26) 10 :=
  combine_pieces g26 g27 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

def g22p7 : Rule (edge g22) :=
  labelled_rule g22 g3 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg26) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 12 :=
  by_window ([g22p1, g22p5, g22p7] : List (Rule (edge g22))).get 12 0 6 (by decide) (by decide)

def g18p3 : Rule (edge g18) :=
  labelled_rule g18 g3 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 16 :=
  by_window ([g18p1, g18p6, g18p3] : List (Rule (edge g18))).get 16 0 8 (by decide) (by decide)

def g7p3 : Rule (edge g7) :=
  labelled_rule g7 g3 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg3) (by exact @boundg18) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 19 :=
  ScoreSeed.by_scores ([g7p2, g7p1, g7p7, g7p3] : List (Rule (edge g7))).get 19 8 9 (by decide) middle0

theorem boundg6 : Universal (edge g6) 19 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g3 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg3) (by exact @boundg6) (by decide) (by decide)

theorem targetg0at32 : Universal (edge g0) 32 :=
  ScoreSeed.by_scores ([g0p0, g0p7] : List (Rule (edge g0))).get 32 14 18 (by decide) targetg0at32mid

theorem case0 : Universal (edge g0) 32 :=
  LeafCertificates.relabel g0 g0 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg0at32) (by decide)

def g31 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g32 : Edges 12 := [(0,1), (2,1), (3,1), (4,1), (5,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g33 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg33 : Universal (edge g33) 8 :=
  LeafCertificates.relabel g33 g16 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg16) (by decide)

theorem boundg32 : Universal (edge g32) 14 :=
  combine_pieces g32 g4 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg4) (by exact @boundg33) (by decide) (by decide)

noncomputable def a0roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests g3 g8 g32 g3) (PortOrder.four_bounds g3 g8 g32 g3 (by exact @boundg3) (by exact @boundg8) (by exact @boundg32) (by exact @boundg3))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g8 g32 g3) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g34 : Edges 11 := [(0,1), (2,1), (3,1), (4,1), (5,0), (6,7), (8,7), (9,7), (10,7)]

theorem boundg34 : Universal (edge g34) 14 :=
  LeafCertificates.relabel g34 SingleBranchCases.c3ea16248a07e8794 ([1, 0, 8, 9, 10, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @SingleBranchCases.cec5b66470580bc69) (by decide)

noncomputable def a1roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 3 2 11 0) (PortOrder.four 4 2 14 0) (PortOrder.four 15 16 14 0)
    (PortOrder.forests g13 g28 g34 g3) (PortOrder.four_bounds g13 g28 g34 g3 (by exact @boundg13) (by exact @boundg28) (by exact @boundg34) (by exact @boundg3))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g13 g28 g34 g3) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg31at34 : Universal (edge g31) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g31))).get ([a0, a1] : List (PortOrder.Rule (edge g31))).get 34 17 (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g31) 34 :=
  LeafCertificates.relabel g31 g31 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg31at34) (by decide)

def g35 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g36 : Edges 12 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7), (9,8), (10,9), (11,9)]

theorem boundg36 : Universal (edge g36) 13 :=
  LeafCertificates.relabel g36 SingleBranchCases.c56badc2c619df6ed ([5, 4, 6, 7, 8, 0, 9, 10, 11, 1, 2, 3]).get false (by decide) (by decide) (by exact @SingleBranchCases.cecb7285ce531ad4d) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g35) :=
  PortOrder.labelled g35 (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g3 g24 g36 g3) (PortOrder.four_bounds g3 g24 g36 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg36) (by exact @boundg3))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g36 g3) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg35at30 : Universal (edge g35) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g35))).get ([a2] : List (PortOrder.Rule (edge g35))).get 30 15 (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g35) 30 :=
  LeafCertificates.relabel g35 g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg35at30) (by decide)

def g37 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g38 : Edges 13 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7), (8,9), (10,8), (11,10), (12,10)]

def g39 : Edges 4 := [(0,1), (2,1), (3,1)]

def g40 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg39 : Universal (edge g39) 6 :=
  LeafCertificates.relabel g39 g8 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

theorem boundg40 : Universal (edge g40) 10 :=
  LeafCertificates.relabel g40 PortBatch.g341 ([3, 4, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg38 : Universal (edge g38) 14 :=
  combine_pieces g38 g39 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g37) :=
  PortOrder.labelled g37 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g3 g24 g38 g3) (PortOrder.four_bounds g3 g24 g38 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg38) (by exact @boundg3))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g37.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g38 g3) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg37at32 : Universal (edge g37) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g37))).get ([a3] : List (PortOrder.Rule (edge g37))).get 32 16 (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g37) 32 :=
  LeafCertificates.relabel g37 g37 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg37at32) (by decide)

def g41 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g42 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g43 : Edges 10 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g44 : Edges 4 := [(0,1), (0,2), (0,3)]

def g45 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

theorem boundg44 : Universal (edge g44) 6 :=
  LeafCertificates.relabel g44 g39 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg39) (by decide)

theorem boundg45 : Universal (edge g45) 8 :=
  LeafCertificates.relabel g45 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  combine_pieces g43 g44 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg44) (by exact @boundg45) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 16 :=
  combine_pieces g42 g39 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg39) (by exact @boundg43) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g41) :=
  PortOrder.labelled g41 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g3 g24 g42 g3) (PortOrder.four_bounds g3 g24 g42 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg42) (by exact @boundg3))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g41.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g42 g3) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg41at34 : Universal (edge g41) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g41))).get ([a4] : List (PortOrder.Rule (edge g41))).get 34 17 (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g41) 34 :=
  LeafCertificates.relabel g41 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg41at34) (by decide)

def g46 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def g47 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,8), (13,12), (14,12)]

def g48 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (5,4), (6,4)]

def g49 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7)]

theorem boundg48 : Universal (edge g48) 10 :=
  LeafCertificates.relabel g48 PortBatch.g843 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg49 : Universal (edge g49) 10 :=
  LeafCertificates.relabel g49 PureSites.g1989 ([4, 5, 6, 7, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem boundg47 : Universal (edge g47) 17 :=
  combine_pieces g47 g48 g49 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg48) (by exact @boundg49) (by decide) (by decide)

noncomputable def a5roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g46) :=
  PortOrder.labelled g46 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g3 g24 g47 g3) (PortOrder.four_bounds g3 g24 g47 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg47) (by exact @boundg3))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g47 g3) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg46at36 : Universal (edge g46) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g46))).get ([a5] : List (PortOrder.Rule (edge g46))).get 36 18 (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g46) 36 :=
  LeafCertificates.relabel g46 g46 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg46at36) (by decide)

def g50 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

theorem case6 : Universal (edge g50) 30 :=
  LeafCertificates.relabel g50 SingleBranchCases.cfadbe47b31d30154 ([1, 2, 3, 4, 5, 10, 11, 12, 0, 13, 14, 15, 6, 7, 8, 9]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c3af832cd10adf813) (by decide)

def g51 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g52 : Edges 13 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7), (8,9), (10,8), (10,11), (10,12)]

def g53 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (6,4), (6,7), (6,8)]

theorem boundg53 : Universal (edge g53) 11 :=
  LeafCertificates.relabel g53 NearLeaf.g131 ([5, 4, 6, 7, 0, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg131) (by decide)

theorem boundg52 : Universal (edge g52) 15 :=
  combine_pieces g52 g39 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg39) (by exact @boundg53) (by decide) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g3 g24 g52 g3) (PortOrder.four_bounds g3 g24 g52 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg52) (by exact @boundg3))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g52 g3) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg51at32 : Universal (edge g51) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g51))).get ([a6] : List (PortOrder.Rule (edge g51))).get 32 16 (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g51) 32 :=
  LeafCertificates.relabel g51 g51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg51at32) (by decide)

def g54 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g55 : Edges 14 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g56 : Edges 10 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg56 : Universal (edge g56) 12 :=
  combine_pieces g56 g44 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 8 (by exact @boundg44) (by exact @boundg33) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 16 :=
  combine_pieces g55 g39 g56 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg39) (by exact @boundg56) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g54) :=
  PortOrder.labelled g54 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g3 g24 g55 g3) (PortOrder.four_bounds g3 g24 g55 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg55) (by exact @boundg3))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g55 g3) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg54at34 : Universal (edge g54) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g54))).get ([a7] : List (PortOrder.Rule (edge g54))).get 34 17 (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g54) 34 :=
  LeafCertificates.relabel g54 g54 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg54at34) (by decide)

def g57 : Edges 19 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def g58 : Edges 15 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,8), (12,13), (12,14)]

def g59 : Edges 7 := [(0,1), (0,2), (0,3), (4,0), (4,5), (4,6)]

theorem boundg59 : Universal (edge g59) 10 :=
  LeafCertificates.relabel g59 PendantCases.g648 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg58 : Universal (edge g58) 17 :=
  combine_pieces g58 g59 g49 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg59) (by exact @boundg49) (by decide) (by decide)

noncomputable def a8roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 15 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 15)⟩, .inr ⟨(true,false),(1 : Fin 15)⟩, .inr ⟨(true,false),(2 : Fin 15)⟩, .inr ⟨(true,false),(3 : Fin 15)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 15)⟩, .inr ⟨(true,false),(5 : Fin 15)⟩, .inr ⟨(true,false),(6 : Fin 15)⟩, .inr ⟨(true,false),(7 : Fin 15)⟩, .inr ⟨(true,false),(8 : Fin 15)⟩, .inr ⟨(true,false),(9 : Fin 15)⟩, .inr ⟨(true,false),(10 : Fin 15)⟩, .inr ⟨(true,false),(11 : Fin 15)⟩, .inr ⟨(true,false),(12 : Fin 15)⟩, .inr ⟨(true,false),(13 : Fin 15)⟩, .inr ⟨(true,false),(14 : Fin 15)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g57) :=
  PortOrder.labelled g57 (PortOrder.four 0 2 15 0) (PortOrder.four 0 2 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests g3 g24 g58 g3) (PortOrder.four_bounds g3 g24 g58 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg58) (by exact @boundg3))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g57.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g58 g3) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg57at36 : Universal (edge g57) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge g57))).get ([a8] : List (PortOrder.Rule (edge g57))).get 36 18 (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g57) 36 :=
  LeafCertificates.relabel g57 g57 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false
    (by decide) (by decide) (by exact @targetg57at36) (by decide)

def g60 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def roottargetg60at30 : Rooting (rev (edge g60)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 0, 8, 8, 8, 0, 12, 13, 13]).get,([0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 1, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg60at30 : Universal (edge g60) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g60) 30 _ R ht size
  intro U _ R ht size
  exact roottargetg60at30.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case10 : Universal (edge g60) 30 :=
  LeafCertificates.relabel g60 g60 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get false
    (by decide) (by decide) (by exact @targetg60at30) (by decide)

def g61 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def roottargetg61at32 : Rooting (rev (edge g61)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 0, 8, 8, 8, 0, 12, 12, 14, 14]).get,([0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 1, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem targetg61at32 : Universal (edge g61) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g61) 32 _ R ht size
  intro U _ R ht size
  exact roottargetg61at32.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem case11 : Universal (edge g61) 32 :=
  LeafCertificates.relabel g61 g61 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]).get false
    (by decide) (by decide) (by exact @targetg61at32) (by decide)

def g62 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g63 : Edges 14 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g64 : Edges 10 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg64 : Universal (edge g64) 12 :=
  LeafCertificates.relabel g64 g43 ([0, 1, 2, 3, 7, 8, 9, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg43) (by decide)

theorem boundg63 : Universal (edge g63) 16 :=
  combine_pieces g63 g39 g64 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 12 (by exact @boundg39) (by exact @boundg64) (by decide) (by decide)

noncomputable def a9roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g62) :=
  PortOrder.labelled g62 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g3 g24 g63 g3) (PortOrder.four_bounds g3 g24 g63 g3 (by exact @boundg3) (by exact @boundg24) (by exact @boundg63) (by exact @boundg3))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g62.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g24 g63 g3) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem targetg62at34 : Universal (edge g62) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g62))).get ([a9] : List (PortOrder.Rule (edge g62))).get 34 17 (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g62) 34 :=
  LeafCertificates.relabel g62 g62 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).get false
    (by decide) (by decide) (by exact @targetg62at34) (by decide)

def g65 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

theorem case13 : Universal (edge g65) 30 :=
  LeafCertificates.relabel g65 SingleBranchCases.cdeecfdf696e40ff3 ([0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 5, 6, 7, 8]).get false
    (by decide) (by decide) (by exact @SingleBranchCases.c6c8b104a31922a1e) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ForkWindow41
