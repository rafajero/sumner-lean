import Sumner_ForkSavingsGroup2
import Sumner_SingleCatalog

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavings.Pilot38
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open ForkSavings

def g0 : Edges 12 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7)]

def g1 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (14,13), (15,13)]

def g2 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,13), (13,14), (13,15)]

def targetg1at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g3 : Edges 1 := []

theorem boundg3 : Universal (edge g3) 1 :=
  LeafCertificates.relabel g3 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg1at28mid : PortOrder.Middle (edge g2) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2) targetg1at28grade 28 12 16 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2) (edge g3) targetg1at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g4 : Edges 0 := []

def g5 : Edges 15 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (13,12), (14,12)]

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g6 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g7 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

def g8 : Edges 9 := [(2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g9 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

def g10 : Edges 3 := [(1,0), (2,0)]

theorem boundg9 : Universal (edge g9) 9 :=
  LeafCertificates.relabel g9 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg8 : Universal (edge g8) 10 :=
  combine_pieces g8 g9 g10 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g6p1 : Rule (edge g6) :=
  labelled_rule g6 g4 g8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

def g11 : Edges 4 := []

def g12 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

theorem boundg11 : Universal (edge g11) 4 :=
  LeafCertificates.relabel g11 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg12 : Universal (edge g12) 8 :=
  LeafCertificates.relabel g12 PortBatch.g33 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g6p5 : Rule (edge g6) :=
  labelled_rule g6 g11 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 16 :=
  by_window ([g6p1, g6p5] : List (Rule (edge g6))).get 16 0 8 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 6 :=
  LeafCertificates.relabel g7 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg5 : Universal (edge g5) 16 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g1p1 : Rule (edge g1) :=
  labelled_rule g1 g4 g5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g13 : Edges 15 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (13,12), (14,12)]

def g14 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g15 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,6), (8,7), (9,7)]

theorem boundg14 : Universal (edge g14) 8 :=
  LeafCertificates.relabel g14 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g16 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g17 : Edges 4 := [(0,1), (2,1), (3,1)]

def g18 : Edges 5 := [(0,1), (2,1), (3,2), (4,3)]

theorem boundg18 : Universal (edge g18) 5 :=
  PortSmall.certified g18 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 3, 2]).get, ([0, 4, 3, 2, 1]).get, ([1, 2, 0, 4, 3]).get, ([3, 4, 1, 0, 2]).get] (by decide) (by decide) (by decide)

def g16p4 : Rule (edge g16) :=
  labelled_rule g16 g4 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 2 := []

def g20 : Edges 3 := [(0,1), (2,1)]

theorem boundg19 : Universal (edge g19) 2 :=
  LeafCertificates.relabel g19 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg20 : Universal (edge g20) 4 :=
  LeafCertificates.relabel g20 g10 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

def g16p3 : Rule (edge g16) :=
  labelled_rule g16 g19 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg19) (by exact @boundg20) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 8 :=
  by_window ([g16p4, g16p3] : List (Rule (edge g16))).get 8 0 4 (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 6 :=
  LeafCertificates.relabel g17 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 17 :=
  combine_pieces g13 g14 g15 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g1p0 : Rule (edge g1) :=
  labelled_rule g1 g13 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg13) (by exact @boundg4) (by decide) (by decide)

theorem targetg1at28 : Universal (edge g1) 28 :=
  ScoreSeed.by_scores ([g1p1, g1p0] : List (Rule (edge g1))).get 28 11 15 (by decide) (PortOrder.turn_middle (D:=edge g1) (E:=edge g2) (by decide) targetg1at28mid (by decide))

theorem cell0s0 : Universal (Tree (edge g0) 2 0 false) 28 :=
  SingleCatalog.placed _ g1 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg1at28) (by decide)

def g21 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (13,14), (13,15)]

def g22 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,13), (14,13), (15,13)]

def targetg21at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg21at28mid : PortOrder.Middle (edge g22) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g22) targetg21at28grade 28 11 16 {7}
    [(0,7,false,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (13,12,true,0), (14,13,false,0), (15,13,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g22) (edge g3) targetg21at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g23 : Edges 15 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

def g24 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,6), (7,8), (7,9)]

def g25 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

def g26 : Edges 5 := [(0,1), (2,1), (3,2), (3,4)]

theorem boundg26 : Universal (edge g26) 5 :=
  PortSmall.certified g26 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 3, 2, 4]).get, ([0, 4, 3, 1, 2]).get, ([1, 2, 4, 3, 0]).get, ([4, 2, 1, 0, 3]).get, ([0, 1, 4, 2, 3]).get, ([0, 3, 2, 1, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g25p4 : Rule (edge g25) :=
  labelled_rule g25 g26 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg26) (by exact @boundg4) (by decide) (by decide)

def g27 : Edges 3 := [(0,1), (0,2)]

def g28 : Edges 2 := [(0,1)]

theorem boundg27 : Universal (edge g27) 4 :=
  LeafCertificates.relabel g27 g20 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg28 : Universal (edge g28) 2 :=
  LeafCertificates.relabel g28 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g27 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 8 :=
  by_window ([g25p4, g25p2] : List (Rule (edge g25))).get 8 4 0 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 12 :=
  combine_pieces g24 g25 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg25) (by exact @boundg17) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 17 :=
  combine_pieces g23 g14 g24 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg14) (by exact @boundg24) (by decide) (by decide)

def g21p0 : Rule (edge g21) :=
  labelled_rule g21 g23 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg23) (by exact @boundg4) (by decide) (by decide)

def g29 : Edges 15 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

def g30 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg30 : Universal (edge g30) 7 :=
  LeafCertificates.relabel g30 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg29 : Universal (edge g29) 17 :=
  combine_pieces g29 g6 g30 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 7 (by exact @boundg6) (by exact @boundg30) (by decide) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g4 g29 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg29) (by decide) (by decide)

theorem targetg21at28 : Universal (edge g21) 28 :=
  ScoreSeed.by_scores ([g21p0, g21p1] : List (Rule (edge g21))).get 28 11 16 (by decide) (PortOrder.turn_middle (D:=edge g21) (E:=edge g22) (by decide) targetg21at28mid (by decide))

theorem cell0s1 : Universal (Tree (edge g0) 2 0 true) 28 :=
  SingleCatalog.placed _ g21 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg21at28) (by decide)

def g31 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g32 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,14), (13,12), (14,15), (14,16)]

def targetg31at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg31at30mid : PortOrder.Middle (edge g32) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g32) targetg31at30grade 30 12 16 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (13,12,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g32) (edge g3) targetg31at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g33 : Edges 16 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g34 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g35 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g36 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg36 : Universal (edge g36) 4 :=
  LeafCertificates.relabel g36 PortBatch.g8 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g35p4 : Rule (edge g35) :=
  labelled_rule g35 g19 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg19) (by exact @boundg36) (by decide) (by decide)

def g37 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (5,4)]

def g38 : Edges 2 := [(1,0)]

def g39 : Edges 3 := [(0,1)]

theorem boundg38 : Universal (edge g38) 2 :=
  LeafCertificates.relabel g38 g28 ([1, 0]).get false (by decide) (by decide) (by exact @boundg28) (by decide)

theorem boundg39 : Universal (edge g39) 3 :=
  LeafCertificates.relabel g39 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g38 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg38) (by exact @boundg39) (by decide) (by decide)

def g37p4 : Rule (edge g37) :=
  labelled_rule g37 g3 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg3) (by exact @boundg36) (by decide) (by decide)

def g40 : Edges 5 := [(0,1), (2,1), (2,3), (4,2)]

theorem boundg40 : Universal (edge g40) 5 :=
  LeafCertificates.relabel g40 PortBatch.g314 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g37p5 : Rule (edge g37) :=
  labelled_rule g37 g4 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg40) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 6 :=
  by_window ([g37p2, g37p4, g37p5] : List (Rule (edge g37))).get 6 0 3 (by decide) (by decide)

def g35p5 : Rule (edge g35) :=
  labelled_rule g35 g4 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg37) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 8 :=
  by_window ([g35p4, g35p5] : List (Rule (edge g35))).get 8 0 4 (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 12 :=
  combine_pieces g34 g17 g35 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg17) (by exact @boundg35) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 17 :=
  combine_pieces g33 g14 g34 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg14) (by exact @boundg34) (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g33 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg33) (by exact @boundg4) (by decide) (by decide)

def g41 : Edges 16 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g42 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg41 : Universal (edge g41) 18 :=
  combine_pieces g41 g6 g42 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg6) (by exact @boundg42) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g4 g41 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg41) (by decide) (by decide)

theorem targetg31at30 : Universal (edge g31) 30 :=
  ScoreSeed.by_scores ([g31p0, g31p1] : List (Rule (edge g31))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g31) (E:=edge g32) (by decide) targetg31at30mid (by decide))

theorem cell1s0 : Universal (Tree (edge g0) 2 1 false) 30 :=
  SingleCatalog.placed _ g31 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg31at30) (by decide)

def g43 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g44 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,14), (13,12), (15,14), (16,14)]

def targetg43at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg43at30mid : PortOrder.Middle (edge g44) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g44) targetg43at30grade 30 12 17 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g44) (edge g3) targetg43at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g45 : Edges 16 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g46 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g47 : Edges 9 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,4), (8,4)]

def g48 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg48 : Universal (edge g48) 6 :=
  LeafCertificates.relabel g48 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g46p4 : Rule (edge g46) :=
  labelled_rule g46 g4 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg48) (by decide) (by decide)

def g46p2 : Rule (edge g46) :=
  labelled_rule g46 g27 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg27) (by exact @boundg39) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 10 :=
  by_window ([g46p4, g46p2] : List (Rule (edge g46))).get 10 0 3 (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 11 :=
  LeafCertificates.relabel g47 PendantCorners07.g32 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PendantCorners07.boundg32) (by decide)

theorem boundg45 : Universal (edge g45) 18 :=
  combine_pieces g45 g46 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg46) (by exact @boundg47) (by decide) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g45 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg45) (by exact @boundg4) (by decide) (by decide)

def g49 : Edges 16 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g50 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg50 : Universal (edge g50) 8 :=
  LeafCertificates.relabel g50 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg49 : Universal (edge g49) 18 :=
  combine_pieces g49 g6 g50 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg6) (by exact @boundg50) (by decide) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g4 g49 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg49) (by decide) (by decide)

theorem targetg43at30 : Universal (edge g43) 30 :=
  ScoreSeed.by_scores ([g43p0, g43p1] : List (Rule (edge g43))).get 30 12 17 (by decide) (PortOrder.turn_middle (D:=edge g43) (E:=edge g44) (by decide) targetg43at30mid (by decide))

theorem cell1s1 : Universal (Tree (edge g0) 2 1 true) 30 :=
  SingleCatalog.placed _ g43 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg43at30) (by decide)

def g51 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g52 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle0grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g52) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g52) middle0grade 32 12 18 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (15,12,true,0), (13,12,false,0), (16,15,true,0), (17,15,true,0), (14,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g52) (edge g3) middle0grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g53 : Edges 17 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g54 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g55 : Edges 4 := [(0,1)]

theorem boundg55 : Universal (edge g55) 4 :=
  LeafCertificates.relabel g55 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g10 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg10) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg56 : Universal (edge g56) 8 :=
  LeafCertificates.relabel g56 g12 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg12) (by decide)

def g54p5 : Rule (edge g54) :=
  labelled_rule g54 g19 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg19) (by exact @boundg56) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 12 :=
  by_window ([g54p2, g54p5] : List (Rule (edge g54))).get 12 2 4 (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 19 :=
  combine_pieces g53 g54 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg54) (by exact @boundg47) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g53 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg53) (by exact @boundg4) (by decide) (by decide)

def g57 : Edges 17 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g58 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg58 : Universal (edge g58) 10 :=
  LeafCertificates.relabel g58 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg57 : Universal (edge g57) 20 :=
  combine_pieces g57 g6 g58 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg6) (by exact @boundg58) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g4 g57 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg57) (by decide) (by decide)

theorem fixedcase38t2s0 : Universal (edge g51) 32 :=
  ScoreSeed.by_scores ([g51p0, g51p1] : List (Rule (edge g51))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g51) (E:=edge g52) (by decide) middle0 (by decide))

theorem cell2s0 : Universal (Tree (edge g0) 2 2 false) 32 :=
  SingleCatalog.placed _ g51 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @fixedcase38t2s0) (by decide)

def g59 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g60 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle1grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g60) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g60) middle1grade 32 12 18 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g60) (edge g3) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g61 : Edges 17 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g62 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g62p2 : Rule (edge g62) :=
  labelled_rule g62 g27 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg27) (by exact @boundg55) (by decide) (by decide)

def g63 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg63 : Universal (edge g63) 8 :=
  LeafCertificates.relabel g63 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g62p5 : Rule (edge g62) :=
  labelled_rule g62 g4 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg63) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 12 :=
  by_window ([g62p2, g62p5] : List (Rule (edge g62))).get 12 0 4 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 19 :=
  combine_pieces g61 g62 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg62) (by exact @boundg47) (by decide) (by decide)

def g59p0 : Rule (edge g59) :=
  labelled_rule g59 g61 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg61) (by exact @boundg4) (by decide) (by decide)

def g64 : Edges 17 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g65 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg65 : Universal (edge g65) 10 :=
  LeafCertificates.relabel g65 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg64 : Universal (edge g64) 20 :=
  combine_pieces g64 g6 g65 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg6) (by exact @boundg65) (by decide) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g4 g64 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg64) (by decide) (by decide)

theorem fixedcase38t2s1 : Universal (edge g59) 32 :=
  ScoreSeed.by_scores ([g59p0, g59p1] : List (Rule (edge g59))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g59) (E:=edge g60) (by decide) middle1 (by decide))

theorem cell2s1 : Universal (Tree (edge g0) 2 2 true) 32 :=
  SingleCatalog.placed _ g59 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @fixedcase38t2s1) (by decide)

def g66 : Edges 19 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def targetg66at34grade : Fin 19 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0]).get

theorem targetg66at34mid : PortOrder.Middle (edge g66) 34 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g66) targetg66at34grade 34 14 19 {12}
    [(2,12,true,0), (16,12,false,0), (1,2,false,0), (17,16,false,0), (18,16,false,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,false,0), (6,4,false,0), (11,7,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g66) (edge g3) targetg66at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g67 : Edges 18 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (15,11), (16,15), (17,15)]

def g68 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (7,6), (8,6)]

def g69 : Edges 5 := [(0,1)]

theorem boundg69 : Universal (edge g69) 5 :=
  LeafCertificates.relabel g69 PortPilot.g4 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg4) (by decide)

def g68p2 : Rule (edge g68) :=
  labelled_rule g68 g10 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg10) (by exact @boundg69) (by decide) (by decide)

def g70 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg70 : Universal (edge g70) 10 :=
  LeafCertificates.relabel g70 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

def g68p6 : Rule (edge g68) :=
  labelled_rule g68 g19 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg19) (by exact @boundg70) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 14 :=
  by_window ([g68p2, g68p6] : List (Rule (edge g68))).get 14 2 5 (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 20 :=
  combine_pieces g67 g68 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @boundg68) (by exact @boundg47) (by decide) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g67 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @boundg67) (by exact @boundg4) (by decide) (by decide)

def g71 : Edges 18 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (15,11), (16,15), (17,15)]

def g72 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg72 : Universal (edge g72) 12 :=
  LeafCertificates.relabel g72 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg71 : Universal (edge g71) 22 :=
  combine_pieces g71 g6 g72 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 12 (by exact @boundg6) (by exact @boundg72) (by decide) (by decide)

def g66p1 : Rule (edge g66) :=
  labelled_rule g66 g4 g71 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @boundg4) (by exact @boundg71) (by decide) (by decide)

def g73 : Edges 15 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7)]

def g74 : Edges 3 := []

def g75 : Edges 12 := [(0,1), (0,3), (0,7), (2,1), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11)]

noncomputable def middle2grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g75) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) middle2grade 20 8 10 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (2,1,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g3) middle2grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6)]

def g77 : Edges 6 := [(0,1), (2,3), (4,3), (5,3)]

theorem boundg77 : Universal (edge g77) 6 :=
  LeafCertificates.relabel g77 PortPilot.g39 ([0, 5, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

theorem boundg76 : Universal (edge g76) 11 :=
  combine_pieces g76 g14 g77 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg14) (by exact @boundg77) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g76 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg76) (by exact @boundg4) (by decide) (by decide)

def g78 : Edges 11 := [(1,0), (1,2), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g79 : Edges 8 := [(1,0), (1,2), (3,0), (4,3), (5,3), (6,3), (7,3)]

def g80 : Edges 7 := [(0,1), (3,2), (4,2), (5,2), (6,2)]

theorem boundg80 : Universal (edge g80) 8 :=
  LeafCertificates.relabel g80 PortBatch.g130 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

def g79p0 : Rule (edge g79) :=
  labelled_rule g79 g80 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg80) (by exact @boundg4) (by decide) (by decide)

def g81 : Edges 3 := [(1,0), (1,2)]

theorem boundg81 : Universal (edge g81) 4 :=
  LeafCertificates.relabel g81 g27 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg27) (by decide)

def g79p3 : Rule (edge g79) :=
  labelled_rule g79 g11 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg11) (by exact @boundg81) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 12 :=
  by_window ([g79p0, g79p3] : List (Rule (edge g79))).get 12 4 0 (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 12 :=
  combine_pieces g78 g79 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @boundg79) (by exact @boundg10) (by decide) (by decide)

def g0p3 : Rule (edge g0) :=
  labelled_rule g0 g4 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg78) (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 20 :=
  ScoreSeed.by_scores ([g0p0, g0p3] : List (Rule (edge g0))).get 20 9 11 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g75) (by decide) middle2 (by decide))

theorem boundg74 : Universal (edge g74) 3 :=
  LeafCertificates.relabel g74 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg73 : Universal (edge g73) 20 :=
  combine_pieces g73 g0 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    20 3 (by exact @boundg0) (by exact @boundg74) (by decide) (by decide)

def g66p12 : Rule (edge g66) :=
  labelled_rule g66 g10 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg73) (by decide) (by decide)

theorem targetg66at34 : Universal (edge g66) 34 :=
  ScoreSeed.by_scores ([g66p0, g66p1, g66p12] : List (Rule (edge g66))).get 34 14 19 (by decide) targetg66at34mid

theorem cell3s0 : Universal (Tree (edge g0) 2 3 false) 34 :=
  SingleCatalog.placed _ g66 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false
    (by decide) (by decide) (by exact @targetg66at34) (by decide)

def g82 : Edges 19 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def targetg82at34grade : Fin 19 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0]).get

theorem targetg82at34mid : PortOrder.Middle (edge g82) 34 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) targetg82at34grade 34 14 19 {12}
    [(2,12,true,0), (16,12,false,0), (1,2,false,0), (17,16,true,0), (18,16,true,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,false,0), (6,4,false,0), (11,7,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g3) targetg82at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 18 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (15,11), (15,16), (15,17)]

def g84 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (6,7), (6,8)]

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g27 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg27) (by exact @boundg69) (by decide) (by decide)

def g85 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg85 : Universal (edge g85) 10 :=
  combine_pieces g85 g70 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    10 2 (by exact @boundg70) (by exact @boundg19) (by decide) (by decide)

def g84p6 : Rule (edge g84) :=
  labelled_rule g84 g4 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg85) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 14 :=
  by_window ([g84p2, g84p6] : List (Rule (edge g84))).get 14 0 5 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 20 :=
  combine_pieces g83 g84 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @boundg84) (by exact @boundg47) (by decide) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g83 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @boundg83) (by exact @boundg4) (by decide) (by decide)

def g86 : Edges 18 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (15,11), (15,16), (15,17)]

def g87 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg87 : Universal (edge g87) 12 :=
  LeafCertificates.relabel g87 PendantCases.g56 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg86 : Universal (edge g86) 22 :=
  combine_pieces g86 g6 g87 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 12 (by exact @boundg6) (by exact @boundg87) (by decide) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g4 g86 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @boundg4) (by exact @boundg86) (by decide) (by decide)

def g82p12 : Rule (edge g82) :=
  labelled_rule g82 g27 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg27) (by exact @boundg73) (by decide) (by decide)

theorem targetg82at34 : Universal (edge g82) 34 :=
  ScoreSeed.by_scores ([g82p0, g82p1, g82p12] : List (Rule (edge g82))).get 34 14 19 (by decide) targetg82at34mid

theorem cell3s1 : Universal (Tree (edge g0) 2 3 true) 34 :=
  SingleCatalog.placed _ g82 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false
    (by decide) (by decide) (by exact @targetg82at34) (by decide)

def g88 : Edges 20 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (17,12), (18,17), (19,17)]

def targetg88at36grade : Fin 20 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg88at36mid : PortOrder.Middle (edge g88) 36 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g88) targetg88at36grade 36 15 19 {12}
    [(2,12,true,0), (13,12,true,0), (14,12,true,0), (17,12,false,0), (1,2,false,0), (18,17,false,0), (19,17,false,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,false,0), (6,4,false,0), (11,7,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g88) (edge g3) targetg88at36grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g89 : Edges 19 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (16,11), (17,16), (18,16)]

def g90 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,2), (8,7), (9,7)]

theorem boundg90 : Universal (edge g90) 16 :=
  LeafCertificates.relabel g90 PendantCorners07.g20 ([3, 2, 1, 4, 5, 6, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg20) (by decide)

theorem boundg89 : Universal (edge g89) 21 :=
  combine_pieces g89 g90 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @boundg90) (by exact @boundg47) (by decide) (by decide)

def g88p0 : Rule (edge g88) :=
  labelled_rule g88 g89 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @boundg89) (by exact @boundg4) (by decide) (by decide)

def g91 : Edges 19 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (16,11), (17,16), (18,16)]

def g92 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,1), (7,6), (8,6)]

theorem boundg92 : Universal (edge g92) 14 :=
  LeafCertificates.relabel g92 PendantCorners59.g47 ([2, 1, 3, 4, 5, 6, 0, 7, 8]).get false (by decide) (by decide) (by exact @PendantCorners59.boundg47) (by decide)

theorem boundg91 : Universal (edge g91) 24 :=
  combine_pieces g91 g6 g92 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 14 (by exact @boundg6) (by exact @boundg92) (by decide) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g4 g91 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @boundg4) (by exact @boundg91) (by decide) (by decide)

def g93 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7)]

theorem boundg93 : Universal (edge g93) 20 :=
  combine_pieces g93 g0 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg0) (by exact @boundg11) (by decide) (by decide)

def g88p12 : Rule (edge g88) :=
  labelled_rule g88 g10 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg93) (by decide) (by decide)

theorem targetg88at36 : Universal (edge g88) 36 :=
  ScoreSeed.by_scores ([g88p0, g88p1, g88p12] : List (Rule (edge g88))).get 36 15 19 (by decide) targetg88at36mid

theorem cell4s0 : Universal (Tree (edge g0) 2 4 false) 36 :=
  SingleCatalog.placed _ g88 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16]).get) ([17, 18, 19]).get) false
    (by decide) (by decide) (by exact @targetg88at36) (by decide)

def g94 : Edges 20 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (17,12), (17,18), (17,19)]

def targetg94at36grade : Fin 20 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg94at36mid : PortOrder.Middle (edge g94) 36 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g94) targetg94at36grade 36 15 19 {12}
    [(2,12,true,0), (13,12,true,0), (14,12,true,0), (17,12,false,0), (1,2,false,0), (18,17,true,0), (19,17,true,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,false,0), (6,4,false,0), (11,7,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g94) (edge g3) targetg94at36grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g95 : Edges 19 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (16,11), (16,17), (16,18)]

def g96 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,2), (7,8), (7,9)]

def g97 : Edges 6 := [(0,1)]

theorem boundg97 : Universal (edge g97) 6 :=
  LeafCertificates.relabel g97 PortBatch.g508 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def g96p2 : Rule (edge g96) :=
  labelled_rule g96 g27 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg27) (by exact @boundg97) (by decide) (by decide)

def g98 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6)]

def g99 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6)]

theorem boundg99 : Universal (edge g99) 12 :=
  LeafCertificates.relabel g99 PendantCases.g80 ([2, 1, 0, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg80) (by decide)

theorem boundg98 : Universal (edge g98) 12 :=
  combine_pieces g98 g99 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    12 2 (by exact @boundg99) (by exact @boundg19) (by decide) (by decide)

def g96p7 : Rule (edge g96) :=
  labelled_rule g96 g4 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg98) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 16 :=
  by_window ([g96p2, g96p7] : List (Rule (edge g96))).get 16 0 6 (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 21 :=
  combine_pieces g95 g96 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @boundg96) (by exact @boundg47) (by decide) (by decide)

def g94p0 : Rule (edge g94) :=
  labelled_rule g94 g95 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @boundg95) (by exact @boundg4) (by decide) (by decide)

def g100 : Edges 19 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (16,11), (16,17), (16,18)]

def g101 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,1), (6,7), (6,8)]

def g102 : Edges 5 := []

theorem boundg102 : Universal (edge g102) 5 :=
  LeafCertificates.relabel g102 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g101p1 : Rule (edge g101) :=
  labelled_rule g101 g27 g102 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg27) (by exact @boundg102) (by decide) (by decide)

def g103 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (1,5)]

theorem boundg103 : Universal (edge g103) 10 :=
  LeafCertificates.relabel g103 PendantCorners21.g21 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners21.boundg21) (by decide)

def g101p6 : Rule (edge g101) :=
  labelled_rule g101 g4 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg103) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 14 :=
  by_window ([g101p1, g101p6] : List (Rule (edge g101))).get 14 0 5 (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 24 :=
  combine_pieces g100 g6 g101 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 14 (by exact @boundg6) (by exact @boundg101) (by decide) (by decide)

def g94p1 : Rule (edge g94) :=
  labelled_rule g94 g4 g100 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @boundg4) (by exact @boundg100) (by decide) (by decide)

def g94p12 : Rule (edge g94) :=
  labelled_rule g94 g27 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg27) (by exact @boundg93) (by decide) (by decide)

theorem targetg94at36 : Universal (edge g94) 36 :=
  ScoreSeed.by_scores ([g94p0, g94p1, g94p12] : List (Rule (edge g94))).get 36 15 19 (by decide) targetg94at36mid

theorem cell4s1 : Universal (Tree (edge g0) 2 4 true) 36 :=
  SingleCatalog.placed _ g94 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16]).get) ([17, 18, 19]).get) false
    (by decide) (by decide) (by exact @targetg94at36) (by decide)

def g104 : Edges 21 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (18,12), (19,18), (20,18)]

def targetg104at38grade : Fin 21 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg104at38mid : PortOrder.Middle (edge g104) 38 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g104) targetg104at38grade 38 16 19 {12}
    [(2,12,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (18,12,false,0), (1,2,false,0), (19,18,false,0), (20,18,false,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,false,0), (6,4,false,0), (11,7,false,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g104) (edge g3) targetg104at38grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g105 : Edges 20 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (17,11), (18,17), (19,17)]

def g106 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (9,8), (10,8)]

def g107 : Edges 7 := [(0,1)]

theorem boundg107 : Universal (edge g107) 7 :=
  combine_pieces g107 g28 g102 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    2 5 (by exact @boundg28) (by exact @boundg102) (by decide) (by decide)

def g106p2 : Rule (edge g106) :=
  labelled_rule g106 g10 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg10) (by exact @boundg107) (by decide) (by decide)

def g108 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7)]

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g4 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg107) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 14 :=
  by_window ([g108p2] : List (Rule (edge g108))).get 14 0 7 (by decide) (by decide)

def g106p8 : Rule (edge g106) :=
  labelled_rule g106 g19 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg19) (by exact @boundg108) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 18 :=
  by_window ([g106p2, g106p8] : List (Rule (edge g106))).get 18 2 7 (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 22 :=
  combine_pieces g105 g106 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @boundg106) (by exact @boundg47) (by decide) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g105 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @boundg105) (by exact @boundg4) (by decide) (by decide)

def g109 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7)]

theorem boundg109 : Universal (edge g109) 20 :=
  combine_pieces g109 g0 g102 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @boundg0) (by exact @boundg102) (by decide) (by decide)

def g104p12 : Rule (edge g104) :=
  labelled_rule g104 g10 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg109) (by decide) (by decide)

def g110 : Edges 20 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (17,11), (18,17), (19,17)]

def g111 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,7), (9,7)]

theorem boundg111 : Universal (edge g111) 16 :=
  LeafCertificates.relabel g111 PendantCorners59.g30 ([2, 1, 3, 4, 5, 6, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @PendantCorners59.boundg30) (by decide)

theorem boundg110 : Universal (edge g110) 26 :=
  combine_pieces g110 g6 g111 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    16 16 (by exact @boundg6) (by exact @boundg111) (by decide) (by decide)

def g104p1 : Rule (edge g104) :=
  labelled_rule g104 g4 g110 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 26 (by exact @boundg4) (by exact @boundg110) (by decide) (by decide)

theorem targetg104at38 : Universal (edge g104) 38 :=
  ScoreSeed.by_scores ([g104p0, g104p12, g104p1] : List (Rule (edge g104))).get 38 16 19 (by decide) targetg104at38mid

theorem cell5s0 : Universal (Tree (edge g0) 2 5 false) 38 :=
  SingleCatalog.placed _ g104 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17]).get) ([18, 19, 20]).get) false
    (by decide) (by decide) (by exact @targetg104at38) (by decide)

def g112 : Edges 21 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (18,12), (18,19), (18,20)]

def targetg112at38grade : Fin 21 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg112at38mid : PortOrder.Middle (edge g112) 38 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g112) targetg112at38grade 38 16 19 {12}
    [(2,12,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (18,12,false,0), (1,2,false,0), (19,18,true,0), (20,18,true,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,false,0), (6,4,false,0), (11,7,false,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g112) (edge g3) targetg112at38grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113 : Edges 20 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (17,11), (17,18), (17,19)]

def g114 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (8,9), (8,10)]

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g27 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg27) (by exact @boundg107) (by decide) (by decide)

def g115 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7)]

theorem boundg115 : Universal (edge g115) 14 :=
  combine_pieces g115 g108 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    14 2 (by exact @boundg108) (by exact @boundg19) (by decide) (by decide)

def g114p8 : Rule (edge g114) :=
  labelled_rule g114 g4 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg115) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 18 :=
  by_window ([g114p2, g114p8] : List (Rule (edge g114))).get 18 0 7 (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 22 :=
  combine_pieces g113 g114 g47 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @boundg114) (by exact @boundg47) (by decide) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g113 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @boundg113) (by exact @boundg4) (by decide) (by decide)

def g112p12 : Rule (edge g112) :=
  labelled_rule g112 g27 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg27) (by exact @boundg109) (by decide) (by decide)

def g116 : Edges 20 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (17,11), (17,18), (17,19)]

def g117 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (7,8), (7,9)]

theorem boundg117 : Universal (edge g117) 16 :=
  LeafCertificates.relabel g117 PendantCases.g692 ([2, 1, 3, 4, 5, 6, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @PendantCases.boundg692) (by decide)

theorem boundg116 : Universal (edge g116) 26 :=
  combine_pieces g116 g6 g117 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    16 16 (by exact @boundg6) (by exact @boundg117) (by decide) (by decide)

def g112p1 : Rule (edge g112) :=
  labelled_rule g112 g4 g116 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 26 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

theorem targetg112at38 : Universal (edge g112) 38 :=
  ScoreSeed.by_scores ([g112p0, g112p12, g112p1] : List (Rule (edge g112))).get 38 16 19 (by decide) targetg112at38mid

theorem cell5s1 : Universal (Tree (edge g0) 2 5 true) 38 :=
  SingleCatalog.placed _ g112 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17]).get) ([18, 19, 20]).get) false
    (by decide) (by decide) (by exact @targetg112at38) (by decide)

def g118 : Edges 22 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (12,18), (19,12), (20,19), (21,19)]

def g119 : Edges 18 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7)]

def g120 : Edges 6 := []

theorem boundg120 : Universal (edge g120) 6 :=
  LeafCertificates.relabel g120 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

theorem boundg119 : Universal (edge g119) 20 :=
  combine_pieces g119 g0 g120 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @boundg0) (by exact @boundg120) (by decide) (by decide)

def g118p12 : Rule (edge g118) :=
  labelled_rule g118 g10 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg119) (by decide) (by decide)

def g121 : Edges 21 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (11,17), (18,11), (19,18), (20,18)]

def g122 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,1), (9,8), (10,8)]

def g123 : Edges 7 := []

theorem boundg123 : Universal (edge g123) 7 :=
  LeafCertificates.relabel g123 PortBatch.g641 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg641) (by decide)

def g122p1 : Rule (edge g122) :=
  labelled_rule g122 g10 g123 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg10) (by exact @boundg123) (by decide) (by decide)

def g124 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]

theorem boundg124 : Universal (edge g124) 14 :=
  LeafCertificates.relabel g124 PortBatch.g639 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg639) (by decide)

def g122p8 : Rule (edge g122) :=
  labelled_rule g122 g19 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg19) (by exact @boundg124) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 18 :=
  by_window ([g122p1, g122p8] : List (Rule (edge g122))).get 18 2 7 (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 27 :=
  combine_pieces g121 g122 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 16 (by exact @boundg122) (by exact @boundg6) (by decide) (by decide)

def g118p1 : Rule (edge g118) :=
  labelled_rule g118 g4 g121 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 27 (by exact @boundg4) (by exact @boundg121) (by decide) (by decide)

theorem targetg118at40 : Universal (edge g118) 40 :=
  by_window ([g118p12, g118p1] : List (Rule (edge g118))).get 40 0 20 (by decide) (by decide)

theorem cell6s0 : Universal (Tree (edge g0) 2 6 false) 40 :=
  SingleCatalog.placed _ g118 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17, 18]).get) ([19, 20, 21]).get) false
    (by decide) (by decide) (by exact @targetg118at40) (by decide)

def g125 : Edges 22 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (12,18), (19,12), (19,20), (19,21)]

def g125p12 : Rule (edge g125) :=
  labelled_rule g125 g27 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg27) (by exact @boundg119) (by decide) (by decide)

def g126 : Edges 21 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (11,17), (18,11), (18,19), (18,20)]

def g127 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,1), (8,9), (8,10)]

def g127p1 : Rule (edge g127) :=
  labelled_rule g127 g27 g123 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg27) (by exact @boundg123) (by decide) (by decide)

def g128 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]

theorem boundg128 : Universal (edge g128) 14 :=
  combine_pieces g128 g124 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    14 2 (by exact @boundg124) (by exact @boundg19) (by decide) (by decide)

def g127p8 : Rule (edge g127) :=
  labelled_rule g127 g4 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg128) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 18 :=
  by_window ([g127p1, g127p8] : List (Rule (edge g127))).get 18 0 7 (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 27 :=
  combine_pieces g126 g127 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 16 (by exact @boundg127) (by exact @boundg6) (by decide) (by decide)

def g125p1 : Rule (edge g125) :=
  labelled_rule g125 g4 g126 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 27 (by exact @boundg4) (by exact @boundg126) (by decide) (by decide)

theorem targetg125at40 : Universal (edge g125) 40 :=
  by_window ([g125p12, g125p1] : List (Rule (edge g125))).get 40 0 20 (by decide) (by decide)

theorem cell6s1 : Universal (Tree (edge g0) 2 6 true) 40 :=
  SingleCatalog.placed _ g125 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17, 18]).get) ([19, 20, 21]).get) false
    (by decide) (by decide) (by exact @targetg125at40) (by decide)

def g129 : Edges 23 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (12,18), (12,19), (20,12), (21,20), (22,20)]

def g130 : Edges 19 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7)]

theorem boundg130 : Universal (edge g130) 20 :=
  combine_pieces g130 g0 g123 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @boundg0) (by exact @boundg123) (by decide) (by decide)

def g129p12 : Rule (edge g129) :=
  labelled_rule g129 g10 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg10) (by exact @boundg130) (by decide) (by decide)

def g131 : Edges 22 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (11,17), (11,18), (19,11), (20,19), (21,19)]

def g132 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (9,1), (10,9), (11,9)]

def g133 : Edges 8 := []

theorem boundg133 : Universal (edge g133) 8 :=
  LeafCertificates.relabel g133 PendantCases.g116 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg116) (by decide)

def g132p1 : Rule (edge g132) :=
  labelled_rule g132 g10 g133 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg10) (by exact @boundg133) (by decide) (by decide)

def g134 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8)]

theorem boundg134 : Universal (edge g134) 16 :=
  LeafCertificates.relabel g134 PendantCases.g119 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PendantCases.boundg119) (by decide)

def g132p9 : Rule (edge g132) :=
  labelled_rule g132 g19 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 16 (by exact @boundg19) (by exact @boundg134) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 20 :=
  by_window ([g132p1, g132p9] : List (Rule (edge g132))).get 20 2 8 (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 28 :=
  combine_pieces g131 g132 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 16 (by exact @boundg132) (by exact @boundg6) (by decide) (by decide)

def g129p1 : Rule (edge g129) :=
  labelled_rule g129 g4 g131 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20), .inr (.inl 21)]).get
    0 28 (by exact @boundg4) (by exact @boundg131) (by decide) (by decide)

theorem targetg129at42 : Universal (edge g129) 42 :=
  by_window ([g129p12, g129p1] : List (Rule (edge g129))).get 42 0 20 (by decide) (by decide)

theorem cell7s0 : Universal (Tree (edge g0) 2 7 false) 42 :=
  SingleCatalog.placed _ g129 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17, 18, 19]).get) ([20, 21, 22]).get) false
    (by decide) (by decide) (by exact @targetg129at42) (by decide)

def g135 : Edges 23 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (12,18), (12,19), (20,12), (20,21), (20,22)]

def g135p12 : Rule (edge g135) :=
  labelled_rule g135 g27 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg27) (by exact @boundg130) (by decide) (by decide)

def g136 : Edges 22 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (11,17), (11,18), (19,11), (19,20), (19,21)]

def g137 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (9,1), (9,10), (9,11)]

def g137p1 : Rule (edge g137) :=
  labelled_rule g137 g27 g133 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg27) (by exact @boundg133) (by decide) (by decide)

def g138 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8)]

theorem boundg138 : Universal (edge g138) 16 :=
  combine_pieces g138 g134 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    16 2 (by exact @boundg134) (by exact @boundg19) (by decide) (by decide)

def g137p9 : Rule (edge g137) :=
  labelled_rule g137 g4 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg138) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 20 :=
  by_window ([g137p1, g137p9] : List (Rule (edge g137))).get 20 0 8 (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 28 :=
  combine_pieces g136 g137 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 16 (by exact @boundg137) (by exact @boundg6) (by decide) (by decide)

def g135p1 : Rule (edge g135) :=
  labelled_rule g135 g4 g136 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20), .inr (.inl 21)]).get
    0 28 (by exact @boundg4) (by exact @boundg136) (by decide) (by decide)

theorem targetg135at42 : Universal (edge g135) 42 :=
  by_window ([g135p12, g135p1] : List (Rule (edge g135))).get 42 0 20 (by decide) (by decide)

theorem cell7s1 : Universal (Tree (edge g0) 2 7 true) 42 :=
  SingleCatalog.placed _ g135 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17, 18, 19]).get) ([20, 21, 22]).get) false
    (by decide) (by decide) (by exact @targetg135at42) (by decide)

open ForkSavingsGroup2

theorem all_counts (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) :
    Universal (Labelled (edge site038.base) site038.pivot site038.outgoing site038.leaves q s t) (28+2*t) := by
  intro V _ R ht room
  by_cases large : 8 ≤ t
  · exact site038.saveTwo q s t large R ht room
  apply catalogue_map (edge site038.base) site038.pivot site038.outgoing (edge g0) 2
    site038Labels site038.leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q s t _ _ R ht room
  intro U _ S law size
  have small : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases s
  · exact cell0s0 S law size
  · exact cell0s1 S law size
  · exact cell1s0 S law size
  · exact cell1s1 S law size
  · exact cell2s0 S law size
  · exact cell2s1 S law size
  · exact cell3s0 S law size
  · exact cell3s1 S law size
  · exact cell4s0 S law size
  · exact cell4s1 S law size
  · exact cell5s0 S law size
  · exact cell5s1 S law size
  · exact cell6s0 S law size
  · exact cell6s1 S law size
  · exact cell7s0 S law size
  · exact cell7s1 S law size

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavings.Pilot38
