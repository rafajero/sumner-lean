import Sumner_ForkSavingsGroup2
import Sumner_SingleCatalog

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavings.Pilot40
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open ForkSavings

def g0 : Edges 12 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7)]

def g1 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (14,13), (15,13)]

def g2 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,13), (13,14), (13,15)]

def targetg1at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g3 : Edges 1 := []

theorem boundg3 : Universal (edge g3) 1 :=
  LeafCertificates.relabel g3 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg1at28mid : PortOrder.Middle (edge g2) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g2) targetg1at28grade 28 12 15 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g2) (edge g3) targetg1at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g4 : Edges 0 := []

def g5 : Edges 15 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (13,12), (14,12)]

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g6 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g7 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

def g8 : Edges 9 := [(1,0), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g9 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,2)]

def g10 : Edges 2 := []

theorem boundg9 : Universal (edge g9) 10 :=
  LeafCertificates.relabel g9 PendantCorners09.g54 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg54) (by decide)

theorem boundg10 : Universal (edge g10) 2 :=
  LeafCertificates.relabel g10 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg8 : Universal (edge g8) 10 :=
  combine_pieces g8 g9 g10 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g6p2 : Rule (edge g6) :=
  labelled_rule g6 g4 g8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

def g11 : Edges 4 := []

def g12 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg11 : Universal (edge g11) 4 :=
  LeafCertificates.relabel g11 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg12 : Universal (edge g12) 7 :=
  LeafCertificates.relabel g12 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g6p5 : Rule (edge g6) :=
  labelled_rule g6 g11 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 14 :=
  by_window ([g6p2, g6p5] : List (Rule (edge g6))).get 14 0 7 (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 6 :=
  LeafCertificates.relabel g7 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg5 : Universal (edge g5) 16 :=
  combine_pieces g5 g6 g7 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 6 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g1p1 : Rule (edge g1) :=
  labelled_rule g1 g4 g5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g13 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (12,11), (13,12), (14,12)]

def g14 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g15 : Edges 4 := [(1,0), (2,1), (3,1)]

def g16 : Edges 10 := [(1,0), (2,0), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g17 : Edges 8 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,3), (7,3)]

theorem boundg17 : Universal (edge g17) 12 :=
  LeafCertificates.relabel g17 PendantCases.g56 ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

theorem boundg16 : Universal (edge g16) 12 :=
  combine_pieces g16 g17 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg17) (by exact @boundg10) (by decide) (by decide)

def g14p3 : Rule (edge g14) :=
  labelled_rule g14 g4 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg16) (by decide) (by decide)

def g18 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g19 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg19 : Universal (edge g19) 5 :=
  PortSmall.certified g19 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g18p4 : Rule (edge g18) :=
  labelled_rule g18 g19 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg19) (by exact @boundg4) (by decide) (by decide)

def g20 : Edges 3 := [(0,1), (0,2)]

def g21 : Edges 2 := [(1,0)]

theorem boundg20 : Universal (edge g20) 4 :=
  LeafCertificates.relabel g20 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg21 : Universal (edge g21) 2 :=
  LeafCertificates.relabel g21 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g18p2 : Rule (edge g18) :=
  labelled_rule g18 g20 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  by_window ([g18p4, g18p2] : List (Rule (edge g18))).get 8 4 0 (by decide) (by decide)

def g14p6 : Rule (edge g14) :=
  labelled_rule g14 g11 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg11) (by exact @boundg18) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 16 :=
  by_window ([g14p3, g14p6] : List (Rule (edge g14))).get 16 0 8 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 5 :=
  LeafCertificates.relabel g15 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg13 : Universal (edge g13) 16 :=
  combine_pieces g13 g14 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 5 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g1p2 : Rule (edge g1) :=
  labelled_rule g1 g13 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg13) (by exact @boundg4) (by decide) (by decide)

theorem targetg1at28 : Universal (edge g1) 28 :=
  ScoreSeed.by_scores ([g1p1, g1p2] : List (Rule (edge g1))).get 28 12 15 (by decide) (PortOrder.turn_middle (D:=edge g1) (E:=edge g2) (by decide) targetg1at28mid (by decide))

theorem cell0s0 : Universal (Tree (edge g0) 2 0 false) 28 :=
  SingleCatalog.placed _ g1 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg1at28) (by decide)

def g22 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (13,14), (13,15)]

def g23 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,13), (14,13), (15,13)]

def targetg22at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg22at28mid : PortOrder.Middle (edge g23) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g23) targetg22at28grade 28 11 16 {7}
    [(0,7,false,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (13,12,true,0), (14,13,false,0), (15,13,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g23) (edge g3) targetg22at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g24 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

def g25 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g26 : Edges 10 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,6), (7,8), (7,9)]

theorem boundg25 : Universal (edge g25) 8 :=
  LeafCertificates.relabel g25 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g27 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

def g28 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 g18 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg18) (by decide)

theorem boundg28 : Universal (edge g28) 6 :=
  LeafCertificates.relabel g28 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg26 : Universal (edge g26) 12 :=
  combine_pieces g26 g27 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg27) (by exact @boundg28) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 17 :=
  combine_pieces g24 g25 g26 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g24 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg24) (by exact @boundg4) (by decide) (by decide)

def g29 : Edges 15 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

theorem boundg29 : Universal (edge g29) 17 :=
  combine_pieces g29 g6 g12 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 7 (by exact @boundg6) (by exact @boundg12) (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g4 g29 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg29) (by decide) (by decide)

theorem targetg22at28 : Universal (edge g22) 28 :=
  ScoreSeed.by_scores ([g22p0, g22p1] : List (Rule (edge g22))).get 28 11 16 (by decide) (PortOrder.turn_middle (D:=edge g22) (E:=edge g23) (by decide) targetg22at28mid (by decide))

theorem cell0s1 : Universal (Tree (edge g0) 2 0 true) 28 :=
  SingleCatalog.placed _ g22 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg22at28) (by decide)

def g30 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g31 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,14), (13,12), (14,15), (14,16)]

def targetg30at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg30at30mid : PortOrder.Middle (edge g31) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) targetg30at30grade 30 12 16 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (13,12,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g3) targetg30at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g32 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g33 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g34 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g35 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg35 : Universal (edge g35) 4 :=
  LeafCertificates.relabel g35 PortBatch.g8 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g34p4 : Rule (edge g34) :=
  labelled_rule g34 g10 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg10) (by exact @boundg35) (by decide) (by decide)

def g36 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (5,4)]

def g37 : Edges 3 := [(0,1)]

theorem boundg37 : Universal (edge g37) 3 :=
  LeafCertificates.relabel g37 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g21 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg21) (by exact @boundg37) (by decide) (by decide)

def g36p4 : Rule (edge g36) :=
  labelled_rule g36 g3 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg3) (by exact @boundg35) (by decide) (by decide)

def g38 : Edges 5 := [(0,1), (2,1), (2,3), (4,2)]

theorem boundg38 : Universal (edge g38) 5 :=
  LeafCertificates.relabel g38 PortBatch.g314 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g36p5 : Rule (edge g36) :=
  labelled_rule g36 g4 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg38) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 6 :=
  by_window ([g36p2, g36p4, g36p5] : List (Rule (edge g36))).get 6 0 3 (by decide) (by decide)

def g34p5 : Rule (edge g34) :=
  labelled_rule g34 g4 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg36) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 8 :=
  by_window ([g34p4, g34p5] : List (Rule (edge g34))).get 8 0 4 (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 12 :=
  combine_pieces g33 g28 g34 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg28) (by exact @boundg34) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 17 :=
  combine_pieces g32 g25 g33 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg25) (by exact @boundg33) (by decide) (by decide)

def g30p0 : Rule (edge g30) :=
  labelled_rule g30 g32 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg32) (by exact @boundg4) (by decide) (by decide)

def g39 : Edges 16 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g40 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg40 : Universal (edge g40) 8 :=
  LeafCertificates.relabel g40 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg39 : Universal (edge g39) 18 :=
  combine_pieces g39 g6 g40 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 8 (by exact @boundg6) (by exact @boundg40) (by decide) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g4 g39 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg39) (by decide) (by decide)

theorem targetg30at30 : Universal (edge g30) 30 :=
  ScoreSeed.by_scores ([g30p0, g30p1] : List (Rule (edge g30))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g30) (E:=edge g31) (by decide) targetg30at30mid (by decide))

theorem cell1s0 : Universal (Tree (edge g0) 2 1 false) 30 :=
  SingleCatalog.placed _ g30 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg30at30) (by decide)

def g41 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g42 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,14), (13,12), (15,14), (16,14)]

def targetg41at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg41at30mid : PortOrder.Middle (edge g42) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g42) targetg41at30grade 30 12 17 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g42) (edge g3) targetg41at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g43 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g44 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g45 : Edges 9 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4), (8,4)]

def g46 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg46 : Universal (edge g46) 6 :=
  LeafCertificates.relabel g46 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g44p4 : Rule (edge g44) :=
  labelled_rule g44 g4 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg46) (by decide) (by decide)

def g44p2 : Rule (edge g44) :=
  labelled_rule g44 g20 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg20) (by exact @boundg37) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 10 :=
  by_window ([g44p4, g44p2] : List (Rule (edge g44))).get 10 0 3 (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 11 :=
  LeafCertificates.relabel g45 PendantCorners06.g112 ([6, 0, 7, 8, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg112) (by decide)

theorem boundg43 : Universal (edge g43) 18 :=
  combine_pieces g43 g44 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg44) (by exact @boundg45) (by decide) (by decide)

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g43 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg43) (by exact @boundg4) (by decide) (by decide)

def g47 : Edges 16 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g48 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg48 : Universal (edge g48) 8 :=
  LeafCertificates.relabel g48 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg47 : Universal (edge g47) 18 :=
  combine_pieces g47 g6 g48 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 8 (by exact @boundg6) (by exact @boundg48) (by decide) (by decide)

def g41p1 : Rule (edge g41) :=
  labelled_rule g41 g4 g47 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg47) (by decide) (by decide)

theorem targetg41at30 : Universal (edge g41) 30 :=
  ScoreSeed.by_scores ([g41p0, g41p1] : List (Rule (edge g41))).get 30 12 17 (by decide) (PortOrder.turn_middle (D:=edge g41) (E:=edge g42) (by decide) targetg41at30mid (by decide))

theorem cell1s1 : Universal (Tree (edge g0) 2 1 true) 30 :=
  SingleCatalog.placed _ g41 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg41at30) (by decide)

def g49 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g50 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle0grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g50) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g50) middle0grade 32 12 18 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (15,12,true,0), (13,12,false,0), (16,15,true,0), (17,15,true,0), (14,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g50) (edge g3) middle0grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g51 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g52 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g53 : Edges 3 := [(1,0), (2,0)]

def g54 : Edges 4 := [(0,1)]

theorem boundg53 : Universal (edge g53) 4 :=
  LeafCertificates.relabel g53 g20 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg54 : Universal (edge g54) 4 :=
  LeafCertificates.relabel g54 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g52p2 : Rule (edge g52) :=
  labelled_rule g52 g53 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg53) (by exact @boundg54) (by decide) (by decide)

def g55 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg55 : Universal (edge g55) 8 :=
  LeafCertificates.relabel g55 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g52p5 : Rule (edge g52) :=
  labelled_rule g52 g10 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg10) (by exact @boundg55) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 12 :=
  by_window ([g52p2, g52p5] : List (Rule (edge g52))).get 12 2 4 (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 19 :=
  combine_pieces g51 g52 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg52) (by exact @boundg45) (by decide) (by decide)

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g51 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg51) (by exact @boundg4) (by decide) (by decide)

def g56 : Edges 17 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g57 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

theorem boundg57 : Universal (edge g57) 10 :=
  LeafCertificates.relabel g57 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg56 : Universal (edge g56) 20 :=
  combine_pieces g56 g6 g57 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 10 (by exact @boundg6) (by exact @boundg57) (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g4 g56 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg56) (by decide) (by decide)

theorem fixedcase40t2s0 : Universal (edge g49) 32 :=
  ScoreSeed.by_scores ([g49p0, g49p1] : List (Rule (edge g49))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g49) (E:=edge g50) (by decide) middle0 (by decide))

theorem cell2s0 : Universal (Tree (edge g0) 2 2 false) 32 :=
  SingleCatalog.placed _ g49 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @fixedcase40t2s0) (by decide)

def g58 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g59 : Edges 18 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle1grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g59) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) middle1grade 32 12 18 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g3) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g60 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g61 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g61p2 : Rule (edge g61) :=
  labelled_rule g61 g20 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg20) (by exact @boundg54) (by decide) (by decide)

def g62 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg62 : Universal (edge g62) 8 :=
  LeafCertificates.relabel g62 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g61p5 : Rule (edge g61) :=
  labelled_rule g61 g4 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg62) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 12 :=
  by_window ([g61p2, g61p5] : List (Rule (edge g61))).get 12 0 4 (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 19 :=
  combine_pieces g60 g61 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg61) (by exact @boundg45) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g60 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg60) (by exact @boundg4) (by decide) (by decide)

def g63 : Edges 17 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g64 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg64 : Universal (edge g64) 10 :=
  LeafCertificates.relabel g64 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg63 : Universal (edge g63) 20 :=
  combine_pieces g63 g6 g64 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 10 (by exact @boundg6) (by exact @boundg64) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g4 g63 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg63) (by decide) (by decide)

theorem fixedcase40t2s1 : Universal (edge g58) 32 :=
  ScoreSeed.by_scores ([g58p0, g58p1] : List (Rule (edge g58))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g58) (E:=edge g59) (by decide) middle1 (by decide))

theorem cell2s1 : Universal (Tree (edge g0) 2 2 true) 32 :=
  SingleCatalog.placed _ g58 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @fixedcase40t2s1) (by decide)

def g65 : Edges 19 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (16,12), (17,16), (18,16)]

def targetg65at34grade : Fin 19 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0]).get

theorem targetg65at34mid : PortOrder.Middle (edge g65) 34 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g65) targetg65at34grade 34 14 19 {12}
    [(2,12,true,0), (16,12,false,0), (1,2,false,0), (17,16,false,0), (18,16,false,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,true,0), (6,4,true,0), (11,7,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g65) (edge g3) targetg65at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g66 : Edges 18 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (15,11), (16,15), (17,15)]

def g67 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (7,6), (8,6)]

def g68 : Edges 5 := [(0,1)]

theorem boundg68 : Universal (edge g68) 5 :=
  LeafCertificates.relabel g68 PortPilot.g4 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg4) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g53 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg53) (by exact @boundg68) (by decide) (by decide)

def g69 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg69 : Universal (edge g69) 10 :=
  LeafCertificates.relabel g69 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

def g67p6 : Rule (edge g67) :=
  labelled_rule g67 g10 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg10) (by exact @boundg69) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 14 :=
  by_window ([g67p2, g67p6] : List (Rule (edge g67))).get 14 2 5 (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 20 :=
  combine_pieces g66 g67 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @boundg67) (by exact @boundg45) (by decide) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g66 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @boundg66) (by exact @boundg4) (by decide) (by decide)

def g70 : Edges 18 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (15,11), (16,15), (17,15)]

def g71 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,5), (7,5)]

theorem boundg71 : Universal (edge g71) 12 :=
  LeafCertificates.relabel g71 PortBatch.g837 ([2, 1, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg70 : Universal (edge g70) 22 :=
  combine_pieces g70 g6 g71 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    14 12 (by exact @boundg6) (by exact @boundg71) (by decide) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g4 g70 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @boundg4) (by exact @boundg70) (by decide) (by decide)

def g72 : Edges 15 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7)]

def g73 : Edges 3 := []

def g74 : Edges 11 := [(1,0), (1,2), (3,0), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g75 : Edges 9 := [(1,0), (1,2), (3,0), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g76 : Edges 8 := [(0,1), (4,3), (5,3), (6,3), (7,3)]

theorem boundg76 : Universal (edge g76) 8 :=
  LeafCertificates.relabel g76 PortBatch.g528 ([1, 0, 7, 3, 2, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg528) (by decide)

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g76 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg76) (by exact @boundg4) (by decide) (by decide)

def g77 : Edges 4 := [(1,0), (1,2), (3,0)]

theorem boundg77 : Universal (edge g77) 4 :=
  LeafCertificates.relabel g77 g35 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @boundg35) (by decide)

def g75p4 : Rule (edge g75) :=
  labelled_rule g75 g11 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @boundg11) (by exact @boundg77) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 12 :=
  by_window ([g75p0, g75p4] : List (Rule (edge g75))).get 12 4 0 (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 12 :=
  combine_pieces g74 g75 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg75) (by exact @boundg10) (by decide) (by decide)

def g0p4 : Rule (edge g0) :=
  labelled_rule g0 g4 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg74) (by decide) (by decide)

def g78 : Edges 7 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6)]

def g79 : Edges 6 := [(1,0), (1,2), (3,0)]

theorem boundg79 : Universal (edge g79) 6 :=
  LeafCertificates.relabel g79 g46 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @boundg46) (by decide)

def g78p4 : Rule (edge g78) :=
  labelled_rule g78 g4 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg79) (by decide) (by decide)

def g80 : Edges 3 := [(1,0), (1,2)]

theorem boundg80 : Universal (edge g80) 4 :=
  LeafCertificates.relabel g80 g53 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg53) (by decide)

def g78p3 : Rule (edge g78) :=
  labelled_rule g78 g20 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg20) (by exact @boundg80) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 10 :=
  by_window ([g78p4, g78p3] : List (Rule (edge g78))).get 10 0 4 (by decide) (by decide)

def g0p7 : Rule (edge g0) :=
  labelled_rule g0 g11 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @boundg11) (by exact @boundg78) (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 20 :=
  by_window ([g0p4, g0p7] : List (Rule (edge g0))).get 20 0 10 (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 3 :=
  LeafCertificates.relabel g73 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg72 : Universal (edge g72) 20 :=
  combine_pieces g72 g0 g73 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    20 3 (by exact @boundg0) (by exact @boundg73) (by decide) (by decide)

def g65p12 : Rule (edge g65) :=
  labelled_rule g65 g53 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg53) (by exact @boundg72) (by decide) (by decide)

theorem targetg65at34 : Universal (edge g65) 34 :=
  ScoreSeed.by_scores ([g65p0, g65p1, g65p12] : List (Rule (edge g65))).get 34 14 19 (by decide) targetg65at34mid

theorem cell3s0 : Universal (Tree (edge g0) 2 3 false) 34 :=
  SingleCatalog.placed _ g65 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false
    (by decide) (by decide) (by exact @targetg65at34) (by decide)

def g81 : Edges 19 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (16,12), (16,17), (16,18)]

def targetg81at34grade : Fin 19 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0]).get

theorem targetg81at34mid : PortOrder.Middle (edge g81) 34 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g81) targetg81at34grade 34 14 19 {12}
    [(2,12,true,0), (16,12,false,0), (1,2,false,0), (17,16,true,0), (18,16,true,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,true,0), (6,4,true,0), (11,7,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g81) (edge g3) targetg81at34grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g82 : Edges 18 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (15,11), (15,16), (15,17)]

def g83 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,2), (6,7), (6,8)]

def g83p2 : Rule (edge g83) :=
  labelled_rule g83 g20 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg20) (by exact @boundg68) (by decide) (by decide)

def g84 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5)]

theorem boundg84 : Universal (edge g84) 10 :=
  combine_pieces g84 g69 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    10 2 (by exact @boundg69) (by exact @boundg10) (by decide) (by decide)

def g83p6 : Rule (edge g83) :=
  labelled_rule g83 g4 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg84) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 14 :=
  by_window ([g83p2, g83p6] : List (Rule (edge g83))).get 14 0 5 (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 20 :=
  combine_pieces g82 g83 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @boundg83) (by exact @boundg45) (by decide) (by decide)

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g82 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @boundg82) (by exact @boundg4) (by decide) (by decide)

def g85 : Edges 18 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (15,11), (15,16), (15,17)]

def g86 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,1), (5,6), (5,7)]

theorem boundg86 : Universal (edge g86) 12 :=
  LeafCertificates.relabel g86 g17 ([4, 3, 5, 6, 7, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg85 : Universal (edge g85) 22 :=
  combine_pieces g85 g6 g86 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    14 12 (by exact @boundg6) (by exact @boundg86) (by decide) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g4 g85 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @boundg4) (by exact @boundg85) (by decide) (by decide)

def g81p12 : Rule (edge g81) :=
  labelled_rule g81 g20 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg20) (by exact @boundg72) (by decide) (by decide)

theorem targetg81at34 : Universal (edge g81) 34 :=
  ScoreSeed.by_scores ([g81p0, g81p1, g81p12] : List (Rule (edge g81))).get 34 14 19 (by decide) targetg81at34mid

theorem cell3s1 : Universal (Tree (edge g0) 2 3 true) 34 :=
  SingleCatalog.placed _ g81 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) ([16, 17, 18]).get) false
    (by decide) (by decide) (by exact @targetg81at34) (by decide)

def g87 : Edges 20 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (17,12), (18,17), (19,17)]

def targetg87at36grade : Fin 20 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg87at36mid : PortOrder.Middle (edge g87) 36 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g87) targetg87at36grade 36 15 19 {12}
    [(2,12,true,0), (13,12,true,0), (14,12,true,0), (17,12,false,0), (1,2,false,0), (18,17,false,0), (19,17,false,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,false,0), (9,7,false,0), (5,4,true,0), (6,4,true,0), (10,7,false,0), (11,7,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g87) (edge g3) targetg87at36grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g88 : Edges 19 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (16,11), (17,16), (18,16)]

def g89 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,2), (8,7), (9,7)]

theorem boundg89 : Universal (edge g89) 16 :=
  LeafCertificates.relabel g89 PendantCorners07.g20 ([3, 2, 1, 4, 5, 6, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg20) (by decide)

theorem boundg88 : Universal (edge g88) 21 :=
  combine_pieces g88 g89 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @boundg89) (by exact @boundg45) (by decide) (by decide)

def g87p0 : Rule (edge g87) :=
  labelled_rule g87 g88 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @boundg88) (by exact @boundg4) (by decide) (by decide)

def g90 : Edges 19 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (16,11), (17,16), (18,16)]

def g91 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,1), (7,6), (8,6)]

theorem boundg91 : Universal (edge g91) 14 :=
  LeafCertificates.relabel g91 PendantCorners59.g47 ([2, 1, 3, 4, 5, 6, 0, 7, 8]).get false (by decide) (by decide) (by exact @PendantCorners59.boundg47) (by decide)

theorem boundg90 : Universal (edge g90) 23 :=
  combine_pieces g90 g91 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 14 (by exact @boundg91) (by exact @boundg6) (by decide) (by decide)

def g87p1 : Rule (edge g87) :=
  labelled_rule g87 g4 g90 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @boundg4) (by exact @boundg90) (by decide) (by decide)

def g92 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7)]

theorem boundg92 : Universal (edge g92) 20 :=
  combine_pieces g92 g0 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @boundg0) (by exact @boundg11) (by decide) (by decide)

def g87p12 : Rule (edge g87) :=
  labelled_rule g87 g53 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg53) (by exact @boundg92) (by decide) (by decide)

theorem targetg87at36 : Universal (edge g87) 36 :=
  ScoreSeed.by_scores ([g87p0, g87p1, g87p12] : List (Rule (edge g87))).get 36 15 19 (by decide) targetg87at36mid

theorem cell4s0 : Universal (Tree (edge g0) 2 4 false) 36 :=
  SingleCatalog.placed _ g87 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16]).get) ([17, 18, 19]).get) false
    (by decide) (by decide) (by exact @targetg87at36) (by decide)

def g93 : Edges 20 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (17,12), (17,18), (17,19)]

def targetg93at36grade : Fin 20 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg93at36mid : PortOrder.Middle (edge g93) 36 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g93) targetg93at36grade 36 15 19 {12}
    [(2,12,true,0), (13,12,true,0), (14,12,true,0), (17,12,false,0), (1,2,false,0), (18,17,true,0), (19,17,true,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,false,0), (9,7,false,0), (5,4,true,0), (6,4,true,0), (10,7,false,0), (11,7,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g93) (edge g3) targetg93at36grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g94 : Edges 19 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (16,11), (16,17), (16,18)]

def g95 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,2), (7,8), (7,9)]

def g96 : Edges 6 := [(0,1)]

theorem boundg96 : Universal (edge g96) 6 :=
  LeafCertificates.relabel g96 PortBatch.g508 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def g95p2 : Rule (edge g95) :=
  labelled_rule g95 g20 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg20) (by exact @boundg96) (by decide) (by decide)

def g97 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6)]

def g98 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6)]

theorem boundg98 : Universal (edge g98) 12 :=
  LeafCertificates.relabel g98 PendantCases.g80 ([2, 1, 0, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg80) (by decide)

theorem boundg97 : Universal (edge g97) 12 :=
  combine_pieces g97 g98 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    12 2 (by exact @boundg98) (by exact @boundg10) (by decide) (by decide)

def g95p7 : Rule (edge g95) :=
  labelled_rule g95 g4 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg97) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 16 :=
  by_window ([g95p2, g95p7] : List (Rule (edge g95))).get 16 0 6 (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 21 :=
  combine_pieces g94 g95 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @boundg95) (by exact @boundg45) (by decide) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g94 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @boundg94) (by exact @boundg4) (by decide) (by decide)

def g99 : Edges 19 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (16,11), (16,17), (16,18)]

def g100 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,1), (6,7), (6,8)]

def g101 : Edges 5 := []

theorem boundg101 : Universal (edge g101) 5 :=
  LeafCertificates.relabel g101 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g100p1 : Rule (edge g100) :=
  labelled_rule g100 g20 g101 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg20) (by exact @boundg101) (by decide) (by decide)

def g102 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (1,5)]

theorem boundg102 : Universal (edge g102) 10 :=
  LeafCertificates.relabel g102 PendantCorners21.g21 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners21.boundg21) (by decide)

def g100p6 : Rule (edge g100) :=
  labelled_rule g100 g4 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg102) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 14 :=
  by_window ([g100p1, g100p6] : List (Rule (edge g100))).get 14 0 5 (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 23 :=
  combine_pieces g99 g100 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 14 (by exact @boundg100) (by exact @boundg6) (by decide) (by decide)

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g4 g99 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @boundg4) (by exact @boundg99) (by decide) (by decide)

def g93p12 : Rule (edge g93) :=
  labelled_rule g93 g20 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg20) (by exact @boundg92) (by decide) (by decide)

theorem targetg93at36 : Universal (edge g93) 36 :=
  ScoreSeed.by_scores ([g93p0, g93p1, g93p12] : List (Rule (edge g93))).get 36 15 19 (by decide) targetg93at36mid

theorem cell4s1 : Universal (Tree (edge g0) 2 4 true) 36 :=
  SingleCatalog.placed _ g93 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16]).get) ([17, 18, 19]).get) false
    (by decide) (by decide) (by exact @targetg93at36) (by decide)

def g103 : Edges 21 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (18,12), (19,18), (20,18)]

def targetg103at38grade : Fin 21 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg103at38mid : PortOrder.Middle (edge g103) 38 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g103) targetg103at38grade 38 16 19 {12}
    [(2,12,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (18,12,false,0), (1,2,false,0), (19,18,false,0), (20,18,false,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,false,0), (5,4,true,0), (6,4,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g103) (edge g3) targetg103at38grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g104 : Edges 20 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (17,11), (18,17), (19,17)]

def g105 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (9,8), (10,8)]

def g106 : Edges 7 := [(0,1)]

def g107 : Edges 2 := [(0,1)]

theorem boundg107 : Universal (edge g107) 2 :=
  LeafCertificates.relabel g107 g21 ([1, 0]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg106 : Universal (edge g106) 7 :=
  combine_pieces g106 g107 g101 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    2 5 (by exact @boundg107) (by exact @boundg101) (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g53 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg53) (by exact @boundg106) (by decide) (by decide)

def g108 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7)]

def g108p2 : Rule (edge g108) :=
  labelled_rule g108 g4 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg106) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 14 :=
  by_window ([g108p2] : List (Rule (edge g108))).get 14 0 7 (by decide) (by decide)

def g105p8 : Rule (edge g105) :=
  labelled_rule g105 g10 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg10) (by exact @boundg108) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 18 :=
  by_window ([g105p2, g105p8] : List (Rule (edge g105))).get 18 2 7 (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 22 :=
  combine_pieces g104 g105 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @boundg105) (by exact @boundg45) (by decide) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g104 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @boundg104) (by exact @boundg4) (by decide) (by decide)

def g109 : Edges 20 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (17,11), (18,17), (19,17)]

def g110 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (8,7), (9,7)]

theorem boundg110 : Universal (edge g110) 16 :=
  LeafCertificates.relabel g110 PendantCorners59.g30 ([2, 1, 3, 4, 5, 6, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @PendantCorners59.boundg30) (by decide)

theorem boundg109 : Universal (edge g109) 24 :=
  combine_pieces g109 g110 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 14 (by exact @boundg110) (by exact @boundg6) (by decide) (by decide)

def g103p1 : Rule (edge g103) :=
  labelled_rule g103 g4 g109 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 24 (by exact @boundg4) (by exact @boundg109) (by decide) (by decide)

def g111 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7)]

theorem boundg111 : Universal (edge g111) 20 :=
  combine_pieces g111 g0 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @boundg0) (by exact @boundg101) (by decide) (by decide)

def g103p12 : Rule (edge g103) :=
  labelled_rule g103 g53 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg53) (by exact @boundg111) (by decide) (by decide)

theorem targetg103at38 : Universal (edge g103) 38 :=
  ScoreSeed.by_scores ([g103p0, g103p1, g103p12] : List (Rule (edge g103))).get 38 16 19 (by decide) targetg103at38mid

theorem cell5s0 : Universal (Tree (edge g0) 2 5 false) 38 :=
  SingleCatalog.placed _ g103 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17]).get) ([18, 19, 20]).get) false
    (by decide) (by decide) (by exact @targetg103at38) (by decide)

def g112 : Edges 21 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (18,12), (18,19), (18,20)]

def targetg112at38grade : Fin 21 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg112at38mid : PortOrder.Middle (edge g112) 38 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge g112) targetg112at38grade 38 16 19 {12}
    [(2,12,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (18,12,false,0), (1,2,false,0), (19,18,true,0), (20,18,true,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,false,0), (5,4,true,0), (6,4,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g112) (edge g3) targetg112at38grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @boundg3) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113 : Edges 20 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (17,11), (17,18), (17,19)]

def g114 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (8,9), (8,10)]

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g20 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg20) (by exact @boundg106) (by decide) (by decide)

def g115 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7)]

theorem boundg115 : Universal (edge g115) 14 :=
  combine_pieces g115 g108 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    14 2 (by exact @boundg108) (by exact @boundg10) (by decide) (by decide)

def g114p8 : Rule (edge g114) :=
  labelled_rule g114 g4 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg115) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 18 :=
  by_window ([g114p2, g114p8] : List (Rule (edge g114))).get 18 0 7 (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 22 :=
  combine_pieces g113 g114 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @boundg114) (by exact @boundg45) (by decide) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g113 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @boundg113) (by exact @boundg4) (by decide) (by decide)

def g116 : Edges 20 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (17,11), (17,18), (17,19)]

def g117 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,1), (7,8), (7,9)]

theorem boundg117 : Universal (edge g117) 16 :=
  LeafCertificates.relabel g117 PendantCases.g692 ([2, 1, 3, 4, 5, 6, 7, 0, 8, 9]).get false (by decide) (by decide) (by exact @PendantCases.boundg692) (by decide)

theorem boundg116 : Universal (edge g116) 24 :=
  combine_pieces g116 g117 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 14 (by exact @boundg117) (by exact @boundg6) (by decide) (by decide)

def g112p1 : Rule (edge g112) :=
  labelled_rule g112 g4 g116 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 24 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

def g112p12 : Rule (edge g112) :=
  labelled_rule g112 g20 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg20) (by exact @boundg111) (by decide) (by decide)

theorem targetg112at38 : Universal (edge g112) 38 :=
  ScoreSeed.by_scores ([g112p0, g112p1, g112p12] : List (Rule (edge g112))).get 38 16 19 (by decide) targetg112at38mid

theorem cell5s1 : Universal (Tree (edge g0) 2 5 true) 38 :=
  SingleCatalog.placed _ g112 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17]).get) ([18, 19, 20]).get) false
    (by decide) (by decide) (by exact @targetg112at38) (by decide)

def g118 : Edges 22 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (12,18), (19,12), (20,19), (21,19)]

def g119 : Edges 18 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7)]

def g120 : Edges 6 := []

theorem boundg120 : Universal (edge g120) 6 :=
  LeafCertificates.relabel g120 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

theorem boundg119 : Universal (edge g119) 20 :=
  combine_pieces g119 g0 g120 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @boundg0) (by exact @boundg120) (by decide) (by decide)

def g118p12 : Rule (edge g118) :=
  labelled_rule g118 g53 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg53) (by exact @boundg119) (by decide) (by decide)

def g121 : Edges 21 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (11,17), (18,11), (19,18), (20,18)]

def g122 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,1), (9,8), (10,8)]

def g123 : Edges 7 := []

theorem boundg123 : Universal (edge g123) 7 :=
  LeafCertificates.relabel g123 PortBatch.g641 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg641) (by decide)

def g122p1 : Rule (edge g122) :=
  labelled_rule g122 g53 g123 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg53) (by exact @boundg123) (by decide) (by decide)

def g124 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]

theorem boundg124 : Universal (edge g124) 14 :=
  LeafCertificates.relabel g124 PortBatch.g639 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg639) (by decide)

def g122p8 : Rule (edge g122) :=
  labelled_rule g122 g10 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg10) (by exact @boundg124) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 18 :=
  by_window ([g122p1, g122p8] : List (Rule (edge g122))).get 18 2 7 (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 25 :=
  combine_pieces g121 g122 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 14 (by exact @boundg122) (by exact @boundg6) (by decide) (by decide)

def g118p1 : Rule (edge g118) :=
  labelled_rule g118 g4 g121 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 25 (by exact @boundg4) (by exact @boundg121) (by decide) (by decide)

theorem targetg118at40 : Universal (edge g118) 40 :=
  by_window ([g118p12, g118p1] : List (Rule (edge g118))).get 40 0 20 (by decide) (by decide)

theorem cell6s0 : Universal (Tree (edge g0) 2 6 false) 40 :=
  SingleCatalog.placed _ g118 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17, 18]).get) ([19, 20, 21]).get) false
    (by decide) (by decide) (by exact @targetg118at40) (by decide)

def g125 : Edges 22 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (12,18), (19,12), (19,20), (19,21)]

def g125p12 : Rule (edge g125) :=
  labelled_rule g125 g20 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg20) (by exact @boundg119) (by decide) (by decide)

def g126 : Edges 21 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (11,17), (18,11), (18,19), (18,20)]

def g127 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (8,1), (8,9), (8,10)]

def g127p1 : Rule (edge g127) :=
  labelled_rule g127 g20 g123 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg20) (by exact @boundg123) (by decide) (by decide)

def g128 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]

theorem boundg128 : Universal (edge g128) 14 :=
  combine_pieces g128 g124 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    14 2 (by exact @boundg124) (by exact @boundg10) (by decide) (by decide)

def g127p8 : Rule (edge g127) :=
  labelled_rule g127 g4 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg128) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 18 :=
  by_window ([g127p1, g127p8] : List (Rule (edge g127))).get 18 0 7 (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 25 :=
  combine_pieces g126 g127 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 14 (by exact @boundg127) (by exact @boundg6) (by decide) (by decide)

def g125p1 : Rule (edge g125) :=
  labelled_rule g125 g4 g126 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 25 (by exact @boundg4) (by exact @boundg126) (by decide) (by decide)

theorem targetg125at40 : Universal (edge g125) 40 :=
  by_window ([g125p12, g125p1] : List (Rule (edge g125))).get 40 0 20 (by decide) (by decide)

theorem cell6s1 : Universal (Tree (edge g0) 2 6 true) 40 :=
  SingleCatalog.placed _ g125 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17, 18]).get) ([19, 20, 21]).get) false
    (by decide) (by decide) (by exact @targetg125at40) (by decide)

def g129 : Edges 23 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (12,18), (12,19), (20,12), (21,20), (22,20)]

def g130 : Edges 19 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7)]

theorem boundg130 : Universal (edge g130) 20 :=
  combine_pieces g130 g0 g123 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @boundg0) (by exact @boundg123) (by decide) (by decide)

def g129p12 : Rule (edge g129) :=
  labelled_rule g129 g53 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg53) (by exact @boundg130) (by decide) (by decide)

def g131 : Edges 22 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (11,17), (11,18), (19,11), (20,19), (21,19)]

def g132 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (9,1), (10,9), (11,9)]

def g133 : Edges 8 := []

theorem boundg133 : Universal (edge g133) 8 :=
  LeafCertificates.relabel g133 PendantCases.g116 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg116) (by decide)

def g132p1 : Rule (edge g132) :=
  labelled_rule g132 g53 g133 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg53) (by exact @boundg133) (by decide) (by decide)

def g134 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8)]

theorem boundg134 : Universal (edge g134) 16 :=
  LeafCertificates.relabel g134 PendantCases.g119 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PendantCases.boundg119) (by decide)

def g132p9 : Rule (edge g132) :=
  labelled_rule g132 g10 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 16 (by exact @boundg10) (by exact @boundg134) (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 20 :=
  by_window ([g132p1, g132p9] : List (Rule (edge g132))).get 20 2 8 (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 26 :=
  combine_pieces g131 g132 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 14 (by exact @boundg132) (by exact @boundg6) (by decide) (by decide)

def g129p1 : Rule (edge g129) :=
  labelled_rule g129 g4 g131 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20), .inr (.inl 21)]).get
    0 26 (by exact @boundg4) (by exact @boundg131) (by decide) (by decide)

theorem targetg129at42 : Universal (edge g129) 42 :=
  by_window ([g129p12, g129p1] : List (Rule (edge g129))).get 42 0 20 (by decide) (by decide)

theorem cell7s0 : Universal (Tree (edge g0) 2 7 false) 42 :=
  SingleCatalog.placed _ g129 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17, 18, 19]).get) ([20, 21, 22]).get) false
    (by decide) (by decide) (by exact @targetg129at42) (by decide)

def g135 : Edges 23 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (12,14), (12,15), (12,16), (12,17), (12,18), (12,19), (20,12), (20,21), (20,22)]

def g135p12 : Rule (edge g135) :=
  labelled_rule g135 g20 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg20) (by exact @boundg130) (by decide) (by decide)

def g136 : Edges 22 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (11,13), (11,14), (11,15), (11,16), (11,17), (11,18), (19,11), (19,20), (19,21)]

def g137 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (9,1), (9,10), (9,11)]

def g137p1 : Rule (edge g137) :=
  labelled_rule g137 g20 g133 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg20) (by exact @boundg133) (by decide) (by decide)

def g138 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8)]

theorem boundg138 : Universal (edge g138) 16 :=
  combine_pieces g138 g134 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    16 2 (by exact @boundg134) (by exact @boundg10) (by decide) (by decide)

def g137p9 : Rule (edge g137) :=
  labelled_rule g137 g4 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg138) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 20 :=
  by_window ([g137p1, g137p9] : List (Rule (edge g137))).get 20 0 8 (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 26 :=
  combine_pieces g136 g137 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 14 (by exact @boundg137) (by exact @boundg6) (by decide) (by decide)

def g135p1 : Rule (edge g135) :=
  labelled_rule g135 g4 g136 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20), .inr (.inl 21)]).get
    0 26 (by exact @boundg4) (by exact @boundg136) (by decide) (by decide)

theorem targetg135at42 : Universal (edge g135) 42 :=
  by_window ([g135p12, g135p1] : List (Rule (edge g135))).get 42 0 20 (by decide) (by decide)

theorem cell7s1 : Universal (Tree (edge g0) 2 7 true) 42 :=
  SingleCatalog.placed _ g135 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15, 16, 17, 18, 19]).get) ([20, 21, 22]).get) false
    (by decide) (by decide) (by exact @targetg135at42) (by decide)

open ForkSavingsGroup2

theorem all_counts (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) :
    Universal (Labelled (edge site040.base) site040.pivot site040.outgoing site040.leaves q s t) (28+2*t) := by
  intro V _ R ht room
  by_cases large : 8 ≤ t
  · exact site040.saveTwo q s t large R ht room
  apply catalogue_map (edge site040.base) site040.pivot site040.outgoing (edge g0) 2
    site040Labels site040.leaves (by decide) (by decide)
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

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavings.Pilot40
