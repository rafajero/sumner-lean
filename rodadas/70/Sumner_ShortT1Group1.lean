import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group1
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g1 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (9,0), (9,10), (9,11), (12,14), (13,12), (14,15), (14,16)]

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g1) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) middle0grade 30 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,false,0), (14,12,true,0), (10,9,true,0), (11,9,true,0), (15,14,true,0), (16,14,true,0), (7,6,false,0), (8,6,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 16 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8), (11,12), (13,11), (14,13), (15,13)]

def g4 : Edges 0 := []

def g5 : Edges 4 := [(0,1), (2,1), (3,1)]

def g6 : Edges 12 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g7 : Edges 4 := [(1,0), (2,0), (3,0)]

def g8 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (6,5), (7,5)]

theorem boundg7 : Universal (edge g7) 6 :=
  LeafCertificates.relabel g7 g5 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

def g9 : Edges 3 := [(0,1), (0,2)]

def g10 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg10 : Universal (edge g10) 6 :=
  LeafCertificates.relabel g10 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg8 : Universal (edge g8) 9 :=
  combine_pieces g8 g9 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 13 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 17 :=
  combine_pieces g3 g5 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g11 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,8), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g12 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g13 : Edges 3 := [(1,0), (2,0)]

noncomputable def middle1grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g12) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g12) middle1grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (11,10,false,0), (12,10,false,0), (2,1,false,0), (6,5,true,0), (7,5,true,0), (3,1,false,0), (4,1,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g12) (edge g2) middle1grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g6 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg6) (by exact @boundg4) (by decide) (by decide)

def g14 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g15 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g16 : Edges 2 := []

def g17 : Edges 3 := []

def g18 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg17 : Universal (edge g17) 3 :=
  LeafCertificates.relabel g17 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  LeafCertificates.relabel g18 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g17 g18 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g20 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 g9 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg9) (by decide)

theorem boundg20 : Universal (edge g20) 5 :=
  LeafCertificates.relabel g20 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g19p4 : Rule (edge g19) :=
  labelled_rule g19 g13 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg13) (by exact @boundg20) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 2 :=
  LeafCertificates.relabel g16 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g16 g18 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg16) (by exact @boundg18) (by decide) (by decide)

def g21 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g22 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg22 : Universal (edge g22) 5 :=
  PortSmall.certified g22 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([4, 3, 2, 0, 1]).get, ([0, 2, 1, 3, 4]).get, ([1, 4, 3, 0, 2]).get, ([4, 3, 0, 1, 2]).get, ([2, 0, 3, 1, 4]).get, ([1, 0, 2, 3, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g21p5 : Rule (edge g21) :=
  labelled_rule g21 g16 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg16) (by exact @boundg22) (by decide) (by decide)

def g23 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

def g24 : Edges 4 := [(1,0), (2,0), (2,3)]

theorem boundg24 : Universal (edge g24) 4 :=
  LeafCertificates.relabel g24 PortBatch.g8 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g23p4 : Rule (edge g23) :=
  labelled_rule g23 g16 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg16) (by exact @boundg24) (by decide) (by decide)

def g25 : Edges 6 := [(1,0), (2,0), (2,3), (4,2), (5,4)]

def g26 : Edges 2 := [(1,0)]

def g27 : Edges 3 := [(1,0)]

theorem boundg26 : Universal (edge g26) 2 :=
  LeafCertificates.relabel g26 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg27 : Universal (edge g27) 3 :=
  LeafCertificates.relabel g27 PortBatch.g117 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g26 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

def g25p4 : Rule (edge g25) :=
  labelled_rule g25 g2 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg24) (by decide) (by decide)

def g28 : Edges 5 := [(1,0), (2,0), (2,3), (4,2)]

theorem boundg28 : Universal (edge g28) 5 :=
  LeafCertificates.relabel g28 PortBatch.g314 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g25p5 : Rule (edge g25) :=
  labelled_rule g25 g4 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg28) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 6 :=
  by_window ([g25p2, g25p4, g25p5] : List (Rule (edge g25))).get 6 0 3 (by decide) (by decide)

def g23p5 : Rule (edge g23) :=
  labelled_rule g23 g4 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg25) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 8 :=
  by_window ([g23p4, g23p5] : List (Rule (edge g23))).get 8 0 4 (by decide) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g4 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  by_window ([g21p5, g21p2] : List (Rule (edge g21))).get 10 0 5 (by decide) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g4 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 12 :=
  by_window ([g19p4, g19p1, g19p2] : List (Rule (edge g19))).get 12 0 5 (by decide) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g4 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg19) (by decide) (by decide)

def g29 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg29 : Universal (edge g29) 7 :=
  LeafCertificates.relabel g29 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g15p5 : Rule (edge g15) :=
  labelled_rule g15 g13 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg13) (by exact @boundg29) (by decide) (by decide)

def g30 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg30 : Universal (edge g30) 10 :=
  LeafCertificates.relabel g30 PendantCases.g35 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

def g15p7 : Rule (edge g15) :=
  labelled_rule g15 g16 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg16) (by exact @boundg30) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 14 :=
  by_window ([g15p1, g15p2, g15p5, g15p7] : List (Rule (edge g15))).get 14 0 7 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  combine_pieces g14 g15 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g4 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

def g31 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g32 : Edges 8 := [(3,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg32 : Universal (edge g32) 8 :=
  combine_pieces g32 g18 g16 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg18) (by exact @boundg16) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g4 g32 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg32) (by decide) (by decide)

def g33 : Edges 5 := [(1,0), (1,2), (1,3)]

theorem boundg33 : Universal (edge g33) 6 :=
  LeafCertificates.relabel g33 PortBatch.g446 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g31p4 : Rule (edge g31) :=
  labelled_rule g31 g13 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg33) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 12 :=
  by_window ([g31p1, g31p4] : List (Rule (edge g31))).get 12 0 6 (by decide) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g17 g31 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg17) (by exact @boundg31) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 22 :=
  ScoreSeed.by_scores ([g12p0, g12p5, g12p1] : List (Rule (edge g12))).get 22 9 11 (by decide) middle1

theorem boundg11 : Universal (edge g11) 22 :=
  combine_pieces g11 g12 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g4 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

def g34 : Edges 13 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9)]

def g35 : Edges 12 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9)]

def g36 : Edges 12 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (9,0), (9,10), (9,11)]

noncomputable def middle2grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g36) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g36) middle2grade 20 8 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (9,0,false,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g36) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g37 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,8)]

def g38 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g39 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg39 : Universal (edge g39) 7 :=
  LeafCertificates.relabel g39 PendantCases.g477 ([4, 1, 0, 2, 3, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg477) (by decide)

def g38p5 : Rule (edge g38) :=
  labelled_rule g38 g4 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg40 : Universal (edge g40) 6 :=
  LeafCertificates.relabel g40 g7 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

def g38p1 : Rule (edge g38) :=
  labelled_rule g38 g17 g40 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg17) (by exact @boundg40) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 12 :=
  by_window ([g38p5, g38p1] : List (Rule (edge g38))).get 12 0 6 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 12 :=
  combine_pieces g37 g38 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 4 (by exact @boundg38) (by exact @boundg13) (by decide) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g4 g37 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg37) (by decide) (by decide)

def g41 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8)]

def g42 : Edges 7 := [(1,0), (2,0), (3,0), (4,5), (4,6)]

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg41 : Universal (edge g41) 12 :=
  combine_pieces g41 g5 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg5) (by exact @boundg42) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g41 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg41) (by exact @boundg4) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 20 :=
  ScoreSeed.by_scores ([g35p0, g35p1] : List (Rule (edge g35))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g35) (E:=edge g36) (by decide) middle2 (by decide))

theorem boundg34 : Universal (edge g34) 20 :=
  combine_pieces g34 g35 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

def g0p12 : Rule (edge g0) :=
  labelled_rule g0 g13 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg34) (by decide) (by decide)

theorem proofr20s0 : Universal (edge g0) 30 :=
  ScoreSeed.by_scores ([g0p1, g0p0, g0p12] : List (Rule (edge g0))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) middle0 (by decide))

theorem fixed20s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 1 false) 30 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr20s0) (by decide)

def cell20s0 : ShortWindow.Cell := ⟨20,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 2 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site020Labels ForkSavingsGroup1.site020Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed20s0)⟩

theorem fixed21s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 1 false) 30 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr20s0) (by decide)

def cell21s0 : ShortWindow.Cell := ⟨21,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 6 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site021Labels ForkSavingsGroup1.site021Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed21s0)⟩

def g43 : Edges 17 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g44 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (9,0), (9,10), (9,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle3grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g44) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g44) middle3grade 30 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,false,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g44) (edge g2) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g45 : Edges 16 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8), (11,12), (13,11), (13,14), (13,15)]

def g46 : Edges 12 := [(1,0), (2,0), (3,0), (4,5), (4,6), (7,8), (9,7), (9,10), (9,11)]

def g47 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (5,6), (5,7)]

def g48 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg48 : Universal (edge g48) 7 :=
  LeafCertificates.relabel g48 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg47 : Universal (edge g47) 9 :=
  combine_pieces g47 g48 g9 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg48) (by exact @boundg9) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 13 :=
  combine_pieces g46 g7 g47 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg7) (by exact @boundg47) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 17 :=
  combine_pieces g45 g5 g46 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg5) (by exact @boundg46) (by decide) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g45 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg45) (by exact @boundg4) (by decide) (by decide)

def g49 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,8), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g50 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (8,9), (10,8), (10,11), (10,12)]

noncomputable def middle4grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g50) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g50) middle4grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (11,10,true,0), (12,10,true,0), (2,1,false,0), (6,5,true,0), (7,5,true,0), (3,1,false,0), (4,1,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g50) (edge g2) middle4grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50p0 : Rule (edge g50) :=
  labelled_rule g50 g46 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg46) (by exact @boundg4) (by decide) (by decide)

def g51 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g52 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g53 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg53 : Universal (edge g53) 10 :=
  combine_pieces g53 g30 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg30) (by exact @boundg16) (by decide) (by decide)

def g52p7 : Rule (edge g52) :=
  labelled_rule g52 g4 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg53) (by decide) (by decide)

def g52p5 : Rule (edge g52) :=
  labelled_rule g52 g9 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg9) (by exact @boundg29) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 14 :=
  by_window ([g52p7, g52p5] : List (Rule (edge g52))).get 14 0 7 (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 14 :=
  combine_pieces g51 g52 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg52) (by exact @boundg16) (by decide) (by decide)

def g50p5 : Rule (edge g50) :=
  labelled_rule g50 g4 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg51) (by decide) (by decide)

def g54 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,5), (6,4), (6,7), (6,8)]

def g55 : Edges 8 := [(3,0), (3,4), (5,3), (5,6), (5,7)]

def g56 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg56 : Universal (edge g56) 8 :=
  LeafCertificates.relabel g56 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg55 : Universal (edge g55) 8 :=
  combine_pieces g55 g56 g16 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg56) (by exact @boundg16) (by decide) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g4 g55 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg55) (by decide) (by decide)

def g54p4 : Rule (edge g54) :=
  labelled_rule g54 g9 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg9) (by exact @boundg33) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 12 :=
  by_window ([g54p1, g54p4] : List (Rule (edge g54))).get 12 0 6 (by decide) (by decide)

def g50p1 : Rule (edge g50) :=
  labelled_rule g50 g17 g54 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg17) (by exact @boundg54) (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 22 :=
  ScoreSeed.by_scores ([g50p0, g50p5, g50p1] : List (Rule (edge g50))).get 22 9 11 (by decide) middle4

theorem boundg49 : Universal (edge g49) 22 :=
  combine_pieces g49 g50 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg50) (by exact @boundg13) (by decide) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g4 g49 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg49) (by decide) (by decide)

def g43p12 : Rule (edge g43) :=
  labelled_rule g43 g9 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg9) (by exact @boundg34) (by decide) (by decide)

theorem proofr20s1 : Universal (edge g43) 30 :=
  ScoreSeed.by_scores ([g43p1, g43p0, g43p12] : List (Rule (edge g43))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g43) (E:=edge g44) (by decide) middle3 (by decide))

theorem fixed20s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 1 true) 30 :=
  SingleCatalog.placed _ g43 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr20s1) (by decide)

def cell20s1 : ShortWindow.Cell := ⟨20,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 2 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site020Labels ForkSavingsGroup1.site020Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed20s1)⟩

theorem fixed21s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 1 true) 30 :=
  SingleCatalog.placed _ g43 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr20s1) (by decide)

def cell21s1 : ShortWindow.Cell := ⟨21,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 6 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site021Labels ForkSavingsGroup1.site021Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed21s1)⟩

def g57 : Edges 17 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g58 : Edges 17 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle5grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g58) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g58) middle5grade 30 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,false,0), (7,6,true,0), (8,6,true,0), (10,9,true,0), (11,9,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g58) (edge g2) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g59 : Edges 16 := [(0,8), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,8), (11,12), (13,11), (13,14), (13,15)]

def g60 : Edges 12 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

def g61 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

theorem boundg61 : Universal (edge g61) 9 :=
  combine_pieces g61 g48 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg48) (by exact @boundg13) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 13 :=
  combine_pieces g60 g7 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg7) (by exact @boundg61) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 17 :=
  combine_pieces g59 g5 g60 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg5) (by exact @boundg60) (by decide) (by decide)

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g59 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg59) (by exact @boundg4) (by decide) (by decide)

def g62 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (9,8), (10,8), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g63 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g64 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (6,7), (6,8)]

def g65 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (4,5)]

def g66 : Edges 6 := [(1,0), (2,1), (3,1), (4,0), (4,5)]

def g66p2 : Rule (edge g66) :=
  labelled_rule g66 g4 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg22) (by decide) (by decide)

def g67 : Edges 3 := [(1,0), (1,2)]

theorem boundg67 : Universal (edge g67) 4 :=
  LeafCertificates.relabel g67 g13 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg13) (by decide)

def g66p1 : Rule (edge g66) :=
  labelled_rule g66 g16 g67 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg16) (by exact @boundg67) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 8 :=
  by_window ([g66p2, g66p1] : List (Rule (edge g66))).get 8 0 4 (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 8 :=
  combine_pieces g65 g66 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg66) (by exact @boundg16) (by decide) (by decide)

def g64p6 : Rule (edge g64) :=
  labelled_rule g64 g4 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg65) (by decide) (by decide)

def g64p4 : Rule (edge g64) :=
  labelled_rule g64 g9 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg9) (by exact @boundg20) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 12 :=
  by_window ([g64p6, g64p4] : List (Rule (edge g64))).get 12 0 5 (by decide) (by decide)

def g63p1 : Rule (edge g63) :=
  labelled_rule g63 g17 g64 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg17) (by exact @boundg64) (by decide) (by decide)

def g68 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g69 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8)]

def g70 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,0), (7,8)]

def g70p1 : Rule (edge g70) :=
  labelled_rule g70 g17 g22 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg17) (by exact @boundg22) (by decide) (by decide)

def g71 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

def g72 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5)]

theorem boundg72 : Universal (edge g72) 9 :=
  LeafCertificates.relabel g72 PortBatch.g287 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg71 : Universal (edge g71) 9 :=
  combine_pieces g71 g72 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg72) (by exact @boundg2) (by decide) (by decide)

def g70p7 : Rule (edge g70) :=
  labelled_rule g70 g4 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg4) (by exact @boundg71) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 12 :=
  by_window ([g70p1, g70p7] : List (Rule (edge g70))).get 12 0 5 (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 12 :=
  combine_pieces g69 g70 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg70) (by exact @boundg16) (by decide) (by decide)

def g68p9 : Rule (edge g68) :=
  labelled_rule g68 g4 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg69) (by decide) (by decide)

def g68p7 : Rule (edge g68) :=
  labelled_rule g68 g9 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg9) (by exact @boundg71) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 18 :=
  by_window ([g68p9, g68p7] : List (Rule (edge g68))).get 18 0 9 (by decide) (by decide)

def g63p6 : Rule (edge g63) :=
  labelled_rule g63 g4 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg4) (by exact @boundg68) (by decide) (by decide)

def g73 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

def g74 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5)]

theorem boundg74 : Universal (edge g74) 11 :=
  LeafCertificates.relabel g74 PortBatch.g775 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem boundg73 : Universal (edge g73) 11 :=
  combine_pieces g73 g74 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg74) (by exact @boundg2) (by decide) (by decide)

def g63p8 : Rule (edge g63) :=
  labelled_rule g63 g9 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg9) (by exact @boundg73) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 22 :=
  by_window ([g63p1, g63p6, g63p8] : List (Rule (edge g63))).get 22 0 11 (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 22 :=
  combine_pieces g62 g63 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg63) (by exact @boundg13) (by decide) (by decide)

def g57p0 : Rule (edge g57) :=
  labelled_rule g57 g4 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg62) (by decide) (by decide)

def g75 : Edges 13 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g76 : Edges 12 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (10,9), (11,9)]

def g77 : Edges 12 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (6,7), (6,8), (9,0), (9,10), (9,11)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g77) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g77) middle6grade 20 8 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (9,0,false,0), (7,6,true,0), (10,9,true,0), (11,9,true,0), (8,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g77) (edge g2) middle6grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g78 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (9,8), (10,8)]

theorem boundg78 : Universal (edge g78) 12 :=
  combine_pieces g78 g74 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg74) (by exact @boundg13) (by decide) (by decide)

def g76p0 : Rule (edge g76) :=
  labelled_rule g76 g4 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg78) (by decide) (by decide)

def g79 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,8)]

def g80 : Edges 7 := [(1,0), (2,0), (3,0), (5,4), (6,4)]

theorem boundg80 : Universal (edge g80) 8 :=
  LeafCertificates.relabel g80 PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg79 : Universal (edge g79) 12 :=
  combine_pieces g79 g5 g80 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg5) (by exact @boundg80) (by decide) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g79 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg79) (by exact @boundg4) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 20 :=
  ScoreSeed.by_scores ([g76p0, g76p1] : List (Rule (edge g76))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g76) (E:=edge g77) (by decide) middle6 (by decide))

theorem boundg75 : Universal (edge g75) 20 :=
  combine_pieces g75 g76 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @boundg76) (by exact @boundg2) (by decide) (by decide)

def g57p12 : Rule (edge g57) :=
  labelled_rule g57 g9 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg9) (by exact @boundg75) (by decide) (by decide)

theorem proofr22s1 : Universal (edge g57) 30 :=
  ScoreSeed.by_scores ([g57p1, g57p0, g57p12] : List (Rule (edge g57))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g57) (E:=edge g58) (by decide) middle5 (by decide))

theorem fixed22s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g29) 1 1 true) 30 :=
  SingleCatalog.placed _ g57 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr22s1) (by decide)

def cell22s1 : ShortWindow.Cell := ⟨22,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g28) 2 true (edge ForkSavingsGroup1.g29) 1
    ForkSavingsGroup1.site022Labels ForkSavingsGroup1.site022Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed22s1)⟩

theorem fixed23s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g29) 1 1 true) 30 :=
  SingleCatalog.placed _ g57 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr22s1) (by decide)

def cell23s1 : ShortWindow.Cell := ⟨23,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g28) 6 true (edge ForkSavingsGroup1.g29) 1
    ForkSavingsGroup1.site023Labels ForkSavingsGroup1.site023Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed23s1)⟩

def g81 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g82 : Edges 17 := [(0,9), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (7,6), (8,6), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle7grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g82) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) middle7grade 30 8 16 {14}
    [(12,14,false,0), (1,12,false,0), (0,1,true,0), (2,1,true,0), (6,1,true,0), (9,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g2) middle7grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 16 := [(1,2), (1,3), (1,4), (5,6), (5,7), (8,0), (8,9), (8,10), (11,12), (13,11), (14,13), (15,13)]

def g84 : Edges 12 := [(0,1), (0,2), (0,3), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

def g85 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg85 : Universal (edge g85) 6 :=
  LeafCertificates.relabel g85 g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg40) (by decide)

theorem boundg84 : Universal (edge g84) 13 :=
  combine_pieces g84 g85 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg85) (by exact @boundg8) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 17 :=
  combine_pieces g83 g40 g84 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg40) (by exact @boundg84) (by decide) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g83 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg83) (by exact @boundg4) (by decide) (by decide)

def g86 : Edges 16 := [(0,1), (5,1), (5,6), (5,7), (8,0), (8,9), (8,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g87 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (8,1), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle8grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g87) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g87) middle8grade 22 9 11 {8}
    [(1,8,true,0), (10,8,false,0), (0,1,false,0), (2,1,false,0), (5,0,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (7,5,true,0), (11,10,false,0), (12,10,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g87) (edge g2) middle8grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g88 : Edges 12 := [(1,2), (1,3), (4,0), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

theorem boundg88 : Universal (edge g88) 13 :=
  LeafCertificates.relabel g88 g84 ([1, 4, 5, 6, 0, 2, 3, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg84) (by decide)

def g87p1 : Rule (edge g87) :=
  labelled_rule g87 g88 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg88) (by exact @boundg4) (by decide) (by decide)

def g89 : Edges 12 := [(0,1), (4,0), (4,5), (4,6), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g90 : Edges 10 := [(0,1), (2,0), (2,3), (2,4), (5,1), (5,6), (7,5), (8,7), (9,7)]

def g91 : Edges 9 := [(0,1), (4,1), (4,5), (6,4), (7,6), (8,6)]

def g92 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg92 : Universal (edge g92) 8 :=
  LeafCertificates.relabel g92 g23 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

theorem boundg91 : Universal (edge g91) 9 :=
  combine_pieces g91 g92 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg92) (by exact @boundg16) (by decide) (by decide)

def g90p2 : Rule (edge g90) :=
  labelled_rule g90 g4 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg91) (by decide) (by decide)

def g93 : Edges 6 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg93 : Universal (edge g93) 7 :=
  LeafCertificates.relabel g93 PendantCases.g656 ([1, 2, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg656) (by decide)

def g90p5 : Rule (edge g90) :=
  labelled_rule g90 g13 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg13) (by exact @boundg93) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 14 :=
  by_window ([g90p2, g90p5] : List (Rule (edge g90))).get 14 0 7 (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 14 :=
  combine_pieces g89 g90 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg90) (by exact @boundg16) (by decide) (by decide)

def g87p2 : Rule (edge g87) :=
  labelled_rule g87 g4 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg89) (by decide) (by decide)

def g87p0 : Rule (edge g87) :=
  labelled_rule g87 g9 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg9) (by exact @boundg31) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 22 :=
  ScoreSeed.by_scores ([g87p1, g87p2, g87p0] : List (Rule (edge g87))).get 22 9 11 (by decide) middle8

theorem boundg86 : Universal (edge g86) 22 :=
  combine_pieces g86 g87 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg87) (by exact @boundg17) (by decide) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g4 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg86) (by decide) (by decide)

theorem proofr24s0 : Universal (edge g81) 30 :=
  ScoreSeed.by_scores ([g81p1, g81p2] : List (Rule (edge g81))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g81) (E:=edge g82) (by decide) middle7 (by decide))

theorem fixed24s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g36) 1 1 false) 30 :=
  SingleCatalog.placed _ g81 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr24s0) (by decide)

def cell24s0 : ShortWindow.Cell := ⟨24,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g35) 6 true (edge ForkSavingsGroup1.g36) 1
    ForkSavingsGroup1.site024Labels ForkSavingsGroup1.site024Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed24s0)⟩

def g94 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g95 : Edges 17 := [(0,9), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle9grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g95) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g95) middle9grade 30 9 16 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (9,0,true,0), (3,2,false,0), (4,2,false,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (5,2,false,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g95) (edge g2) middle9grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g96 : Edges 16 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,0), (8,9), (8,10), (11,12), (13,11), (14,13), (15,13)]

def g97 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

def g98 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg98 : Universal (edge g98) 9 :=
  combine_pieces g98 g13 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg13) (by exact @boundg10) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 13 :=
  combine_pieces g97 g85 g98 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg85) (by exact @boundg98) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 17 :=
  combine_pieces g96 g40 g97 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg40) (by exact @boundg97) (by decide) (by decide)

def g94p1 : Rule (edge g94) :=
  labelled_rule g94 g96 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg96) (by exact @boundg4) (by decide) (by decide)

def g99 : Edges 16 := [(0,1), (5,1), (6,5), (7,5), (8,0), (8,9), (8,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g100 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7), (8,1), (8,9), (10,8), (11,10), (12,10)]

def g101 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g102 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6), (7,5), (8,7), (9,7)]

def g102p2 : Rule (edge g102) :=
  labelled_rule g102 g16 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg16) (by exact @boundg92) (by decide) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g4 g19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg19) (by decide) (by decide)

def g103 : Edges 6 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg103 : Universal (edge g103) 6 :=
  LeafCertificates.relabel g103 PendantCorners61.g89 ([2, 1, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PendantCorners61.boundg89) (by decide)

def g102p5 : Rule (edge g102) :=
  labelled_rule g102 g13 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg103) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 14 :=
  by_window ([g102p2, g102p0, g102p5] : List (Rule (edge g102))).get 14 0 6 (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 14 :=
  combine_pieces g101 g102 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg102) (by exact @boundg16) (by decide) (by decide)

def g100p5 : Rule (edge g100) :=
  labelled_rule g100 g4 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg101) (by decide) (by decide)

def g104 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g105 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7)]

def g106 : Edges 7 := [(0,1), (2,1), (3,2), (4,2)]

def g107 : Edges 5 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg107 : Universal (edge g107) 5 :=
  LeafCertificates.relabel g107 PortBatch.g358 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg106 : Universal (edge g106) 7 :=
  combine_pieces g106 g107 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg107) (by exact @boundg16) (by decide) (by decide)

def g105p5 : Rule (edge g105) :=
  labelled_rule g105 g4 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg106) (by decide) (by decide)

def g108 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg108 : Universal (edge g108) 5 :=
  LeafCertificates.relabel g108 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g105p0 : Rule (edge g105) :=
  labelled_rule g105 g9 g108 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg9) (by exact @boundg108) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 11 :=
  by_window ([g105p5, g105p0] : List (Rule (edge g105))).get 11 0 5 (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 11 :=
  combine_pieces g104 g105 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg105) (by exact @boundg2) (by decide) (by decide)

def g100p8 : Rule (edge g100) :=
  labelled_rule g100 g13 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg13) (by exact @boundg104) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 22 :=
  by_window ([g100p5, g100p8] : List (Rule (edge g100))).get 22 0 11 (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 22 :=
  combine_pieces g99 g100 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg100) (by exact @boundg17) (by decide) (by decide)

def g94p2 : Rule (edge g94) :=
  labelled_rule g94 g4 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg99) (by decide) (by decide)

def g109 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11)]

def g110 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11)]

noncomputable def middle10grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g110) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g110) middle10grade 21 9 10 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (6,1,false,0), (9,0,false,0), (10,9,true,0), (11,9,true,0), (7,6,false,0), (8,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g110) (edge g2) middle10grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g111 : Edges 11 := [(0,1), (5,1), (6,5), (7,5), (8,0), (8,9), (8,10)]

theorem boundg111 : Universal (edge g111) 11 :=
  combine_pieces g111 g105 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg105) (by exact @boundg17) (by decide) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g4 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg111) (by decide) (by decide)

def g112 : Edges 11 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,0), (8,9), (8,10)]

theorem boundg112 : Universal (edge g112) 12 :=
  LeafCertificates.relabel g112 g41 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg41) (by decide)

def g110p1 : Rule (edge g110) :=
  labelled_rule g110 g112 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg112) (by exact @boundg4) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 21 :=
  ScoreSeed.by_scores ([g110p2, g110p1] : List (Rule (edge g110))).get 21 9 10 (by decide) middle10

theorem boundg109 : Universal (edge g109) 21 :=
  combine_pieces g109 g110 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    21 1 (by exact @boundg110) (by exact @boundg2) (by decide) (by decide)

def g94p12 : Rule (edge g94) :=
  labelled_rule g94 g13 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg13) (by exact @boundg109) (by decide) (by decide)

theorem proofr25s0 : Universal (edge g94) 30 :=
  ScoreSeed.by_scores ([g94p1, g94p2, g94p12] : List (Rule (edge g94))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g94) (E:=edge g95) (by decide) middle9 (by decide))

theorem fixed25s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g41) 1 1 false) 30 :=
  SingleCatalog.placed _ g94 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr25s0) (by decide)

def cell25s0 : ShortWindow.Cell := ⟨25,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g40) 6 true (edge ForkSavingsGroup1.g41) 1
    ForkSavingsGroup1.site025Labels ForkSavingsGroup1.site025Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed25s0)⟩

def g113 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g114 : Edges 17 := [(0,9), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (10,9), (11,9), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle11grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g114) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g114) middle11grade 30 9 16 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (9,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (14,12,true,0), (10,9,false,0), (11,9,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g114) (edge g2) middle11grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g115 : Edges 16 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,0), (8,9), (8,10), (11,12), (13,11), (13,14), (13,15)]

def g116 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

theorem boundg116 : Universal (edge g116) 13 :=
  combine_pieces g116 g85 g61 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg85) (by exact @boundg61) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 17 :=
  combine_pieces g115 g40 g116 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg40) (by exact @boundg116) (by decide) (by decide)

def g113p1 : Rule (edge g113) :=
  labelled_rule g113 g115 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg115) (by exact @boundg4) (by decide) (by decide)

def g117 : Edges 16 := [(0,1), (5,1), (6,5), (7,5), (8,0), (8,9), (8,10), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g118 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (5,7), (8,1), (8,9), (10,8), (10,11), (10,12)]

def g119 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (7,1), (7,8), (9,7), (9,10), (9,11)]

def g120 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6), (7,5), (7,8), (7,9)]

def g121 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6)]

def g122 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,1), (5,6)]

def g123 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg123 : Universal (edge g123) 4 :=
  LeafCertificates.relabel g123 g24 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg24) (by decide)

def g122p2 : Rule (edge g122) :=
  labelled_rule g122 g16 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg16) (by exact @boundg123) (by decide) (by decide)

def g122p5 : Rule (edge g122) :=
  labelled_rule g122 g4 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg103) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 8 :=
  by_window ([g122p2, g122p5] : List (Rule (edge g122))).get 8 0 4 (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 9 :=
  combine_pieces g121 g122 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @boundg122) (by exact @boundg16) (by decide) (by decide)

def g120p7 : Rule (edge g120) :=
  labelled_rule g120 g4 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg121) (by decide) (by decide)

def g120p5 : Rule (edge g120) :=
  labelled_rule g120 g9 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg9) (by exact @boundg103) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 13 :=
  by_window ([g120p7, g120p5] : List (Rule (edge g120))).get 13 0 6 (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 13 :=
  combine_pieces g119 g120 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg120) (by exact @boundg16) (by decide) (by decide)

def g118p5 : Rule (edge g118) :=
  labelled_rule g118 g4 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg4) (by exact @boundg119) (by decide) (by decide)

def g118p8 : Rule (edge g118) :=
  labelled_rule g118 g9 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg9) (by exact @boundg104) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 22 :=
  by_window ([g118p5, g118p8] : List (Rule (edge g118))).get 22 0 11 (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 22 :=
  combine_pieces g117 g118 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg118) (by exact @boundg17) (by decide) (by decide)

def g113p2 : Rule (edge g113) :=
  labelled_rule g113 g4 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg117) (by decide) (by decide)

def g113p12 : Rule (edge g113) :=
  labelled_rule g113 g9 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg9) (by exact @boundg109) (by decide) (by decide)

theorem proofr25s1 : Universal (edge g113) 30 :=
  ScoreSeed.by_scores ([g113p1, g113p2, g113p12] : List (Rule (edge g113))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g113) (E:=edge g114) (by decide) middle11 (by decide))

theorem fixed25s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g41) 1 1 true) 30 :=
  SingleCatalog.placed _ g113 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr25s1) (by decide)

def cell25s1 : ShortWindow.Cell := ⟨25,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g40) 6 true (edge ForkSavingsGroup1.g41) 1
    ForkSavingsGroup1.site025Labels ForkSavingsGroup1.site025Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed25s1)⟩

def g124 : Edges 17 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g125 : Edges 17 := [(0,9), (1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle12grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g125) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g125) middle12grade 30 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g125) (edge g2) middle12grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g126 : Edges 16 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg126 : Universal (edge g126) 17 :=
  combine_pieces g126 g40 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg40) (by exact @boundg6) (by decide) (by decide)

def g124p1 : Rule (edge g124) :=
  labelled_rule g124 g126 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg126) (by exact @boundg4) (by decide) (by decide)

def g127 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,0), (8,9), (8,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g128 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,1), (9,10), (11,9), (12,11), (13,11)]

def g129 : Edges 14 := [(0,6), (1,0), (1,2), (1,9), (2,3), (2,4), (2,5), (7,6), (8,6), (9,11), (10,9), (11,12), (11,13)]

noncomputable def middle13grade : Fin 14 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g129) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g129) middle13grade 24 10 13 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (9,1,true,0), (6,0,true,0), (11,9,true,0), (10,9,false,0), (7,6,false,0), (8,6,false,0), (12,11,true,0), (13,11,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g129) (edge g2) middle13grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g130 : Edges 13 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,9), (10,8), (11,10), (12,10)]

def g131 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg131 : Universal (edge g131) 10 :=
  combine_pieces g131 g7 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg7) (by exact @boundg10) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 14 :=
  combine_pieces g130 g40 g131 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg40) (by exact @boundg131) (by decide) (by decide)

def g128p1 : Rule (edge g128) :=
  labelled_rule g128 g130 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg130) (by exact @boundg4) (by decide) (by decide)

def g132 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,1), (8,9), (10,8), (11,10), (12,10)]

def g133 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g133p2 : Rule (edge g133) :=
  labelled_rule g133 g17 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg17) (by exact @boundg92) (by decide) (by decide)

def g134 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (8,6), (9,8)]

def g135 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (5,4)]

theorem boundg135 : Universal (edge g135) 6 :=
  LeafCertificates.relabel g135 g25 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg25) (by decide)

def g134p2 : Rule (edge g134) :=
  labelled_rule g134 g17 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg17) (by exact @boundg135) (by decide) (by decide)

def g136 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (8,6)]

def g137 : Edges 5 := [(0,1), (2,1), (2,3), (4,2)]

theorem boundg137 : Universal (edge g137) 5 :=
  LeafCertificates.relabel g137 g28 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg28) (by decide)

def g136p2 : Rule (edge g136) :=
  labelled_rule g136 g17 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg17) (by exact @boundg137) (by decide) (by decide)

def g138 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g139 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g140 : Edges 2 := [(0,1)]

theorem boundg140 : Universal (edge g140) 2 :=
  LeafCertificates.relabel g140 g26 ([1, 0]).get false (by decide) (by decide) (by exact @boundg26) (by decide)

def g139p2 : Rule (edge g139) :=
  labelled_rule g139 g17 g140 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg17) (by exact @boundg140) (by decide) (by decide)

def g139p3 : Rule (edge g139) :=
  labelled_rule g139 g4 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg107) (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 8 :=
  by_window ([g139p2, g139p3] : List (Rule (edge g139))).get 8 0 2 (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 8 :=
  combine_pieces g138 g139 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @boundg139) (by exact @boundg2) (by decide) (by decide)

def g136p6 : Rule (edge g136) :=
  labelled_rule g136 g2 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg138) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 11 :=
  by_window ([g136p2, g136p6] : List (Rule (edge g136))).get 11 1 5 (by decide) (by decide)

def g134p9 : Rule (edge g134) :=
  labelled_rule g134 g4 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ())]).get
    0 11 (by exact @boundg4) (by exact @boundg136) (by decide) (by decide)

def g134p6 : Rule (edge g134) :=
  labelled_rule g134 g26 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg26) (by exact @boundg138) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 13 :=
  by_window ([g134p2, g134p9, g134p6] : List (Rule (edge g134))).get 13 0 6 (by decide) (by decide)

def g133p9 : Rule (edge g133) :=
  labelled_rule g133 g4 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg134) (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 16 :=
  by_window ([g133p2, g133p9] : List (Rule (edge g133))).get 16 0 8 (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 16 :=
  combine_pieces g132 g133 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg133) (by exact @boundg16) (by decide) (by decide)

def g128p6 : Rule (edge g128) :=
  labelled_rule g128 g4 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg132) (by decide) (by decide)

def g128p0 : Rule (edge g128) :=
  labelled_rule g128 g9 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @boundg9) (by exact @boundg15) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 24 :=
  ScoreSeed.by_scores ([g128p1, g128p6, g128p0] : List (Rule (edge g128))).get 24 10 13 (by decide) (PortOrder.turn_middle (D:=edge g128) (E:=edge g129) (by decide) middle13 (by decide))

theorem boundg127 : Universal (edge g127) 24 :=
  combine_pieces g127 g128 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg128) (by exact @boundg16) (by decide) (by decide)

def g124p6 : Rule (edge g124) :=
  labelled_rule g124 g4 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg127) (by decide) (by decide)

def g141 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g142 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11)]

def g143 : Edges 12 := [(0,9), (1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9)]

noncomputable def middle14grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g143) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g143) middle14grade 20 8 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (10,9,false,0), (11,9,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g143) (edge g2) middle14grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g144 : Edges 11 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10)]

theorem boundg144 : Universal (edge g144) 12 :=
  combine_pieces g144 g40 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @boundg40) (by exact @boundg42) (by decide) (by decide)

def g142p1 : Rule (edge g142) :=
  labelled_rule g142 g144 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg144) (by exact @boundg4) (by decide) (by decide)

def g145 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,0), (8,9), (8,10)]

def g146 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8)]

def g147 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

theorem boundg147 : Universal (edge g147) 8 :=
  combine_pieces g147 g139 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg139) (by exact @boundg16) (by decide) (by decide)

def g146p6 : Rule (edge g146) :=
  labelled_rule g146 g4 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg147) (by decide) (by decide)

def g148 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg148 : Universal (edge g148) 7 :=
  LeafCertificates.relabel g148 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g146p0 : Rule (edge g146) :=
  labelled_rule g146 g9 g148 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg9) (by exact @boundg148) (by decide) (by decide)

theorem boundg146 : Universal (edge g146) 14 :=
  by_window ([g146p6, g146p0] : List (Rule (edge g146))).get 14 0 7 (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 14 :=
  combine_pieces g145 g146 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg146) (by exact @boundg16) (by decide) (by decide)

def g142p6 : Rule (edge g142) :=
  labelled_rule g142 g4 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg145) (by decide) (by decide)

def g142p0 : Rule (edge g142) :=
  labelled_rule g142 g9 g38 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg9) (by exact @boundg38) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 20 :=
  ScoreSeed.by_scores ([g142p1, g142p6, g142p0] : List (Rule (edge g142))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g142) (E:=edge g143) (by decide) middle14 (by decide))

theorem boundg141 : Universal (edge g141) 20 :=
  combine_pieces g141 g142 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @boundg142) (by exact @boundg2) (by decide) (by decide)

def g124p12 : Rule (edge g124) :=
  labelled_rule g124 g13 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg13) (by exact @boundg141) (by decide) (by decide)

theorem proofr26s0 : Universal (edge g124) 30 :=
  ScoreSeed.by_scores ([g124p1, g124p6, g124p12] : List (Rule (edge g124))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g124) (E:=edge g125) (by decide) middle12 (by decide))

theorem fixed26s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 1 false) 30 :=
  SingleCatalog.placed _ g124 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr26s0) (by decide)

def cell26s0 : ShortWindow.Cell := ⟨26,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 2 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site026Labels ForkSavingsGroup1.site026Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed26s0)⟩

theorem fixed27s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 1 false) 30 :=
  SingleCatalog.placed _ g124 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr26s0) (by decide)

def cell27s0 : ShortWindow.Cell := ⟨27,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 6 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site027Labels ForkSavingsGroup1.site027Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed27s0)⟩

def g149 : Edges 17 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g150 : Edges 17 := [(0,9), (1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle15grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g150) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g150) middle15grade 30 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (14,12,true,0), (10,9,false,0), (11,9,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g150) (edge g2) middle15grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g151 : Edges 16 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg151 : Universal (edge g151) 17 :=
  combine_pieces g151 g40 g46 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg40) (by exact @boundg46) (by decide) (by decide)

def g149p1 : Rule (edge g149) :=
  labelled_rule g149 g151 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg151) (by exact @boundg4) (by decide) (by decide)

def g152 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,0), (8,9), (8,10), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g153 : Edges 14 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,1), (9,10), (11,9), (11,12), (11,13)]

def g154 : Edges 14 := [(0,6), (1,0), (1,2), (1,9), (2,3), (2,4), (2,5), (7,6), (8,6), (9,11), (10,9), (12,11), (13,11)]

noncomputable def middle16grade : Fin 14 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g154) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g154) middle16grade 24 10 14 {2}
    [(1,2,false,0), (0,1,true,0), (9,1,true,0), (6,0,true,0), (11,9,true,0), (7,6,false,0), (8,6,false,0), (12,11,false,0), (13,11,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g154) (edge g2) middle16grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g155 : Edges 13 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,9), (10,8), (10,11), (10,12)]

def g156 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (6,7), (6,8)]

theorem boundg156 : Universal (edge g156) 11 :=
  combine_pieces g156 g7 g48 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 7 (by exact @boundg7) (by exact @boundg48) (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 15 :=
  combine_pieces g155 g40 g156 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 11 (by exact @boundg40) (by exact @boundg156) (by decide) (by decide)

def g153p1 : Rule (edge g153) :=
  labelled_rule g153 g155 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg155) (by exact @boundg4) (by decide) (by decide)

def g157 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,1), (8,9), (10,8), (10,11), (10,12)]

def g158 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (8,6), (8,9), (8,10)]

def g159 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7)]

def g160 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7)]

def g160p2 : Rule (edge g160) :=
  labelled_rule g160 g17 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg17) (by exact @boundg123) (by decide) (by decide)

def g160p3 : Rule (edge g160) :=
  labelled_rule g160 g4 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg122) (by decide) (by decide)

theorem boundg160 : Universal (edge g160) 11 :=
  by_window ([g160p2, g160p3] : List (Rule (edge g160))).get 11 0 4 (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 11 :=
  combine_pieces g159 g160 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg160) (by exact @boundg16) (by decide) (by decide)

def g158p8 : Rule (edge g158) :=
  labelled_rule g158 g4 g159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg159) (by decide) (by decide)

def g158p6 : Rule (edge g158) :=
  labelled_rule g158 g9 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg9) (by exact @boundg138) (by decide) (by decide)

theorem boundg158 : Universal (edge g158) 16 :=
  by_window ([g158p8, g158p6] : List (Rule (edge g158))).get 16 0 8 (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 16 :=
  combine_pieces g157 g158 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg158) (by exact @boundg16) (by decide) (by decide)

def g153p6 : Rule (edge g153) :=
  labelled_rule g153 g4 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg157) (by decide) (by decide)

def g153p0 : Rule (edge g153) :=
  labelled_rule g153 g9 g52 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @boundg9) (by exact @boundg52) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 24 :=
  ScoreSeed.by_scores ([g153p1, g153p6, g153p0] : List (Rule (edge g153))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge g153) (E:=edge g154) (by decide) middle16 (by decide))

theorem boundg152 : Universal (edge g152) 24 :=
  combine_pieces g152 g153 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg153) (by exact @boundg16) (by decide) (by decide)

def g149p6 : Rule (edge g149) :=
  labelled_rule g149 g4 g152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg152) (by decide) (by decide)

def g149p12 : Rule (edge g149) :=
  labelled_rule g149 g9 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @boundg9) (by exact @boundg141) (by decide) (by decide)

theorem proofr26s1 : Universal (edge g149) 30 :=
  ScoreSeed.by_scores ([g149p1, g149p6, g149p12] : List (Rule (edge g149))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g149) (E:=edge g150) (by decide) middle15 (by decide))

theorem fixed26s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 1 true) 30 :=
  SingleCatalog.placed _ g149 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr26s1) (by decide)

def cell26s1 : ShortWindow.Cell := ⟨26,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 2 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site026Labels ForkSavingsGroup1.site026Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed26s1)⟩

theorem fixed27s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 1 true) 30 :=
  SingleCatalog.placed _ g149 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr26s1) (by decide)

def cell27s1 : ShortWindow.Cell := ⟨27,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 6 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site027Labels ForkSavingsGroup1.site027Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed27s1)⟩

def g161 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g162 : Edges 17 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle17grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g162) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g162) middle17grade 30 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (14,12,true,0), (7,6,true,0), (11,6,true,0), (15,14,true,0), (16,14,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g162) (edge g2) middle17grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g163 : Edges 16 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,12), (13,11), (14,13), (15,13)]

def g164 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1)]

theorem boundg164 : Universal (edge g164) 12 :=
  LeafCertificates.relabel g164 PortBatch.g540 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg540) (by decide)

theorem boundg163 : Universal (edge g163) 17 :=
  combine_pieces g163 g164 g131 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 10 (by exact @boundg164) (by exact @boundg131) (by decide) (by decide)

def g161p1 : Rule (edge g161) :=
  labelled_rule g161 g163 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg163) (by exact @boundg4) (by decide) (by decide)

def g165 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g166 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,0)]

theorem boundg166 : Universal (edge g166) 10 :=
  LeafCertificates.relabel g166 PortBatch.g546 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg165 : Universal (edge g165) 20 :=
  combine_pieces g165 g15 g166 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 10 (by exact @boundg15) (by exact @boundg166) (by decide) (by decide)

def g161p0 : Rule (edge g161) :=
  labelled_rule g161 g4 g165 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg165) (by decide) (by decide)

theorem proofr28s0 : Universal (edge g161) 30 :=
  ScoreSeed.by_scores ([g161p1, g161p0] : List (Rule (edge g161))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g161) (E:=edge g162) (by decide) middle17 (by decide))

theorem fixed28s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 1 false) 30 :=
  SingleCatalog.placed _ g161 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr28s0) (by decide)

def cell28s1 : ShortWindow.Cell := ⟨28,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 2 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site028Labels ForkSavingsGroup1.site028Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed28s0)⟩

theorem fixed29s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 1 false) 30 :=
  SingleCatalog.placed _ g161 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr28s0) (by decide)

def cell29s1 : ShortWindow.Cell := ⟨29,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 6 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site029Labels ForkSavingsGroup1.site029Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed29s0)⟩

def g167 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g168 : Edges 17 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle18grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g168) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g168) middle18grade 30 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (14,12,true,0), (7,6,true,0), (11,6,true,0), (15,14,false,0), (16,14,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g168) (edge g2) middle18grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g169 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g170 : Edges 5 := [(0,1), (0,2), (0,3)]

theorem boundg170 : Universal (edge g170) 6 :=
  LeafCertificates.relabel g170 g33 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg33) (by decide)

theorem boundg169 : Universal (edge g169) 17 :=
  combine_pieces g169 g158 g170 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg158) (by exact @boundg170) (by decide) (by decide)

def g167p6 : Rule (edge g167) :=
  labelled_rule g167 g169 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg169) (by exact @boundg4) (by decide) (by decide)

def g171 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (13,11), (13,14), (13,15)]

theorem boundg171 : Universal (edge g171) 20 :=
  combine_pieces g171 g52 g166 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 10 (by exact @boundg52) (by exact @boundg166) (by decide) (by decide)

def g167p0 : Rule (edge g167) :=
  labelled_rule g167 g4 g171 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg171) (by decide) (by decide)

theorem proofr28s1 : Universal (edge g167) 30 :=
  ScoreSeed.by_scores ([g167p6, g167p0] : List (Rule (edge g167))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g167) (E:=edge g168) (by decide) middle18 (by decide))

theorem fixed28s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 1 true) 30 :=
  SingleCatalog.placed _ g167 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr28s1) (by decide)

def cell28s0 : ShortWindow.Cell := ⟨28,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 2 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site028Labels ForkSavingsGroup1.site028Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed28s1)⟩

theorem fixed29s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 1 true) 30 :=
  SingleCatalog.placed _ g167 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr28s1) (by decide)

def cell29s0 : ShortWindow.Cell := ⟨29,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 6 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site029Labels ForkSavingsGroup1.site029Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed29s1)⟩

def g172 : Edges 17 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g173 : Edges 17 := [(1,0), (1,2), (1,12), (3,2), (4,2), (5,2), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle19grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g173) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g173) middle19grade 30 10 16 {14}
    [(12,14,false,0), (1,12,false,0), (0,1,true,0), (2,1,true,0), (6,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,true,0), (11,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g173) (edge g2) middle19grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g174 : Edges 16 := [(0,5), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,5), (11,12), (13,11), (14,13), (15,13)]

def g175 : Edges 9 := [(0,1), (0,2), (0,3), (4,5), (6,4), (7,6), (8,6)]

theorem boundg175 : Universal (edge g175) 10 :=
  LeafCertificates.relabel g175 PortBatch.g341 ([3, 4, 5, 6, 1, 2, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem boundg174 : Universal (edge g174) 17 :=
  combine_pieces g174 g164 g175 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 10 (by exact @boundg164) (by exact @boundg175) (by decide) (by decide)

def g172p1 : Rule (edge g172) :=
  labelled_rule g172 g174 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg174) (by exact @boundg4) (by decide) (by decide)

def g176 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g177 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g178 : Edges 9 := [(4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg178 : Universal (edge g178) 9 :=
  combine_pieces g178 g18 g17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg18) (by exact @boundg17) (by decide) (by decide)

def g177p1 : Rule (edge g177) :=
  labelled_rule g177 g4 g178 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg178) (by decide) (by decide)

def g179 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg179 : Universal (edge g179) 8 :=
  LeafCertificates.relabel g179 PortBatch.g618 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

def g177p5 : Rule (edge g177) :=
  labelled_rule g177 g13 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg179) (by decide) (by decide)

theorem boundg177 : Universal (edge g177) 16 :=
  by_window ([g177p1, g177p5] : List (Rule (edge g177))).get 16 0 8 (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 20 :=
  combine_pieces g176 g177 g166 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 10 (by exact @boundg177) (by exact @boundg166) (by decide) (by decide)

def g172p0 : Rule (edge g172) :=
  labelled_rule g172 g4 g176 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg176) (by decide) (by decide)

theorem proofr30s0 : Universal (edge g172) 30 :=
  ScoreSeed.by_scores ([g172p1, g172p0] : List (Rule (edge g172))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g172) (E:=edge g173) (by decide) middle19 (by decide))

theorem fixed30s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g68) 1 1 false) 30 :=
  SingleCatalog.placed _ g172 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr30s0) (by decide)

def cell30s1 : ShortWindow.Cell := ⟨30,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g67) 2 false (edge ForkSavingsGroup1.g68) 1
    ForkSavingsGroup1.site030Labels ForkSavingsGroup1.site030Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed30s0)⟩

def g180 : Edges 17 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g181 : Edges 17 := [(0,11), (1,0), (1,2), (1,12), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,14), (13,12), (14,15), (14,16)]

def targetg180at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg180at30mid : PortOrder.Middle (edge g181) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g181) targetg180at30grade 30 12 16 {14}
    [(12,14,false,0), (1,12,false,0), (13,12,false,0), (0,1,true,0), (2,1,true,0), (6,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,0,true,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g181) (edge g2) targetg180at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g182 : Edges 16 := [(0,5), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,0), (11,12), (13,11), (14,13), (15,13)]

def g183 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0)]

theorem boundg183 : Universal (edge g183) 11 :=
  LeafCertificates.relabel g183 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg182 : Universal (edge g182) 17 :=
  combine_pieces g182 g183 g175 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 10 (by exact @boundg183) (by exact @boundg175) (by decide) (by decide)

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g182 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg182) (by exact @boundg4) (by decide) (by decide)

def g184 : Edges 15 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (13,12), (14,12)]

def g185 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg185 : Universal (edge g185) 8 :=
  LeafCertificates.relabel g185 PortBatch.g84 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg184 : Universal (edge g184) 18 :=
  combine_pieces g184 g177 g185 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 8 (by exact @boundg177) (by exact @boundg185) (by decide) (by decide)

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g2 g184 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @boundg2) (by exact @boundg184) (by decide) (by decide)

def g186 : Edges 16 := [(0,1), (0,5), (6,5), (6,7), (6,8), (6,9), (10,0), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g187 : Edges 13 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0), (8,1), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle20grade : Fin 13 → ℕ := ([0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g187) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g187) middle20grade 22 9 11 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,1,false,0), (9,8,true,0), (10,8,false,0), (11,10,false,0), (12,10,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g187) (edge g2) middle20grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g188 : Edges 12 := [(0,1), (0,2), (6,0), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g189 : Edges 9 := [(0,1), (0,2), (3,0), (4,1), (4,5), (6,4), (7,6), (8,6)]

def g190 : Edges 7 := [(2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg190 : Universal (edge g190) 8 :=
  combine_pieces g190 g18 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

def g189p0 : Rule (edge g189) :=
  labelled_rule g189 g2 g190 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg2) (by exact @boundg190) (by decide) (by decide)

def g191 : Edges 5 := [(0,1), (0,2), (3,0)]

theorem boundg191 : Universal (edge g191) 5 :=
  LeafCertificates.relabel g191 g20 ([1, 2, 3, 0, 4]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

def g189p4 : Rule (edge g189) :=
  labelled_rule g189 g13 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg13) (by exact @boundg191) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 12 :=
  by_window ([g189p0, g189p4] : List (Rule (edge g189))).get 12 1 5 (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 12 :=
  combine_pieces g188 g189 g17 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg189) (by exact @boundg17) (by decide) (by decide)

def g187p3 : Rule (edge g187) :=
  labelled_rule g187 g4 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg4) (by exact @boundg188) (by decide) (by decide)

def g192 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg192 : Universal (edge g192) 13 :=
  combine_pieces g192 g183 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 6 (by exact @boundg183) (by exact @boundg10) (by decide) (by decide)

def g187p1 : Rule (edge g187) :=
  labelled_rule g187 g192 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg192) (by exact @boundg4) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 22 :=
  ScoreSeed.by_scores ([g187p3, g187p1] : List (Rule (edge g187))).get 22 9 11 (by decide) middle20

theorem boundg186 : Universal (edge g186) 22 :=
  combine_pieces g186 g187 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg187) (by exact @boundg17) (by decide) (by decide)

def g180p2 : Rule (edge g180) :=
  labelled_rule g180 g4 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg186) (by decide) (by decide)

theorem targetg180at30 : Universal (edge g180) 30 :=
  ScoreSeed.by_scores ([g180p1, g180p0, g180p2] : List (Rule (edge g180))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g180) (E:=edge g181) (by decide) targetg180at30mid (by decide))

theorem fixed31s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g75) 1 1 false) 30 :=
  SingleCatalog.placed _ g180 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg180at30) (by decide)

def cell31s0 : ShortWindow.Cell := ⟨31,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g74) 6 true (edge ForkSavingsGroup1.g75) 1
    ForkSavingsGroup1.site031Labels ForkSavingsGroup1.site031Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed31s0)⟩

def g193 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g194 : Edges 17 := [(0,11), (1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (12,14), (13,12), (14,15), (14,16)]

def targetg193at30grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg193at30mid : PortOrder.Middle (edge g194) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g194) targetg193at30grade 30 12 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (12,1,true,0), (11,0,true,0), (6,0,false,0), (14,12,true,0), (7,6,true,0), (15,14,true,0), (16,14,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g194) (edge g2) targetg193at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g195 : Edges 16 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,12), (13,11), (14,13), (15,13)]

theorem boundg195 : Universal (edge g195) 17 :=
  combine_pieces g195 g183 g131 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 10 (by exact @boundg183) (by exact @boundg131) (by decide) (by decide)

def g193p1 : Rule (edge g193) :=
  labelled_rule g193 g195 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg195) (by exact @boundg4) (by decide) (by decide)

def g196 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (13,12), (14,12)]

theorem boundg196 : Universal (edge g196) 18 :=
  combine_pieces g196 g15 g185 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 8 (by exact @boundg15) (by exact @boundg185) (by decide) (by decide)

def g193p0 : Rule (edge g193) :=
  labelled_rule g193 g2 g196 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @boundg2) (by exact @boundg196) (by decide) (by decide)

def g197 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g198 : Edges 13 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9), (10,8), (11,10), (12,10)]

def g199 : Edges 9 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

def g200 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

theorem boundg200 : Universal (edge g200) 10 :=
  LeafCertificates.relabel g200 PortBatch.g375 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

theorem boundg199 : Universal (edge g199) 10 :=
  combine_pieces g199 g200 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @boundg200) (by exact @boundg2) (by decide) (by decide)

def g198p8 : Rule (edge g198) :=
  labelled_rule g198 g13 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg13) (by exact @boundg199) (by decide) (by decide)

def g201 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (6,0), (6,7), (8,6), (9,8), (10,8)]

theorem boundg201 : Universal (edge g201) 14 :=
  combine_pieces g201 g15 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg15) (by exact @boundg2) (by decide) (by decide)

def g198p0 : Rule (edge g198) :=
  labelled_rule g198 g2 g201 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 14 (by exact @boundg2) (by exact @boundg201) (by decide) (by decide)

def g202 : Edges 12 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g203 : Edges 10 := [(1,0), (2,1), (3,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

theorem boundg203 : Universal (edge g203) 12 :=
  combine_pieces g203 g19 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg19) (by exact @boundg2) (by decide) (by decide)

def g202p0 : Rule (edge g202) :=
  labelled_rule g202 g2 g203 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg2) (by exact @boundg203) (by decide) (by decide)

def g204 : Edges 8 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0)]

def g205 : Edges 7 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0)]

theorem boundg205 : Universal (edge g205) 9 :=
  LeafCertificates.relabel g205 PortBatch.g376 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg376) (by decide)

theorem boundg204 : Universal (edge g204) 9 :=
  combine_pieces g204 g205 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg205) (by exact @boundg2) (by decide) (by decide)

def g202p7 : Rule (edge g202) :=
  labelled_rule g202 g13 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg13) (by exact @boundg204) (by decide) (by decide)

def g206 : Edges 11 := [(0,1), (0,4), (2,1), (3,2), (5,0), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g207 : Edges 9 := [(1,0), (2,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg207 : Universal (edge g207) 10 :=
  combine_pieces g207 g21 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg21) (by exact @boundg2) (by decide) (by decide)

def g206p0 : Rule (edge g206) :=
  labelled_rule g206 g2 g207 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg2) (by exact @boundg207) (by decide) (by decide)

def g208 : Edges 7 := [(0,1), (0,4), (2,1), (3,2), (5,0)]

def g209 : Edges 6 := [(0,1), (0,4), (2,1), (3,2), (5,0)]

theorem boundg209 : Universal (edge g209) 7 :=
  LeafCertificates.relabel g209 PortBatch.g315 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg315) (by decide)

theorem boundg208 : Universal (edge g208) 7 :=
  combine_pieces g208 g209 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg209) (by exact @boundg2) (by decide) (by decide)

def g206p6 : Rule (edge g206) :=
  labelled_rule g206 g13 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg13) (by exact @boundg208) (by decide) (by decide)

def g210 : Edges 10 := [(0,1), (0,3), (2,1), (4,0), (5,1), (5,6), (7,5), (8,7), (9,7)]

def g211 : Edges 8 := [(1,0), (3,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg211 : Universal (edge g211) 8 :=
  combine_pieces g211 g23 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

def g210p0 : Rule (edge g210) :=
  labelled_rule g210 g2 g211 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg211) (by decide) (by decide)

def g212 : Edges 6 := [(0,1), (0,3), (2,1), (4,0)]

theorem boundg212 : Universal (edge g212) 6 :=
  LeafCertificates.relabel g212 PortBatch.g482 ([0, 1, 2, 3, 5, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg482) (by decide)

def g210p5 : Rule (edge g210) :=
  labelled_rule g210 g13 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg212) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 13 :=
  by_window ([g210p0, g210p5] : List (Rule (edge g210))).get 13 1 6 (by decide) (by decide)

def g206p3 : Rule (edge g206) :=
  labelled_rule g206 g4 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg210) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 14 :=
  by_window ([g206p0, g206p6, g206p3] : List (Rule (edge g206))).get 14 0 7 (by decide) (by decide)

def g202p3 : Rule (edge g202) :=
  labelled_rule g202 g4 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg206) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 18 :=
  by_window ([g202p0, g202p7, g202p3] : List (Rule (edge g202))).get 18 0 9 (by decide) (by decide)

def g198p3 : Rule (edge g198) :=
  labelled_rule g198 g4 g202 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg4) (by exact @boundg202) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 20 :=
  by_window ([g198p8, g198p0, g198p3] : List (Rule (edge g198))).get 20 0 10 (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 20 :=
  combine_pieces g197 g198 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg198) (by exact @boundg17) (by decide) (by decide)

def g193p7 : Rule (edge g193) :=
  labelled_rule g193 g4 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg197) (by decide) (by decide)

theorem targetg193at30 : Universal (edge g193) 30 :=
  ScoreSeed.by_scores ([g193p1, g193p0, g193p7] : List (Rule (edge g193))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g193) (E:=edge g194) (by decide) targetg193at30mid (by decide))

theorem fixed32s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 1 false) 30 :=
  SingleCatalog.placed _ g193 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg193at30) (by decide)

def cell32s0 : ShortWindow.Cell := ⟨32,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 2 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site032Labels ForkSavingsGroup1.site032Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed32s0)⟩

theorem fixed33s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 1 false) 30 :=
  SingleCatalog.placed _ g193 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg193at30) (by decide)

def cell33s0 : ShortWindow.Cell := ⟨33,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 6 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site033Labels ForkSavingsGroup1.site033Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed33s0)⟩

def g213 : Edges 17 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g214 : Edges 17 := [(0,11), (1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (12,14), (13,12), (15,14), (16,14)]

def targetg213at30grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg213at30mid : PortOrder.Middle (edge g214) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g214) targetg213at30grade 30 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (14,12,true,0), (7,6,true,0), (15,14,false,0), (16,14,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (11,0,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g214) (edge g2) targetg213at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g215 : Edges 16 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,12), (13,11), (13,14), (13,15)]

theorem boundg215 : Universal (edge g215) 18 :=
  combine_pieces g215 g183 g156 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    11 11 (by exact @boundg183) (by exact @boundg156) (by decide) (by decide)

def g213p1 : Rule (edge g213) :=
  labelled_rule g213 g215 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg215) (by exact @boundg4) (by decide) (by decide)

def g216 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (10,11), (12,10), (12,13), (12,14)]

theorem boundg216 : Universal (edge g216) 18 :=
  combine_pieces g216 g52 g185 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 8 (by exact @boundg52) (by exact @boundg185) (by decide) (by decide)

def g213p0 : Rule (edge g213) :=
  labelled_rule g213 g2 g216 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @boundg2) (by exact @boundg216) (by decide) (by decide)

def g217 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g218 : Edges 13 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9), (10,8), (10,11), (10,12)]

def g218p8 : Rule (edge g218) :=
  labelled_rule g218 g9 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg9) (by exact @boundg199) (by decide) (by decide)

def g219 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9)]

def g220 : Edges 10 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (8,9)]

noncomputable def middle21grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g220) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g220) middle21grade 15 6 7 {2}
    [(1,2,true,0), (3,2,false,0), (0,1,false,0), (8,1,false,0), (6,0,true,0), (9,8,true,0), (4,2,false,0), (5,2,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g220) (edge g2) middle21grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g221 : Edges 9 := [(0,5), (2,1), (3,1), (4,1), (6,0), (7,8)]

def g222 : Edges 5 := [(0,1), (2,0), (3,4)]

theorem boundg222 : Universal (edge g222) 5 :=
  LeafCertificates.relabel g222 PortPilot.g21 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

theorem boundg221 : Universal (edge g221) 9 :=
  combine_pieces g221 g7 g222 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg7) (by exact @boundg222) (by decide) (by decide)

def g220p1 : Rule (edge g220) :=
  labelled_rule g220 g221 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg221) (by exact @boundg4) (by decide) (by decide)

def g220p8 : Rule (edge g220) :=
  labelled_rule g220 g4 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg199) (by decide) (by decide)

def g223 : Edges 6 := [(0,1), (0,2), (3,0), (4,1), (4,5)]

def g224 : Edges 4 := [(2,0), (2,3)]

theorem boundg224 : Universal (edge g224) 4 :=
  LeafCertificates.relabel g224 PortBatch.g550 ([2, 0, 1, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g223p0 : Rule (edge g223) :=
  labelled_rule g223 g2 g224 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg224) (by decide) (by decide)

def g223p4 : Rule (edge g223) :=
  labelled_rule g223 g4 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg191) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 8 :=
  by_window ([g223p0, g223p4] : List (Rule (edge g223))).get 8 0 4 (by decide) (by decide)

def g220p2 : Rule (edge g220) :=
  labelled_rule g220 g17 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg17) (by exact @boundg223) (by decide) (by decide)

theorem boundg220 : Universal (edge g220) 15 :=
  ScoreSeed.by_scores ([g220p1, g220p8, g220p2] : List (Rule (edge g220))).get 15 6 7 (by decide) middle21

theorem boundg219 : Universal (edge g219) 15 :=
  combine_pieces g219 g220 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    15 2 (by exact @boundg220) (by exact @boundg16) (by decide) (by decide)

def g218p10 : Rule (edge g218) :=
  labelled_rule g218 g4 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg4) (by exact @boundg219) (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 20 :=
  by_window ([g218p8, g218p10] : List (Rule (edge g218))).get 20 0 10 (by decide) (by decide)

theorem boundg217 : Universal (edge g217) 20 :=
  combine_pieces g217 g218 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg218) (by exact @boundg17) (by decide) (by decide)

def g213p7 : Rule (edge g213) :=
  labelled_rule g213 g4 g217 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg217) (by decide) (by decide)

theorem targetg213at30 : Universal (edge g213) 30 :=
  ScoreSeed.by_scores ([g213p1, g213p0, g213p7] : List (Rule (edge g213))).get 30 12 17 (by decide) (PortOrder.turn_middle (D:=edge g213) (E:=edge g214) (by decide) targetg213at30mid (by decide))

theorem fixed32s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 1 true) 30 :=
  SingleCatalog.placed _ g213 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg213at30) (by decide)

def cell32s1 : ShortWindow.Cell := ⟨32,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 2 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site032Labels ForkSavingsGroup1.site032Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed32s1)⟩

theorem fixed33s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 1 true) 30 :=
  SingleCatalog.placed _ g213 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg213at30) (by decide)

def cell33s1 : ShortWindow.Cell := ⟨33,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 6 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site033Labels ForkSavingsGroup1.site033Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed33s1)⟩

def g225 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g226 : Edges 17 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,0), (12,14), (13,12), (14,15), (14,16)]

def targetg225at30grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg225at30mid : PortOrder.Middle (edge g226) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g226) targetg225at30grade 30 12 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (11,0,false,0), (14,12,true,0), (7,6,true,0), (15,14,true,0), (16,14,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g226) (edge g2) targetg225at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g227 : Edges 16 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,12), (13,11), (14,13), (15,13)]

def g228 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

theorem boundg228 : Universal (edge g228) 12 :=
  LeafCertificates.relabel g228 PortBatch.g613 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg227 : Universal (edge g227) 17 :=
  combine_pieces g227 g228 g131 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 10 (by exact @boundg228) (by exact @boundg131) (by decide) (by decide)

def g225p1 : Rule (edge g225) :=
  labelled_rule g225 g227 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg227) (by exact @boundg4) (by decide) (by decide)

def g229 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (13,11), (14,13), (15,13)]

theorem boundg229 : Universal (edge g229) 18 :=
  combine_pieces g229 g15 g179 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 8 (by exact @boundg15) (by exact @boundg179) (by decide) (by decide)

def g225p0 : Rule (edge g225) :=
  labelled_rule g225 g4 g229 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg229) (by decide) (by decide)

theorem targetg225at30 : Universal (edge g225) 30 :=
  ScoreSeed.by_scores ([g225p1, g225p0] : List (Rule (edge g225))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g225) (E:=edge g226) (by decide) targetg225at30mid (by decide))

theorem fixed34s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 1 false) 30 :=
  SingleCatalog.placed _ g225 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg225at30) (by decide)

def cell34s1 : ShortWindow.Cell := ⟨34,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 2 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site034Labels ForkSavingsGroup1.site034Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed34s0)⟩

theorem fixed35s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 1 false) 30 :=
  SingleCatalog.placed _ g225 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg225at30) (by decide)

def cell35s1 : ShortWindow.Cell := ⟨35,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 6 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site035Labels ForkSavingsGroup1.site035Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed35s0)⟩

def g230 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g231 : Edges 17 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,0), (12,14), (13,12), (15,14), (16,14)]

def targetg230at30grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg230at30mid : PortOrder.Middle (edge g231) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g231) targetg230at30grade 30 12 17 {2}
    [(1,2,false,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (11,0,false,0), (14,12,true,0), (7,6,true,0), (15,14,false,0), (16,14,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g231) (edge g2) targetg230at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g232 : Edges 16 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (13,11), (13,14), (13,15)]

theorem boundg232 : Universal (edge g232) 18 :=
  combine_pieces g232 g52 g179 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 8 (by exact @boundg52) (by exact @boundg179) (by decide) (by decide)

def g230p0 : Rule (edge g230) :=
  labelled_rule g230 g4 g232 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg232) (by decide) (by decide)

def g233 : Edges 16 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,12), (13,11), (13,14), (13,15)]

theorem boundg233 : Universal (edge g233) 18 :=
  combine_pieces g233 g228 g156 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 11 (by exact @boundg228) (by exact @boundg156) (by decide) (by decide)

def g230p1 : Rule (edge g230) :=
  labelled_rule g230 g233 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg233) (by exact @boundg4) (by decide) (by decide)

theorem targetg230at30 : Universal (edge g230) 30 :=
  ScoreSeed.by_scores ([g230p0, g230p1] : List (Rule (edge g230))).get 30 12 17 (by decide) (PortOrder.turn_middle (D:=edge g230) (E:=edge g231) (by decide) targetg230at30mid (by decide))

theorem fixed34s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 1 true) 30 :=
  SingleCatalog.placed _ g230 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg230at30) (by decide)

def cell34s0 : ShortWindow.Cell := ⟨34,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 2 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site034Labels ForkSavingsGroup1.site034Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed34s1)⟩

theorem fixed35s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 1 true) 30 :=
  SingleCatalog.placed _ g230 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg230at30) (by decide)

def cell35s0 : ShortWindow.Cell := ⟨35,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 6 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site035Labels ForkSavingsGroup1.site035Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed35s1)⟩

def g234 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g235 : Edges 17 := [(1,0), (1,2), (1,12), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (11,0), (12,14), (13,12), (14,15), (14,16)]

def targetg234at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg234at30mid : PortOrder.Middle (edge g235) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g235) targetg234at30grade 30 12 16 {14}
    [(12,14,false,0), (1,12,false,0), (0,1,true,0), (2,1,true,0), (6,0,false,0), (11,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g235) (edge g2) targetg234at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g236 : Edges 16 := [(0,5), (0,10), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (11,12), (13,11), (14,13), (15,13)]

theorem boundg236 : Universal (edge g236) 17 :=
  combine_pieces g236 g228 g175 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    12 10 (by exact @boundg228) (by exact @boundg175) (by decide) (by decide)

def g234p1 : Rule (edge g234) :=
  labelled_rule g234 g236 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg236) (by exact @boundg4) (by decide) (by decide)

def g237 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (11,0), (11,12), (13,11), (14,13), (15,13)]

theorem boundg237 : Universal (edge g237) 18 :=
  combine_pieces g237 g177 g179 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 8 (by exact @boundg177) (by exact @boundg179) (by decide) (by decide)

def g234p0 : Rule (edge g234) :=
  labelled_rule g234 g4 g237 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg237) (by decide) (by decide)

theorem targetg234at30 : Universal (edge g234) 30 :=
  ScoreSeed.by_scores ([g234p1, g234p0] : List (Rule (edge g234))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g234) (E:=edge g235) (by decide) targetg234at30mid (by decide))

theorem fixed36s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g1) 1 1 false) 30 :=
  SingleCatalog.placed _ g234 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg234at30) (by decide)

def cell36s1 : ShortWindow.Cell := ⟨36,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g0) 2 false (edge ForkSavingsGroup2.g1) 1
    ForkSavingsGroup2.site036Labels ForkSavingsGroup2.site036Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed36s0)⟩

def g238 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g239 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (8,7), (9,7), (10,7), (11,7), (12,14), (13,12), (14,15), (14,16)]

def targetg238at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg238at30mid : PortOrder.Middle (edge g239) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g239) targetg238at30grade 30 12 16 {14}
    [(12,14,false,0), (2,12,false,0), (1,2,true,0), (0,1,false,0), (3,0,true,0), (7,0,true,0), (4,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,4,true,0), (6,4,true,0), (11,7,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g239) (edge g2) targetg238at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g240 : Edges 16 := [(0,1), (2,3), (4,3), (5,3), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g241 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g242 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,1), (6,7), (8,6), (9,8), (10,8)]

theorem boundg241 : Universal (edge g241) 8 :=
  LeafCertificates.relabel g241 g185 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg185) (by decide)

theorem boundg242 : Universal (edge g242) 12 :=
  combine_pieces g242 g5 g92 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg5) (by exact @boundg92) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 17 :=
  combine_pieces g240 g241 g242 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg241) (by exact @boundg242) (by decide) (by decide)

def g238p0 : Rule (edge g238) :=
  labelled_rule g238 g240 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg240) (by exact @boundg4) (by decide) (by decide)

def g243 : Edges 16 := [(2,0), (2,3), (4,3), (5,3), (6,0), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g244 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (5,7), (5,8), (5,9)]

def g245 : Edges 9 := [(1,0), (1,2), (3,2), (4,2)]

def g246 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

def g247 : Edges 4 := []

theorem boundg246 : Universal (edge g246) 8 :=
  LeafCertificates.relabel g246 PortBatch.g33 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg247 : Universal (edge g247) 4 :=
  LeafCertificates.relabel g247 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg245 : Universal (edge g245) 9 :=
  combine_pieces g245 g246 g247 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg246) (by exact @boundg247) (by decide) (by decide)

def g244p5 : Rule (edge g244) :=
  labelled_rule g244 g4 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg245) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 18 :=
  by_window ([g244p5] : List (Rule (edge g244))).get 18 0 9 (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 18 :=
  combine_pieces g243 g244 g18 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg244) (by exact @boundg18) (by decide) (by decide)

def g238p1 : Rule (edge g238) :=
  labelled_rule g238 g4 g243 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg243) (by decide) (by decide)

theorem targetg238at30 : Universal (edge g238) 30 :=
  ScoreSeed.by_scores ([g238p0, g238p1] : List (Rule (edge g238))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g238) (E:=edge g239) (by decide) targetg238at30mid (by decide))

theorem fixed37s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g11) 2 1 false) 30 :=
  SingleCatalog.placed _ g238 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg238at30) (by decide)

def cell37s0 : ShortWindow.Cell := ⟨37,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g10) 3 true (edge ForkSavingsGroup2.g11) 2
    ForkSavingsGroup2.site037Labels ForkSavingsGroup2.site037Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed37s0)⟩

def g248 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g249 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,14), (13,12), (14,15), (14,16)]

def targetg248at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg248at30mid : PortOrder.Middle (edge g249) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g249) targetg248at30grade 30 12 16 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (13,12,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g249) (edge g2) targetg248at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g250 : Edges 16 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g251 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg251 : Universal (edge g251) 8 :=
  LeafCertificates.relabel g251 g241 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg241) (by decide)

theorem boundg250 : Universal (edge g250) 17 :=
  combine_pieces g250 g251 g242 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg251) (by exact @boundg242) (by decide) (by decide)

def g248p0 : Rule (edge g248) :=
  labelled_rule g248 g250 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg250) (by exact @boundg4) (by decide) (by decide)

def g252 : Edges 16 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g253 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g254 : Edges 9 := [(2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g255 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg255 : Universal (edge g255) 9 :=
  LeafCertificates.relabel g255 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg254 : Universal (edge g254) 10 :=
  combine_pieces g254 g255 g13 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg255) (by exact @boundg13) (by decide) (by decide)

def g253p1 : Rule (edge g253) :=
  labelled_rule g253 g4 g254 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg254) (by decide) (by decide)

def g253p5 : Rule (edge g253) :=
  labelled_rule g253 g247 g246 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg247) (by exact @boundg246) (by decide) (by decide)

theorem boundg253 : Universal (edge g253) 16 :=
  by_window ([g253p1, g253p5] : List (Rule (edge g253))).get 16 0 8 (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 18 :=
  combine_pieces g252 g253 g18 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg253) (by exact @boundg18) (by decide) (by decide)

def g248p1 : Rule (edge g248) :=
  labelled_rule g248 g4 g252 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg252) (by decide) (by decide)

theorem targetg248at30 : Universal (edge g248) 30 :=
  ScoreSeed.by_scores ([g248p0, g248p1] : List (Rule (edge g248))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g248) (E:=edge g249) (by decide) targetg248at30mid (by decide))

theorem fixed38s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g19) 2 1 false) 30 :=
  SingleCatalog.placed _ g248 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg248at30) (by decide)

def cell38s0 : ShortWindow.Cell := ⟨38,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g18) 3 true (edge ForkSavingsGroup2.g19) 2
    ForkSavingsGroup2.site038Labels ForkSavingsGroup2.site038Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed38s0)⟩

def g256 : Edges 17 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g257 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,14), (13,12), (15,14), (16,14)]

def targetg256at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg256at30mid : PortOrder.Middle (edge g257) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g257) targetg256at30grade 30 12 17 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g257) (edge g2) targetg256at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g258 : Edges 16 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g259 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g260 : Edges 9 := [(0,1), (2,1), (3,1), (5,4), (6,4), (7,4), (8,4)]

def g261 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg261 : Universal (edge g261) 6 :=
  LeafCertificates.relabel g261 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g259p4 : Rule (edge g259) :=
  labelled_rule g259 g4 g261 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg261) (by decide) (by decide)

def g262 : Edges 3 := [(0,1)]

theorem boundg262 : Universal (edge g262) 3 :=
  LeafCertificates.relabel g262 g27 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg27) (by decide)

def g259p2 : Rule (edge g259) :=
  labelled_rule g259 g9 g262 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg9) (by exact @boundg262) (by decide) (by decide)

theorem boundg259 : Universal (edge g259) 10 :=
  by_window ([g259p4, g259p2] : List (Rule (edge g259))).get 10 0 3 (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 11 :=
  LeafCertificates.relabel g260 PendantCorners07.g32 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PendantCorners07.boundg32) (by decide)

theorem boundg258 : Universal (edge g258) 18 :=
  combine_pieces g258 g259 g260 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg259) (by exact @boundg260) (by decide) (by decide)

def g256p0 : Rule (edge g256) :=
  labelled_rule g256 g258 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg258) (by exact @boundg4) (by decide) (by decide)

def g263 : Edges 16 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

theorem boundg263 : Universal (edge g263) 18 :=
  combine_pieces g263 g253 g56 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg253) (by exact @boundg56) (by decide) (by decide)

def g256p1 : Rule (edge g256) :=
  labelled_rule g256 g4 g263 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg263) (by decide) (by decide)

theorem targetg256at30 : Universal (edge g256) 30 :=
  ScoreSeed.by_scores ([g256p0, g256p1] : List (Rule (edge g256))).get 30 12 17 (by decide) (PortOrder.turn_middle (D:=edge g256) (E:=edge g257) (by decide) targetg256at30mid (by decide))

theorem fixed38s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g19) 2 1 true) 30 :=
  SingleCatalog.placed _ g256 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg256at30) (by decide)

def cell38s1 : ShortWindow.Cell := ⟨38,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g18) 3 true (edge ForkSavingsGroup2.g19) 2
    ForkSavingsGroup2.site038Labels ForkSavingsGroup2.site038Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed38s1)⟩

def g264 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g265 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (8,7), (9,7), (10,7), (11,7), (12,14), (13,12), (14,15), (14,16)]

def targetg264at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg264at30mid : PortOrder.Middle (edge g265) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g265) targetg264at30grade 30 12 16 {14}
    [(12,14,false,0), (2,12,false,0), (1,2,true,0), (0,1,false,0), (3,0,true,0), (7,0,true,0), (4,3,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (5,4,false,0), (6,4,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g265) (edge g2) targetg264at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g266 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g267 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (8,6), (9,8), (10,8)]

theorem boundg267 : Universal (edge g267) 12 :=
  combine_pieces g267 g40 g92 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg40) (by exact @boundg92) (by decide) (by decide)

theorem boundg266 : Universal (edge g266) 17 :=
  combine_pieces g266 g241 g267 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg241) (by exact @boundg267) (by decide) (by decide)

def g264p0 : Rule (edge g264) :=
  labelled_rule g264 g266 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg266) (by exact @boundg4) (by decide) (by decide)

def g268 : Edges 16 := [(2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g269 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (5,8), (5,9)]

def g270 : Edges 9 := [(1,0), (2,1), (2,3), (2,4)]

def g271 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg271 : Universal (edge g271) 7 :=
  LeafCertificates.relabel g271 g48 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg270 : Universal (edge g270) 9 :=
  combine_pieces g270 g271 g247 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 4 (by exact @boundg271) (by exact @boundg247) (by decide) (by decide)

def g269p5 : Rule (edge g269) :=
  labelled_rule g269 g4 g270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg270) (by decide) (by decide)

theorem boundg269 : Universal (edge g269) 18 :=
  by_window ([g269p5] : List (Rule (edge g269))).get 18 0 9 (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 18 :=
  combine_pieces g268 g269 g18 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg269) (by exact @boundg18) (by decide) (by decide)

def g264p1 : Rule (edge g264) :=
  labelled_rule g264 g4 g268 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg268) (by decide) (by decide)

theorem targetg264at30 : Universal (edge g264) 30 :=
  ScoreSeed.by_scores ([g264p0, g264p1] : List (Rule (edge g264))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g264) (E:=edge g265) (by decide) targetg264at30mid (by decide))

theorem fixed39s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g29) 2 1 false) 30 :=
  SingleCatalog.placed _ g264 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg264at30) (by decide)

def cell39s0 : ShortWindow.Cell := ⟨39,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g28) 3 true (edge ForkSavingsGroup2.g29) 2
    ForkSavingsGroup2.site039Labels ForkSavingsGroup2.site039Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed39s0)⟩

def cells : List ShortWindow.Cell := [cell20s0, cell21s0, cell20s1, cell21s1, cell22s1, cell23s1, cell24s0, cell25s0, cell25s1, cell26s0, cell27s0, cell26s1, cell27s1, cell28s1, cell29s1, cell28s0, cell29s0, cell30s1, cell31s0, cell32s0, cell33s0, cell32s1, cell33s1, cell34s1, cell35s1, cell34s0, cell35s0, cell36s1, cell37s0, cell38s0, cell38s1, cell39s0]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group1
