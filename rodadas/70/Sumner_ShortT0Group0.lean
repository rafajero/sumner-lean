import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group0
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g1 : Edges 12 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8), (10,9), (11,9)]

def g2 : Edges 3 := []

def g3 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

def g4 : Edges 2 := []

def g5 : Edges 5 := [(2,1), (3,2), (4,2)]

def g6 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg5 : Universal (edge g5) 5 :=
  LeafCertificates.relabel g5 PortBatch.g350 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  LeafCertificates.relabel g6 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g5 g6 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 6 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g7 : Edges 6 := [(1,0), (2,0), (3,2), (4,3), (5,3)]

def g8 : Edges 0 := []

def g9 : Edges 5 := [(1,0), (2,0), (3,2), (4,3)]

theorem boundg8 : Universal (edge g8) 0 :=
  LeafCertificates.relabel g8 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg9 : Universal (edge g9) 5 :=
  PortSmall.certified g9 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 4, 3, 2]).get, ([4, 0, 3, 2, 1]).get, ([0, 4, 3, 2, 1]).get, ([3, 2, 0, 4, 1]).get] (by decide) (by decide) (by decide)

def g7p4 : Rule (edge g7) :=
  labelled_rule g7 g8 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g10 : Edges 3 := [(1,0), (2,0)]

theorem boundg4 : Universal (edge g4) 2 :=
  LeafCertificates.relabel g4 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g7p3 : Rule (edge g7) :=
  labelled_rule g7 g4 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg4) (by exact @boundg10) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  by_window ([g7p4, g7p3] : List (Rule (edge g7))).get 8 0 4 (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 3 :=
  LeafCertificates.relabel g2 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g3p2 : Rule (edge g3) :=
  labelled_rule g3 g7 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg7) (by exact @boundg2) (by decide) (by decide)

def g11 : Edges 6 := [(0,2), (1,0), (2,3), (2,4), (2,5)]

theorem boundg11 : Universal (edge g11) 8 :=
  LeafCertificates.relabel g11 PortBatch.g119 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

def g3p6 : Rule (edge g3) :=
  labelled_rule g3 g10 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 14 :=
  by_window ([g3p0, g3p2, g3p6] : List (Rule (edge g3))).get 14 4 3 (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 14 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 3 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g12 : Edges 15 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,12)]

def g12p2 : Rule (edge g12) :=
  labelled_rule g12 g1 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 2 (by exact @boundg1) (by exact @boundg4) (by decide) (by decide)

def g13 : Edges 10 := [(0,1), (1,4), (1,5), (2,1), (3,1), (7,6), (8,7), (9,7)]

theorem boundg13 : Universal (edge g13) 11 :=
  LeafCertificates.relabel g13 PortBatch.g475 ([7, 5, 8, 9, 4, 6, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg475) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g13 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg13) (by exact @boundg6) (by decide) (by decide)

def g14 : Edges 14 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (11,10), (12,11), (13,11)]

def g15 : Edges 1 := []

theorem boundg15 : Universal (edge g15) 1 :=
  LeafCertificates.relabel g15 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g1 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg1) (by exact @boundg15) (by decide) (by decide)

def g16 : Edges 9 := [(0,1), (1,4), (2,1), (3,1), (6,5), (7,6), (8,6)]

theorem boundg16 : Universal (edge g16) 10 :=
  LeafCertificates.relabel g16 PendantCases.g451 ([5, 4, 6, 7, 8, 3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PendantCases.boundg451) (by decide)

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g16 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg16) (by exact @boundg6) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 21 :=
  by_window ([g14p2, g14p0] : List (Rule (edge g14))).get 21 10 1 (by decide) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g14 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg14) (by exact @boundg8) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 23 :=
  by_window ([g12p2, g12p0, g12p5] : List (Rule (edge g12))).get 23 11 0 (by decide) (by decide)

def g0p5 : Rule (edge g0) :=
  labelled_rule g0 g12 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg12) (by exact @boundg8) (by decide) (by decide)

theorem proofr1s0 : Universal (edge g0) 28 :=
  by_window ([g0p2, g0p5] : List (Rule (edge g0))).get 28 14 0 (by decide) (by decide)

theorem fixed1s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g10) 0 0 false) 28 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr1s0) (by decide)

def cell1s1 : ShortWindow.Cell := ⟨1,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 8 false (edge ForkSavingsGroup0.g10) 0
    ForkSavingsGroup0.site001Labels ForkSavingsGroup0.site001Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed1s0)⟩

def g17 : Edges 16 := [(0,8), (1,0), (1,2), (2,5), (2,6), (2,7), (3,2), (4,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g18 : Edges 12 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8), (9,10), (9,11)]

def g19 : Edges 10 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9)]

def g20 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

def g21 : Edges 7 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

theorem boundg21 : Universal (edge g21) 10 :=
  LeafCertificates.relabel g21 PortBatch.g843 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg20 : Universal (edge g20) 10 :=
  combine_pieces g20 g21 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg21) (by exact @boundg4) (by decide) (by decide)

def g19p7 : Rule (edge g19) :=
  labelled_rule g19 g8 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg8) (by exact @boundg20) (by decide) (by decide)

def g22 : Edges 5 := [(2,1), (2,3), (2,4)]

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 PortBatch.g446 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g22 g6 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 6 (by exact @boundg22) (by exact @boundg6) (by decide) (by decide)

def g23 : Edges 3 := [(0,1), (0,2)]

theorem boundg23 : Universal (edge g23) 4 :=
  LeafCertificates.relabel g23 g10 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

def g19p6 : Rule (edge g19) :=
  labelled_rule g19 g23 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg23) (by exact @boundg11) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 14 :=
  by_window ([g19p7, g19p0, g19p6] : List (Rule (edge g19))).get 14 0 6 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 14 :=
  combine_pieces g18 g19 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg19) (by exact @boundg4) (by decide) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g18 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 3 (by exact @boundg18) (by exact @boundg2) (by decide) (by decide)

def g24 : Edges 15 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14)]

noncomputable def middle0grade : Fin 15 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g24) 23 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g24) middle0grade 23 11 15 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (12,11,false,0), (9,7,true,0), (13,12,true,0), (14,12,true,0), (10,7,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g24) (edge g15) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 15 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g25 : Edges 14 := [(0,6), (1,4), (1,5), (2,1), (3,1), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12), (11,13)]

def g26 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5), (6,7), (6,8)]

def g27 : Edges 5 := [(0,3), (0,4), (1,0), (2,0)]

def g28 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg28 : Universal (edge g28) 8 :=
  LeafCertificates.relabel g28 PendantCorners06.g118 ([1, 0, 5, 6, 7, 4, 2, 3]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg118) (by decide)

def g26p6 : Rule (edge g26) :=
  labelled_rule g26 g8 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg8) (by exact @boundg28) (by decide) (by decide)

def g29 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg29 : Universal (edge g29) 6 :=
  LeafCertificates.relabel g29 g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg6) (by decide)

def g26p0 : Rule (edge g26) :=
  labelled_rule g26 g29 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg29) (by exact @boundg6) (by decide) (by decide)

def g30 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

theorem boundg30 : Universal (edge g30) 7 :=
  LeafCertificates.relabel g30 PortPilot.g3 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g26p5 : Rule (edge g26) :=
  labelled_rule g26 g23 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg23) (by exact @boundg30) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 13 :=
  by_window ([g26p6, g26p0, g26p5] : List (Rule (edge g26))).get 13 0 6 (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 7 :=
  LeafCertificates.relabel g27 PortBatch.g90 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  combine_pieces g25 g26 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 7 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g8 g25 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg8) (by exact @boundg25) (by decide) (by decide)

def g24p2 : Rule (edge g24) :=
  labelled_rule g24 g18 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 2 (by exact @boundg18) (by exact @boundg4) (by decide) (by decide)

def g31 : Edges 10 := [(0,1), (1,4), (1,5), (2,1), (3,1), (7,6), (7,8), (7,9)]

def g32 : Edges 6 := [(0,1), (1,4), (1,5), (2,1), (3,1)]

theorem boundg32 : Universal (edge g32) 9 :=
  LeafCertificates.relabel g32 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg31 : Universal (edge g31) 12 :=
  combine_pieces g31 g32 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg32) (by exact @boundg29) (by decide) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g31 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 6 (by exact @boundg31) (by exact @boundg6) (by decide) (by decide)

def g33 : Edges 14 := [(0,7), (1,0), (1,2), (2,5), (2,6), (3,2), (4,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13)]

def g34 : Edges 11 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8), (9,10)]

def g35 : Edges 9 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8)]

def g36 : Edges 4 := [(2,1), (2,3)]

theorem boundg36 : Universal (edge g36) 4 :=
  LeafCertificates.relabel g36 PortBatch.g550 ([0, 2, 1, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g36 g6 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg36) (by exact @boundg6) (by decide) (by decide)

def g37 : Edges 2 := [(0,1)]

theorem boundg37 : Universal (edge g37) 2 :=
  LeafCertificates.relabel g37 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g35p6 : Rule (edge g35) :=
  labelled_rule g35 g37 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg37) (by exact @boundg11) (by decide) (by decide)

def g38 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0)]

theorem boundg38 : Universal (edge g38) 10 :=
  combine_pieces g38 g21 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg21) (by exact @boundg15) (by decide) (by decide)

def g35p7 : Rule (edge g35) :=
  labelled_rule g35 g8 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg8) (by exact @boundg38) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 12 :=
  by_window ([g35p0, g35p6, g35p7] : List (Rule (edge g35))).get 12 0 6 (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 12 :=
  combine_pieces g34 g35 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg35) (by exact @boundg4) (by decide) (by decide)

def g33p2 : Rule (edge g33) :=
  labelled_rule g33 g34 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 2 (by exact @boundg34) (by exact @boundg4) (by decide) (by decide)

def g39 : Edges 9 := [(0,1), (1,4), (1,5), (2,1), (3,1), (7,6), (7,8)]

def g40 : Edges 3 := [(1,0), (1,2)]

theorem boundg40 : Universal (edge g40) 4 :=
  LeafCertificates.relabel g40 g23 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg23) (by decide)

theorem boundg39 : Universal (edge g39) 10 :=
  combine_pieces g39 g32 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @boundg32) (by exact @boundg40) (by decide) (by decide)

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g39 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg39) (by exact @boundg6) (by decide) (by decide)

def g41 : Edges 13 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12)]

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g34 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg34) (by exact @boundg15) (by decide) (by decide)

def g42 : Edges 8 := [(0,1), (1,4), (2,1), (3,1), (6,5), (6,7)]

theorem boundg42 : Universal (edge g42) 9 :=
  LeafCertificates.relabel g42 PortBatch.g320 ([2, 1, 3, 4, 5, 6, 0, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg320) (by decide)

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g42 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7]).get
    9 6 (by exact @boundg42) (by exact @boundg6) (by decide) (by decide)

def g43 : Edges 12 := [(0,6), (1,0), (1,2), (2,5), (3,2), (4,2), (6,7), (6,8), (6,9), (10,0), (11,10)]

def g44 : Edges 10 := [(0,4), (1,0), (4,5), (4,6), (4,7), (8,0), (9,8)]

def g45 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (2,5), (6,0), (7,6)]

def g46 : Edges 4 := [(1,0), (2,0), (3,2)]

theorem boundg46 : Universal (edge g46) 4 :=
  LeafCertificates.relabel g46 PortPilot.g29 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g46 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg46) (by exact @boundg2) (by decide) (by decide)

def g47 : Edges 3 := [(2,1)]

theorem boundg47 : Universal (edge g47) 3 :=
  LeafCertificates.relabel g47 PortBatch.g117 ([1, 2, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g47 g6 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    3 6 (by exact @boundg47) (by exact @boundg6) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 11 :=
  by_window ([g45p2, g45p0] : List (Rule (edge g45))).get 11 3 3 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 11 :=
  combine_pieces g44 g45 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg45) (by exact @boundg4) (by decide) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g44 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg44) (by exact @boundg15) (by decide) (by decide)

def g48 : Edges 7 := [(0,1), (1,4), (2,1), (3,1), (6,5)]

theorem boundg48 : Universal (edge g48) 7 :=
  LeafCertificates.relabel g48 PortPilot.g9 ([2, 1, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g48 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6]).get
    7 6 (by exact @boundg48) (by exact @boundg6) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 17 :=
  by_window ([g43p2, g43p0] : List (Rule (edge g43))).get 17 7 1 (by decide) (by decide)

def g41p12 : Rule (edge g41) :=
  labelled_rule g41 g43 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ())]).get
    17 0 (by exact @boundg43) (by exact @boundg8) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 18 :=
  by_window ([g41p2, g41p0, g41p12] : List (Rule (edge g41))).get 18 9 0 (by decide) (by decide)

def g33p5 : Rule (edge g33) :=
  labelled_rule g33 g41 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg41) (by exact @boundg8) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 20 :=
  by_window ([g33p2, g33p0, g33p5] : List (Rule (edge g33))).get 20 10 0 (by decide) (by decide)

def g24p13 : Rule (edge g24) :=
  labelled_rule g24 g33 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inr ()), .inl 13]).get
    20 0 (by exact @boundg33) (by exact @boundg8) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 23 :=
  ScoreSeed.by_scores ([g24p1, g24p2, g24p0, g24p13] : List (Rule (edge g24))).get 23 11 15 (by decide) middle0

def g17p5 : Rule (edge g17) :=
  labelled_rule g17 g24 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg24) (by exact @boundg8) (by decide) (by decide)

theorem proofr1s1 : Universal (edge g17) 28 :=
  by_window ([g17p2, g17p5] : List (Rule (edge g17))).get 28 14 0 (by decide) (by decide)

theorem fixed1s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g10) 0 0 true) 28 :=
  SingleCatalog.placed _ g17 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr1s1) (by decide)

def cell1s0 : ShortWindow.Cell := ⟨1,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 8 false (edge ForkSavingsGroup0.g10) 0
    ForkSavingsGroup0.site001Labels ForkSavingsGroup0.site001Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed1s1)⟩

def g49 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g50 : Edges 12 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (9,8), (10,9), (11,9)]

def g51 : Edges 10 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

def g52 : Edges 6 := [(0,1), (2,0), (3,2), (4,3), (5,3)]

theorem boundg52 : Universal (edge g52) 7 :=
  LeafCertificates.relabel g52 PortBatch.g584 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g52 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg52) (by exact @boundg2) (by decide) (by decide)

def g53 : Edges 4 := [(1,0), (2,1), (3,1)]

def g54 : Edges 5 := [(1,2), (1,3), (1,4)]

theorem boundg53 : Universal (edge g53) 5 :=
  LeafCertificates.relabel g53 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg54 : Universal (edge g54) 6 :=
  LeafCertificates.relabel g54 g22 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g53 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg53) (by exact @boundg54) (by decide) (by decide)

def g55 : Edges 6 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g37 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg37) (by exact @boundg2) (by decide) (by decide)

def g55p0 : Rule (edge g55) :=
  labelled_rule g55 g8 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 6 (by exact @boundg8) (by exact @boundg54) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 8 :=
  by_window ([g55p2, g55p0] : List (Rule (edge g55))).get 8 0 3 (by decide) (by decide)

def g51p6 : Rule (edge g51) :=
  labelled_rule g51 g10 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg10) (by exact @boundg55) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 13 :=
  by_window ([g51p2, g51p0, g51p6] : List (Rule (edge g51))).get 13 4 3 (by decide) (by decide)

theorem boundg50 : Universal (edge g50) 13 :=
  combine_pieces g50 g51 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg51) (by exact @boundg4) (by decide) (by decide)

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g2 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 13 (by exact @boundg2) (by exact @boundg50) (by decide) (by decide)

def g56 : Edges 15 := [(0,1), (0,7), (2,1), (2,3), (2,4), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,12)]

noncomputable def middle1grade : Fin 15 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g56) 23 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g56) middle1grade 23 8 11 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,11,false,0), (13,12,false,0), (14,12,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g56) (edge g15) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g56p2 : Rule (edge g56) :=
  labelled_rule g56 g4 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 13 (by exact @boundg4) (by exact @boundg50) (by decide) (by decide)

def g57 : Edges 14 := [(0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9), (10,0), (11,10), (12,11), (13,11)]

def g58 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5), (7,6), (8,6)]

def g59 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def g60 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg60 : Universal (edge g60) 8 :=
  LeafCertificates.relabel g60 g11 ([0, 2, 3, 4, 5, 1]).get false (by decide) (by decide) (by exact @boundg11) (by decide)

def g58p6 : Rule (edge g58) :=
  labelled_rule g58 g4 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg4) (by exact @boundg60) (by decide) (by decide)

def g61 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5), (7,6)]

def g62 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg62 : Universal (edge g62) 4 :=
  LeafCertificates.relabel g62 PortPilot.g12 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g62 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg62) (by exact @boundg2) (by decide) (by decide)

def g63 : Edges 3 := [(1,0), (2,1)]

theorem boundg63 : Universal (edge g63) 3 :=
  LeafCertificates.relabel g63 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g63 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg63) (by exact @boundg6) (by decide) (by decide)

def g64 : Edges 2 := [(1,0)]

theorem boundg64 : Universal (edge g64) 2 :=
  LeafCertificates.relabel g64 g37 ([1, 0]).get false (by decide) (by decide) (by exact @boundg37) (by decide)

def g61p5 : Rule (edge g61) :=
  labelled_rule g61 g64 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg64) (by exact @boundg30) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 10 :=
  by_window ([g61p1, g61p0, g61p5] : List (Rule (edge g61))).get 10 2 3 (by decide) (by decide)

def g58p7 : Rule (edge g58) :=
  labelled_rule g58 g8 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg8) (by exact @boundg61) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g53 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg53) (by exact @boundg6) (by decide) (by decide)

def g58p5 : Rule (edge g58) :=
  labelled_rule g58 g10 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg10) (by exact @boundg30) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 12 :=
  by_window ([g58p6, g58p7, g58p0, g58p5] : List (Rule (edge g58))).get 12 0 6 (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 7 :=
  LeafCertificates.relabel g59 g27 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg57 : Universal (edge g57) 16 :=
  combine_pieces g57 g58 g59 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg58) (by exact @boundg59) (by decide) (by decide)

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g57 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg57) (by exact @boundg8) (by decide) (by decide)

def g65 : Edges 14 := [(0,1), (0,7), (2,1), (2,3), (2,4), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12)]

noncomputable def middle2grade : Fin 14 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g65) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g65) middle2grade 21 8 10 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,11,false,0), (13,12,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g65) (edge g15) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g66 : Edges 11 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (9,8), (10,9)]

def g67 : Edges 9 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7)]

def g68 : Edges 5 := [(0,1), (2,0), (3,2), (4,3)]

theorem boundg68 : Universal (edge g68) 5 :=
  LeafCertificates.relabel g68 PortBatch.g585 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g68 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg68) (by exact @boundg2) (by decide) (by decide)

def g67p0 : Rule (edge g67) :=
  labelled_rule g67 g63 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg63) (by exact @boundg54) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 11 :=
  by_window ([g67p2, g67p0] : List (Rule (edge g67))).get 11 3 3 (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 11 :=
  combine_pieces g66 g67 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 2 (by exact @boundg67) (by exact @boundg4) (by decide) (by decide)

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g4 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 11 (by exact @boundg4) (by exact @boundg66) (by decide) (by decide)

def g69 : Edges 13 := [(0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9), (10,0), (11,10), (12,11)]

theorem boundg69 : Universal (edge g69) 15 :=
  combine_pieces g69 g61 g59 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 7 (by exact @boundg61) (by exact @boundg59) (by decide) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g69 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg69) (by exact @boundg8) (by decide) (by decide)

def g70 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (8,7), (9,8)]

noncomputable def middle3grade : Fin 10 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g70) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g70) middle3grade 13 4 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (8,7,false,0), (9,8,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g70) (edge g15) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g71 : Edges 9 := [(1,2), (1,3), (4,1), (5,1), (6,0), (7,6), (8,7)]

theorem boundg71 : Universal (edge g71) 9 :=
  LeafCertificates.relabel g71 PortBatch.g89 ([2, 3, 4, 5, 6, 7, 1, 0, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg89) (by decide)

def g70p1 : Rule (edge g70) :=
  labelled_rule g70 g71 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg71) (by exact @boundg8) (by decide) (by decide)

def g72 : Edges 7 := [(0,1), (4,0), (5,4), (6,5)]

theorem boundg72 : Universal (edge g72) 7 :=
  combine_pieces g72 g68 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg68) (by exact @boundg4) (by decide) (by decide)

def g70p2 : Rule (edge g70) :=
  labelled_rule g70 g4 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg4) (by exact @boundg72) (by decide) (by decide)

def g73 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0)]

theorem boundg73 : Universal (edge g73) 11 :=
  LeafCertificates.relabel g73 PortBatch.g408 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg408) (by decide)

def g70p8 : Rule (edge g70) :=
  labelled_rule g70 g15 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0]).get
    1 11 (by exact @boundg15) (by exact @boundg73) (by decide) (by decide)

def g74 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (8,7)]

def g75 : Edges 6 := [(0,1), (4,0), (5,4)]

theorem boundg75 : Universal (edge g75) 6 :=
  LeafCertificates.relabel g75 PortPilot.g18 ([1, 4, 2, 3, 0, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg18) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g4 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg4) (by exact @boundg75) (by decide) (by decide)

def g76 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,0), (7,6)]

noncomputable def middle4grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g76) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g76) middle4grade 11 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (6,0,false,0), (7,6,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g76) (edge g15) middle4grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g77 : Edges 7 := [(1,2), (1,3), (4,1), (5,0), (6,5)]

theorem boundg77 : Universal (edge g77) 7 :=
  LeafCertificates.relabel g77 PortBatch.g103 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg103) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g77 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg77) (by exact @boundg8) (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g15 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg15) (by exact @boundg75) (by decide) (by decide)

def g78 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,0)]

theorem boundg78 : Universal (edge g78) 9 :=
  LeafCertificates.relabel g78 PortBatch.g392 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g76p7 : Rule (edge g76) :=
  labelled_rule g76 g8 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg8) (by exact @boundg78) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 11 :=
  ScoreSeed.by_scores ([g76p1, g76p2, g76p7] : List (Rule (edge g76))).get 11 4 5 (by decide) middle4

def g74p5 : Rule (edge g74) :=
  labelled_rule g74 g8 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg8) (by exact @boundg76) (by decide) (by decide)

def g79 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2)]

theorem boundg79 : Universal (edge g79) 10 :=
  LeafCertificates.relabel g79 PendantCases.g522 ([0, 1, 2, 5, 6, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg522) (by decide)

def g74p7 : Rule (edge g74) :=
  labelled_rule g74 g15 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0]).get
    1 10 (by exact @boundg15) (by exact @boundg79) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 12 :=
  by_window ([g74p2, g74p5, g74p7] : List (Rule (edge g74))).get 12 0 6 (by decide) (by decide)

def g70p9 : Rule (edge g70) :=
  labelled_rule g70 g8 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ())]).get
    0 12 (by exact @boundg8) (by exact @boundg74) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 13 :=
  ScoreSeed.by_scores ([g70p1, g70p2, g70p8, g70p9] : List (Rule (edge g70))).get 13 4 6 (by decide) middle3

def g65p7 : Rule (edge g65) :=
  labelled_rule g65 g70 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

def g80 : Edges 13 := [(0,1), (0,7), (2,1), (2,3), (2,4), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0), (12,11)]

noncomputable def middle5grade : Fin 13 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g80) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g80) middle5grade 19 7 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0), (12,11,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g80) (edge g15) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g81 : Edges 10 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (9,8)]

def g82 : Edges 8 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (7,6)]

def g83 : Edges 4 := [(0,1), (2,0), (3,2)]

theorem boundg83 : Universal (edge g83) 4 :=
  LeafCertificates.relabel g83 g62 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg62) (by decide)

def g82p2 : Rule (edge g82) :=
  labelled_rule g82 g83 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @boundg83) (by exact @boundg2) (by decide) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g64 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg64) (by exact @boundg54) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 10 :=
  by_window ([g82p2, g82p0] : List (Rule (edge g82))).get 10 2 3 (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 10 :=
  combine_pieces g81 g82 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg82) (by exact @boundg4) (by decide) (by decide)

def g80p2 : Rule (edge g80) :=
  labelled_rule g80 g4 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 10 (by exact @boundg4) (by exact @boundg81) (by decide) (by decide)

def g84 : Edges 12 := [(0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9), (10,0), (11,10)]

def g85 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,5)]

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g63 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    3 3 (by exact @boundg63) (by exact @boundg2) (by decide) (by decide)

def g85p0 : Rule (edge g85) :=
  labelled_rule g85 g64 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 6 (by exact @boundg64) (by exact @boundg6) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 9 :=
  by_window ([g85p1, g85p0] : List (Rule (edge g85))).get 9 2 3 (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 14 :=
  combine_pieces g84 g85 g59 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 7 (by exact @boundg85) (by exact @boundg59) (by decide) (by decide)

def g80p1 : Rule (edge g80) :=
  labelled_rule g80 g84 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @boundg84) (by exact @boundg8) (by decide) (by decide)

def g80p7 : Rule (edge g80) :=
  labelled_rule g80 g74 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8]).get
    12 3 (by exact @boundg74) (by exact @boundg2) (by decide) (by decide)

def g86 : Edges 12 := [(0,1), (0,7), (2,1), (2,3), (2,4), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g86) 17 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g86) middle6grade 17 6 8 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,false,0), (11,0,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g86) (edge g15) middle6grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g87 : Edges 9 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0)]

def g88 : Edges 7 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0)]

theorem boundg88 : Universal (edge g88) 9 :=
  LeafCertificates.relabel g88 PendantCorners07.g48 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

theorem boundg87 : Universal (edge g87) 9 :=
  combine_pieces g87 g88 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg88) (by exact @boundg4) (by decide) (by decide)

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g4 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 9 (by exact @boundg4) (by exact @boundg87) (by decide) (by decide)

def g89 : Edges 11 := [(0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9), (10,0)]

theorem boundg89 : Universal (edge g89) 13 :=
  combine_pieces g89 g60 g59 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg60) (by exact @boundg59) (by decide) (by decide)

def g86p1 : Rule (edge g86) :=
  labelled_rule g86 g89 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg89) (by exact @boundg8) (by decide) (by decide)

def g86p7 : Rule (edge g86) :=
  labelled_rule g86 g73 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7]).get
    11 3 (by exact @boundg73) (by exact @boundg2) (by decide) (by decide)

def g90 : Edges 11 := [(0,1), (0,7), (2,1), (2,3), (2,4), (5,2), (6,2), (7,8), (7,9), (7,10)]

noncomputable def middle7grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g90) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g90) middle7grade 15 5 7 {7}
    [(0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g90) (edge g15) middle7grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g91 : Edges 8 := [(0,1), (0,4), (4,5), (4,6), (4,7)]

theorem boundg91 : Universal (edge g91) 8 :=
  combine_pieces g91 g55 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg55) (by exact @boundg4) (by decide) (by decide)

def g90p2 : Rule (edge g90) :=
  labelled_rule g90 g4 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg4) (by exact @boundg91) (by decide) (by decide)

def g92 : Edges 10 := [(0,6), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9)]

theorem boundg92 : Universal (edge g92) 12 :=
  LeafCertificates.relabel g92 PendantCases.g380 ([9, 0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg380) (by decide)

def g90p1 : Rule (edge g90) :=
  labelled_rule g90 g92 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg92) (by exact @boundg8) (by decide) (by decide)

def g93 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,7), (6,8), (6,9)]

def g94 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

theorem boundg94 : Universal (edge g94) 9 :=
  LeafCertificates.relabel g94 g32 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg32) (by decide)

theorem boundg93 : Universal (edge g93) 12 :=
  combine_pieces g93 g94 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg94) (by exact @boundg6) (by decide) (by decide)

def g90p0 : Rule (edge g90) :=
  labelled_rule g90 g8 g93 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg8) (by exact @boundg93) (by decide) (by decide)

def g90p7 : Rule (edge g90) :=
  labelled_rule g90 g79 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    10 3 (by exact @boundg79) (by exact @boundg2) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 15 :=
  ScoreSeed.by_scores ([g90p2, g90p1, g90p0, g90p7] : List (Rule (edge g90))).get 15 5 7 (by decide) middle7

def g86p11 : Rule (edge g86) :=
  labelled_rule g86 g8 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ())]).get
    0 15 (by exact @boundg8) (by exact @boundg90) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 17 :=
  ScoreSeed.by_scores ([g86p2, g86p1, g86p7, g86p11] : List (Rule (edge g86))).get 17 6 8 (by decide) middle6

def g80p12 : Rule (edge g80) :=
  labelled_rule g80 g8 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ())]).get
    0 17 (by exact @boundg8) (by exact @boundg86) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 19 :=
  ScoreSeed.by_scores ([g80p2, g80p1, g80p7, g80p12] : List (Rule (edge g80))).get 19 7 9 (by decide) middle5

def g65p13 : Rule (edge g65) :=
  labelled_rule g65 g8 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ())]).get
    0 19 (by exact @boundg8) (by exact @boundg80) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 21 :=
  ScoreSeed.by_scores ([g65p2, g65p1, g65p7, g65p13] : List (Rule (edge g65))).get 21 8 10 (by decide) middle2

def g56p13 : Rule (edge g56) :=
  labelled_rule g56 g8 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13)]).get
    0 21 (by exact @boundg8) (by exact @boundg65) (by decide) (by decide)

def g56p0 : Rule (edge g56) :=
  labelled_rule g56 g53 g93 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 12 (by exact @boundg53) (by exact @boundg93) (by decide) (by decide)

def g95 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (8,7), (9,8), (10,8)]

noncomputable def middle8grade : Fin 11 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g95) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g95) middle8grade 15 4 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g95) (edge g15) middle8grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g96 : Edges 8 := [(0,1), (4,0), (5,4), (6,5), (7,5)]

theorem boundg96 : Universal (edge g96) 8 :=
  combine_pieces g96 g52 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg52) (by exact @boundg4) (by decide) (by decide)

def g95p2 : Rule (edge g95) :=
  labelled_rule g95 g4 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg4) (by exact @boundg96) (by decide) (by decide)

def g97 : Edges 10 := [(1,2), (1,3), (4,1), (5,1), (6,0), (7,6), (8,7), (9,7)]

def g98 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg98 : Universal (edge g98) 6 :=
  LeafCertificates.relabel g98 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg97 : Universal (edge g97) 11 :=
  combine_pieces g97 g59 g98 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 6 (by exact @boundg59) (by exact @boundg98) (by decide) (by decide)

def g95p1 : Rule (edge g95) :=
  labelled_rule g95 g97 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg97) (by exact @boundg8) (by decide) (by decide)

def g95p9 : Rule (edge g95) :=
  labelled_rule g95 g8 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg8) (by exact @boundg70) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 15 :=
  ScoreSeed.by_scores ([g95p2, g95p1, g95p9] : List (Rule (edge g95))).get 15 4 7 (by decide) middle8

def g56p7 : Rule (edge g56) :=
  labelled_rule g56 g95 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg95) (by exact @boundg2) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 23 :=
  ScoreSeed.by_scores ([g56p2, g56p1, g56p13, g56p0, g56p7] : List (Rule (edge g56))).get 23 8 11 (by decide) middle1

def g49p5 : Rule (edge g49) :=
  labelled_rule g49 g8 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @boundg8) (by exact @boundg56) (by decide) (by decide)

theorem proofr2s0 : Universal (edge g49) 28 :=
  by_window ([g49p2, g49p5] : List (Rule (edge g49))).get 28 0 13 (by decide) (by decide)

theorem fixed2s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 0 false) 28 :=
  SingleCatalog.placed _ g49 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr2s0) (by decide)

def cell2s0 : ShortWindow.Cell := ⟨2,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 12 true (edge ForkSavingsGroup0.g28) 0
    ForkSavingsGroup0.site002Labels ForkSavingsGroup0.site002Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed2s0)⟩

def g99 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g100 : Edges 12 := [(0,1), (0,4), (4,5), (4,6), (4,7), (8,0), (9,8), (9,10), (9,11)]

def g101 : Edges 10 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9)]

def g102 : Edges 9 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,0)]

theorem boundg102 : Universal (edge g102) 9 :=
  LeafCertificates.relabel g102 g87 ([0, 1, 4, 5, 6, 7, 8, 2, 3]).get false (by decide) (by decide) (by exact @boundg87) (by decide)

def g101p7 : Rule (edge g101) :=
  labelled_rule g101 g8 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg8) (by exact @boundg102) (by decide) (by decide)

def g101p0 : Rule (edge g101) :=
  labelled_rule g101 g29 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @boundg29) (by exact @boundg54) (by decide) (by decide)

def g101p6 : Rule (edge g101) :=
  labelled_rule g101 g23 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg23) (by exact @boundg55) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 14 :=
  by_window ([g101p7, g101p0, g101p6] : List (Rule (edge g101))).get 14 0 6 (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 14 :=
  combine_pieces g100 g101 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg101) (by exact @boundg4) (by decide) (by decide)

def g99p2 : Rule (edge g99) :=
  labelled_rule g99 g2 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 14 (by exact @boundg2) (by exact @boundg100) (by decide) (by decide)

def g103 : Edges 15 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0)]

def g104 : Edges 13 := [(0,1), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0)]

def g104p2 : Rule (edge g104) :=
  labelled_rule g104 g2 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @boundg2) (by exact @boundg87) (by decide) (by decide)

def g105 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g106 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

theorem boundg106 : Universal (edge g106) 11 :=
  LeafCertificates.relabel g106 PendantCases.g671 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

theorem boundg105 : Universal (edge g105) 13 :=
  combine_pieces g105 g106 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg106) (by exact @boundg6) (by decide) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g15 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg15) (by exact @boundg105) (by decide) (by decide)

def g104p5 : Rule (edge g104) :=
  labelled_rule g104 g8 g86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg8) (by exact @boundg86) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 18 :=
  by_window ([g104p2, g104p0, g104p5] : List (Rule (edge g104))).get 18 0 9 (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 18 :=
  combine_pieces g103 g104 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg104) (by exact @boundg4) (by decide) (by decide)

def g99p13 : Rule (edge g99) :=
  labelled_rule g99 g8 g103 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg8) (by exact @boundg103) (by decide) (by decide)

theorem targetg99at28 : Universal (edge g99) 28 :=
  by_window ([g99p2, g99p13] : List (Rule (edge g99))).get 28 0 14 (by decide) (by decide)

theorem fixed2s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 0 true) 28 :=
  SingleCatalog.placed _ g99 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg99at28) (by decide)

def cell2s1 : ShortWindow.Cell := ⟨2,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g9) 12 true (edge ForkSavingsGroup0.g28) 0
    ForkSavingsGroup0.site002Labels ForkSavingsGroup0.site002Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed2s1)⟩

def g107 : Edges 16 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g108 : Edges 11 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (8,7), (9,8), (10,8)]

def g109 : Edges 4 := []

theorem boundg108 : Universal (edge g108) 14 :=
  combine_pieces g108 g3 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg3) (by exact @boundg15) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 4 :=
  LeafCertificates.relabel g109 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g107p2 : Rule (edge g107) :=
  labelled_rule g107 g108 g109 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg108) (by exact @boundg109) (by decide) (by decide)

def g110 : Edges 15 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,12)]

def g111 : Edges 10 := [(0,1), (1,3), (1,4), (1,5), (2,1), (7,6), (8,7), (9,7)]

theorem boundg111 : Universal (edge g111) 11 :=
  LeafCertificates.relabel g111 PortBatch.g432 ([8, 5, 9, 4, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg432) (by decide)

def g110p0 : Rule (edge g110) :=
  labelled_rule g110 g111 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg111) (by exact @boundg6) (by decide) (by decide)

def g110p2 : Rule (edge g110) :=
  labelled_rule g110 g108 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @boundg108) (by exact @boundg2) (by decide) (by decide)

def g112 : Edges 14 := [(0,6), (1,0), (1,2), (2,4), (2,5), (3,2), (6,7), (6,8), (6,9), (10,0), (11,10), (12,11), (13,11)]

def g113 : Edges 9 := [(0,1), (1,3), (1,4), (2,1), (6,5), (7,6), (8,6)]

def g114 : Edges 5 := [(0,1), (1,3), (1,4), (2,1)]

theorem boundg114 : Universal (edge g114) 7 :=
  LeafCertificates.relabel g114 g59 ([3, 0, 4, 1, 2]).get false (by decide) (by decide) (by exact @boundg59) (by decide)

theorem boundg113 : Universal (edge g113) 10 :=
  combine_pieces g113 g114 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 5 (by exact @boundg114) (by exact @boundg53) (by decide) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g113 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg113) (by exact @boundg6) (by decide) (by decide)

def g112p2 : Rule (edge g112) :=
  labelled_rule g112 g108 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg108) (by exact @boundg4) (by decide) (by decide)

def g115 : Edges 13 := [(0,5), (1,0), (1,2), (2,4), (3,2), (5,6), (5,7), (5,8), (9,0), (10,9), (11,10), (12,10)]

def g116 : Edges 8 := [(0,1), (1,3), (2,1), (5,4), (6,5), (7,5)]

def g117 : Edges 4 := [(0,1), (1,3), (2,1)]

theorem boundg117 : Universal (edge g117) 5 :=
  LeafCertificates.relabel g117 g53 ([2, 1, 3, 0]).get false (by decide) (by decide) (by exact @boundg53) (by decide)

theorem boundg116 : Universal (edge g116) 9 :=
  combine_pieces g116 g117 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]).get
    5 5 (by exact @boundg117) (by exact @boundg53) (by decide) (by decide)

def g115p0 : Rule (edge g115) :=
  labelled_rule g115 g116 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 6 (by exact @boundg116) (by exact @boundg6) (by decide) (by decide)

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g108 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg108) (by exact @boundg15) (by decide) (by decide)

def g118 : Edges 9 := [(1,0), (1,2), (2,4), (3,2), (5,0), (6,5), (7,6), (8,6)]

def g119 : Edges 8 := [(1,3), (2,1), (4,0), (5,4), (6,5), (7,5)]

def g120 : Edges 3 := [(0,2), (1,0)]

theorem boundg120 : Universal (edge g120) 3 :=
  LeafCertificates.relabel g120 g63 ([1, 2, 0]).get false (by decide) (by decide) (by exact @boundg63) (by decide)

theorem boundg119 : Universal (edge g119) 8 :=
  combine_pieces g119 g98 g120 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg98) (by exact @boundg120) (by decide) (by decide)

def g118p1 : Rule (edge g118) :=
  labelled_rule g118 g8 g119 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg8) (by exact @boundg119) (by decide) (by decide)

def g121 : Edges 5 := [(1,0), (1,2), (2,4), (3,2)]

theorem boundg121 : Universal (edge g121) 5 :=
  LeafCertificates.relabel g121 PortBatch.g314 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g118p5 : Rule (edge g118) :=
  labelled_rule g118 g10 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg10) (by exact @boundg121) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 12 :=
  by_window ([g118p1, g118p5] : List (Rule (edge g118))).get 12 0 5 (by decide) (by decide)

def g115p5 : Rule (edge g115) :=
  labelled_rule g115 g118 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg118) (by exact @boundg2) (by decide) (by decide)

def g122 : Edges 12 := [(0,4), (1,0), (1,2), (3,2), (4,5), (4,6), (4,7), (8,0), (9,8), (10,9), (11,9)]

def g123 : Edges 7 := [(0,1), (2,1), (4,3), (5,4), (6,4)]

def g124 : Edges 3 := [(0,1), (2,1)]

theorem boundg124 : Universal (edge g124) 4 :=
  LeafCertificates.relabel g124 g40 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg40) (by decide)

theorem boundg123 : Universal (edge g123) 8 :=
  combine_pieces g123 g124 g53 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]).get
    4 5 (by exact @boundg124) (by exact @boundg53) (by decide) (by decide)

def g122p0 : Rule (edge g122) :=
  labelled_rule g122 g123 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 6 (by exact @boundg123) (by exact @boundg6) (by decide) (by decide)

def g122p2 : Rule (edge g122) :=
  labelled_rule g122 g108 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg108) (by exact @boundg8) (by decide) (by decide)

def g125 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,5), (7,5)]

def g126 : Edges 7 := [(2,1), (3,0), (4,3), (5,4), (6,4)]

theorem boundg126 : Universal (edge g126) 7 :=
  LeafCertificates.relabel g126 PortBatch.g257 ([4, 6, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

def g125p1 : Rule (edge g125) :=
  labelled_rule g125 g8 g126 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg8) (by exact @boundg126) (by decide) (by decide)

def g127 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg127 : Universal (edge g127) 4 :=
  LeafCertificates.relabel g127 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g125p4 : Rule (edge g125) :=
  labelled_rule g125 g10 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg10) (by exact @boundg127) (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 11 :=
  by_window ([g125p1, g125p4] : List (Rule (edge g125))).get 11 0 4 (by decide) (by decide)

def g122p4 : Rule (edge g122) :=
  labelled_rule g122 g125 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg125) (by exact @boundg2) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 17 :=
  by_window ([g122p0, g122p2, g122p4] : List (Rule (edge g122))).get 17 8 0 (by decide) (by decide)

def g115p4 : Rule (edge g115) :=
  labelled_rule g115 g122 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg122) (by exact @boundg8) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 18 :=
  by_window ([g115p0, g115p2, g115p5, g115p4] : List (Rule (edge g115))).get 18 9 0 (by decide) (by decide)

def g112p4 : Rule (edge g112) :=
  labelled_rule g112 g115 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg115) (by exact @boundg8) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 20 :=
  by_window ([g112p0, g112p2, g112p4] : List (Rule (edge g112))).get 20 10 0 (by decide) (by decide)

def g110p4 : Rule (edge g110) :=
  labelled_rule g110 g112 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg112) (by exact @boundg8) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 23 :=
  by_window ([g110p0, g110p2, g110p4] : List (Rule (edge g110))).get 23 11 0 (by decide) (by decide)

def g107p4 : Rule (edge g107) :=
  labelled_rule g107 g110 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg110) (by exact @boundg8) (by decide) (by decide)

theorem proofr3s0 : Universal (edge g107) 28 :=
  by_window ([g107p2, g107p4] : List (Rule (edge g107))).get 28 14 0 (by decide) (by decide)

theorem fixed3s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g45) 0 0 false) 28 :=
  SingleCatalog.placed _ g107 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr3s0) (by decide)

def cell3s1 : ShortWindow.Cell := ⟨3,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 8 false (edge ForkSavingsGroup0.g45) 0
    ForkSavingsGroup0.site003Labels ForkSavingsGroup0.site003Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed3s0)⟩

def g128 : Edges 16 := [(0,8), (1,0), (1,2), (2,4), (2,5), (2,6), (2,7), (3,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g129 : Edges 11 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (8,7), (8,9), (8,10)]

theorem boundg129 : Universal (edge g129) 14 :=
  combine_pieces g129 g19 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg19) (by exact @boundg15) (by decide) (by decide)

def g128p2 : Rule (edge g128) :=
  labelled_rule g128 g129 g109 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg129) (by exact @boundg109) (by decide) (by decide)

def g130 : Edges 15 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14)]

def g130p2 : Rule (edge g130) :=
  labelled_rule g130 g129 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @boundg129) (by exact @boundg2) (by decide) (by decide)

def g131 : Edges 14 := [(0,7), (1,0), (1,2), (2,4), (2,5), (2,6), (3,2), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13)]

def g132 : Edges 10 := [(0,3), (1,0), (3,4), (3,5), (3,6), (7,0), (8,7), (8,9)]

theorem boundg132 : Universal (edge g132) 12 :=
  combine_pieces g132 g35 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg35) (by exact @boundg15) (by decide) (by decide)

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g132 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 3 (by exact @boundg132) (by exact @boundg2) (by decide) (by decide)

def g133 : Edges 13 := [(0,6), (1,0), (1,2), (2,4), (2,5), (3,2), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12)]

def g133p2 : Rule (edge g133) :=
  labelled_rule g133 g132 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 2 (by exact @boundg132) (by exact @boundg4) (by decide) (by decide)

def g134 : Edges 8 := [(0,1), (1,3), (1,4), (2,1), (6,5), (6,7)]

theorem boundg134 : Universal (edge g134) 9 :=
  LeafCertificates.relabel g134 PendantCases.g169 ([4, 3, 5, 6, 7, 1, 0, 2]).get false (by decide) (by decide) (by exact @PendantCases.boundg169) (by decide)

def g133p0 : Rule (edge g133) :=
  labelled_rule g133 g134 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7]).get
    9 6 (by exact @boundg134) (by exact @boundg6) (by decide) (by decide)

def g135 : Edges 12 := [(0,5), (1,0), (1,2), (2,4), (3,2), (5,6), (5,7), (5,8), (9,0), (10,9), (10,11)]

def g135p2 : Rule (edge g135) :=
  labelled_rule g135 g132 g15 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @boundg132) (by exact @boundg15) (by decide) (by decide)

def g136 : Edges 7 := [(0,1), (1,3), (2,1), (5,4), (5,6)]

theorem boundg136 : Universal (edge g136) 8 :=
  LeafCertificates.relabel g136 PortBatch.g391 ([2, 1, 3, 4, 5, 0, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

def g135p0 : Rule (edge g135) :=
  labelled_rule g135 g136 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5, .inl 6]).get
    8 6 (by exact @boundg136) (by exact @boundg6) (by decide) (by decide)

def g137 : Edges 8 := [(1,0), (1,2), (2,4), (3,2), (5,0), (6,5), (6,7)]

def g138 : Edges 7 := [(1,3), (2,1), (4,0), (5,4), (5,6)]

def g139 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg139 : Universal (edge g139) 4 :=
  LeafCertificates.relabel g139 g46 ([3, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg46) (by decide)

theorem boundg138 : Universal (edge g138) 7 :=
  combine_pieces g138 g139 g120 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg139) (by exact @boundg120) (by decide) (by decide)

def g137p1 : Rule (edge g137) :=
  labelled_rule g137 g8 g138 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg8) (by exact @boundg138) (by decide) (by decide)

def g137p5 : Rule (edge g137) :=
  labelled_rule g137 g37 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg37) (by exact @boundg121) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 10 :=
  by_window ([g137p1, g137p5] : List (Rule (edge g137))).get 10 0 5 (by decide) (by decide)

def g135p5 : Rule (edge g135) :=
  labelled_rule g135 g137 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg137) (by exact @boundg2) (by decide) (by decide)

def g140 : Edges 11 := [(0,4), (1,0), (1,2), (3,2), (4,5), (4,6), (4,7), (8,0), (9,8), (9,10)]

def g141 : Edges 7 := [(1,0), (1,2), (3,2), (4,0), (5,4), (5,6)]

def g142 : Edges 6 := [(2,1), (3,0), (4,3), (4,5)]

theorem boundg142 : Universal (edge g142) 6 :=
  LeafCertificates.relabel g142 PortPilot.g82 ([3, 5, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g141p1 : Rule (edge g141) :=
  labelled_rule g141 g8 g142 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg8) (by exact @boundg142) (by decide) (by decide)

def g141p4 : Rule (edge g141) :=
  labelled_rule g141 g37 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg37) (by exact @boundg127) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 8 :=
  by_window ([g141p1, g141p4] : List (Rule (edge g141))).get 8 0 4 (by decide) (by decide)

def g140p4 : Rule (edge g140) :=
  labelled_rule g140 g141 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg141) (by exact @boundg2) (by decide) (by decide)

def g140p2 : Rule (edge g140) :=
  labelled_rule g140 g132 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg132) (by exact @boundg8) (by decide) (by decide)

def g143 : Edges 6 := [(0,1), (2,1), (4,3), (4,5)]

theorem boundg143 : Universal (edge g143) 7 :=
  LeafCertificates.relabel g143 PendantCorners06.g64 ([4, 0, 5, 2, 1, 3]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg64) (by decide)

def g140p0 : Rule (edge g140) :=
  labelled_rule g140 g143 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5]).get
    7 6 (by exact @boundg143) (by exact @boundg6) (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 15 :=
  by_window ([g140p4, g140p2, g140p0] : List (Rule (edge g140))).get 15 7 0 (by decide) (by decide)

def g135p4 : Rule (edge g135) :=
  labelled_rule g135 g140 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg140) (by exact @boundg8) (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 16 :=
  by_window ([g135p2, g135p0, g135p5, g135p4] : List (Rule (edge g135))).get 16 8 0 (by decide) (by decide)

def g133p4 : Rule (edge g133) :=
  labelled_rule g133 g135 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg135) (by exact @boundg8) (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 18 :=
  by_window ([g133p2, g133p0, g133p4] : List (Rule (edge g133))).get 18 9 0 (by decide) (by decide)

def g131p4 : Rule (edge g131) :=
  labelled_rule g131 g133 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg133) (by exact @boundg8) (by decide) (by decide)

def g144 : Edges 9 := [(0,1), (1,3), (1,4), (1,5), (2,1), (7,6), (7,8)]

def g145 : Edges 6 := [(0,1), (1,3), (1,4), (1,5), (2,1)]

theorem boundg145 : Universal (edge g145) 9 :=
  LeafCertificates.relabel g145 g94 ([4, 1, 5, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg94) (by decide)

theorem boundg144 : Universal (edge g144) 10 :=
  combine_pieces g144 g145 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @boundg145) (by exact @boundg40) (by decide) (by decide)

def g131p0 : Rule (edge g131) :=
  labelled_rule g131 g144 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8]).get
    10 6 (by exact @boundg144) (by exact @boundg6) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 21 :=
  by_window ([g131p2, g131p4, g131p0] : List (Rule (edge g131))).get 21 10 0 (by decide) (by decide)

def g130p13 : Rule (edge g130) :=
  labelled_rule g130 g131 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inr ()), .inl 13]).get
    21 0 (by exact @boundg131) (by exact @boundg8) (by decide) (by decide)

def g146 : Edges 10 := [(0,1), (1,3), (1,4), (1,5), (2,1), (7,6), (7,8), (7,9)]

theorem boundg146 : Universal (edge g146) 12 :=
  LeafCertificates.relabel g146 g93 ([4, 1, 5, 0, 2, 3, 7, 6, 8, 9]).get false (by decide) (by decide) (by exact @boundg93) (by decide)

def g130p0 : Rule (edge g130) :=
  labelled_rule g130 g146 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 6 (by exact @boundg146) (by exact @boundg6) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 24 :=
  by_window ([g130p2, g130p13, g130p0] : List (Rule (edge g130))).get 24 12 0 (by decide) (by decide)

def g128p4 : Rule (edge g128) :=
  labelled_rule g128 g130 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg130) (by exact @boundg8) (by decide) (by decide)

theorem proofr3s1 : Universal (edge g128) 28 :=
  by_window ([g128p2, g128p4] : List (Rule (edge g128))).get 28 14 0 (by decide) (by decide)

theorem fixed3s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g45) 0 0 true) 28 :=
  SingleCatalog.placed _ g128 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr3s1) (by decide)

def cell3s0 : ShortWindow.Cell := ⟨3,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 8 false (edge ForkSavingsGroup0.g45) 0
    ForkSavingsGroup0.site003Labels ForkSavingsGroup0.site003Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed3s1)⟩

def g147 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g148 : Edges 11 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0), (8,7), (9,8), (10,8)]

theorem boundg148 : Universal (edge g148) 13 :=
  combine_pieces g148 g51 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg51) (by exact @boundg15) (by decide) (by decide)

def g147p2 : Rule (edge g147) :=
  labelled_rule g147 g109 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 13 (by exact @boundg109) (by exact @boundg148) (by decide) (by decide)

def g149 : Edges 15 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,12)]

def g149p2 : Rule (edge g149) :=
  labelled_rule g149 g2 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 13 (by exact @boundg2) (by exact @boundg148) (by decide) (by decide)

def g150 : Edges 14 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (11,10), (12,11), (13,11)]

def g150p2 : Rule (edge g150) :=
  labelled_rule g150 g4 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @boundg4) (by exact @boundg148) (by decide) (by decide)

def g151 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,6), (5,7), (5,8)]

def g152 : Edges 5 := [(1,0), (1,2), (3,1), (4,1)]

theorem boundg152 : Universal (edge g152) 7 :=
  LeafCertificates.relabel g152 g114 ([3, 1, 4, 0, 2]).get false (by decide) (by decide) (by exact @boundg114) (by decide)

theorem boundg151 : Universal (edge g151) 11 :=
  combine_pieces g151 g152 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 6 (by exact @boundg152) (by exact @boundg6) (by decide) (by decide)

def g150p0 : Rule (edge g150) :=
  labelled_rule g150 g53 g151 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg53) (by exact @boundg151) (by decide) (by decide)

def g153 : Edges 13 := [(0,1), (0,5), (2,1), (2,3), (4,2), (5,6), (5,7), (5,8), (9,0), (10,9), (11,10), (12,10)]

def g154 : Edges 8 := [(1,0), (1,2), (3,1), (4,5), (4,6), (4,7)]

theorem boundg154 : Universal (edge g154) 9 :=
  LeafCertificates.relabel g154 PortBatch.g374 ([6, 0, 7, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

def g153p0 : Rule (edge g153) :=
  labelled_rule g153 g53 g154 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 9 (by exact @boundg53) (by exact @boundg154) (by decide) (by decide)

def g153p2 : Rule (edge g153) :=
  labelled_rule g153 g15 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg15) (by exact @boundg148) (by decide) (by decide)

def g155 : Edges 12 := [(0,1), (0,4), (2,1), (2,3), (4,5), (4,6), (4,7), (8,0), (9,8), (10,9), (11,9)]

def g156 : Edges 7 := [(1,0), (1,2), (3,4), (3,5), (3,6)]

theorem boundg156 : Universal (edge g156) 8 :=
  LeafCertificates.relabel g156 PortBatch.g655 ([5, 4, 6, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

def g155p0 : Rule (edge g155) :=
  labelled_rule g155 g53 g156 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg53) (by exact @boundg156) (by decide) (by decide)

def g155p2 : Rule (edge g155) :=
  labelled_rule g155 g8 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg8) (by exact @boundg148) (by decide) (by decide)

def g157 : Edges 9 := [(0,1), (0,4), (2,1), (2,3), (4,5), (4,6), (4,7), (8,0)]

def g158 : Edges 8 := [(0,3), (1,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg158 : Universal (edge g158) 8 :=
  combine_pieces g158 g60 g37 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg60) (by exact @boundg37) (by decide) (by decide)

def g157p1 : Rule (edge g157) :=
  labelled_rule g157 g158 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg158) (by exact @boundg8) (by decide) (by decide)

def g159 : Edges 5 := [(0,1), (2,1), (2,3), (4,0)]

theorem boundg159 : Universal (edge g159) 5 :=
  PortSmall.certified g159 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([3, 4, 0, 1, 2]).get, ([0, 1, 3, 4, 2]).get, ([0, 2, 1, 3, 4]).get, ([0, 3, 1, 2, 4]).get, ([1, 2, 4, 0, 3]).get, ([2, 0, 3, 4, 1]).get, ([2, 4, 3, 1, 0]).get] (by decide) (by decide) (by decide)

def g157p4 : Rule (edge g157) :=
  labelled_rule g157 g159 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4]).get
    5 3 (by exact @boundg159) (by exact @boundg2) (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 11 :=
  by_window ([g157p1, g157p4] : List (Rule (edge g157))).get 11 5 0 (by decide) (by decide)

def g155p9 : Rule (edge g155) :=
  labelled_rule g155 g4 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 11 (by exact @boundg4) (by exact @boundg157) (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 16 :=
  by_window ([g155p0, g155p2, g155p9] : List (Rule (edge g155))).get 16 0 8 (by decide) (by decide)

def g153p4 : Rule (edge g153) :=
  labelled_rule g153 g8 g155 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg8) (by exact @boundg155) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 18 :=
  by_window ([g153p0, g153p2, g153p4] : List (Rule (edge g153))).get 18 0 9 (by decide) (by decide)

def g150p4 : Rule (edge g150) :=
  labelled_rule g150 g8 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg8) (by exact @boundg153) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 22 :=
  by_window ([g150p2, g150p0, g150p4] : List (Rule (edge g150))).get 22 0 11 (by decide) (by decide)

def g149p4 : Rule (edge g149) :=
  labelled_rule g149 g8 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg8) (by exact @boundg150) (by decide) (by decide)

def g160 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,7), (6,8), (6,9)]

theorem boundg160 : Universal (edge g160) 12 :=
  LeafCertificates.relabel g160 g31 ([4, 1, 5, 0, 2, 3, 7, 6, 8, 9]).get false (by decide) (by decide) (by exact @boundg31) (by decide)

def g149p0 : Rule (edge g149) :=
  labelled_rule g149 g53 g160 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 12 (by exact @boundg53) (by exact @boundg160) (by decide) (by decide)

def g161 : Edges 12 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (7,8), (7,9), (7,10), (11,0)]

noncomputable def middle9grade : Fin 12 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g161) 17 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g161) middle9grade 17 6 8 {2}
    [(1,2,true,0), (4,2,false,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,false,0), (6,2,false,0), (11,0,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g161) (edge g15) middle9grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g162 : Edges 8 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0)]

theorem boundg162 : Universal (edge g162) 9 :=
  combine_pieces g162 g88 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg88) (by exact @boundg15) (by decide) (by decide)

def g161p2 : Rule (edge g161) :=
  labelled_rule g161 g2 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 9 (by exact @boundg2) (by exact @boundg162) (by decide) (by decide)

def g163 : Edges 11 := [(0,6), (1,2), (3,1), (4,1), (5,1), (6,7), (6,8), (6,9), (10,0)]

def g164 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

theorem boundg164 : Universal (edge g164) 7 :=
  LeafCertificates.relabel g164 g30 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg30) (by decide)

theorem boundg163 : Universal (edge g163) 13 :=
  combine_pieces g163 g60 g164 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg60) (by exact @boundg164) (by decide) (by decide)

def g161p1 : Rule (edge g161) :=
  labelled_rule g161 g163 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg163) (by exact @boundg8) (by decide) (by decide)

def g161p0 : Rule (edge g161) :=
  labelled_rule g161 g15 g160 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 12 (by exact @boundg15) (by exact @boundg160) (by decide) (by decide)

def g165 : Edges 8 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,0)]

def g166 : Edges 7 := [(1,2), (3,1), (4,1), (5,1), (6,0)]

theorem boundg166 : Universal (edge g166) 7 :=
  LeafCertificates.relabel g166 g48 ([5, 1, 4, 0, 2, 3, 6]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

def g165p1 : Rule (edge g165) :=
  labelled_rule g165 g166 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg166) (by exact @boundg8) (by decide) (by decide)

def g167 : Edges 4 := [(0,1), (3,0)]

theorem boundg167 : Universal (edge g167) 4 :=
  LeafCertificates.relabel g167 PortBatch.g312 ([0, 2, 3, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

def g165p2 : Rule (edge g165) :=
  labelled_rule g165 g2 g167 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    3 4 (by exact @boundg2) (by exact @boundg167) (by decide) (by decide)

theorem boundg165 : Universal (edge g165) 11 :=
  by_window ([g165p1, g165p2] : List (Rule (edge g165))).get 11 3 0 (by decide) (by decide)

def g161p7 : Rule (edge g161) :=
  labelled_rule g161 g165 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7]).get
    11 3 (by exact @boundg165) (by exact @boundg2) (by decide) (by decide)

def g168 : Edges 11 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0)]

noncomputable def middle10grade : Fin 11 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g168) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g168) middle10grade 16 7 8 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (6,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,0,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g168) (edge g15) middle10grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g169 : Edges 10 := [(0,5), (1,2), (3,1), (4,1), (5,6), (5,7), (5,8), (9,0)]

def g170 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg170 : Universal (edge g170) 5 :=
  LeafCertificates.relabel g170 g117 ([1, 3, 0, 2]).get false (by decide) (by decide) (by exact @boundg117) (by decide)

theorem boundg169 : Universal (edge g169) 11 :=
  combine_pieces g169 g60 g170 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg60) (by exact @boundg170) (by decide) (by decide)

def g168p1 : Rule (edge g168) :=
  labelled_rule g168 g169 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg169) (by exact @boundg8) (by decide) (by decide)

def g168p2 : Rule (edge g168) :=
  labelled_rule g168 g4 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @boundg4) (by exact @boundg162) (by decide) (by decide)

def g171 : Edges 10 := [(0,1), (0,5), (2,1), (2,3), (4,2), (5,6), (5,7), (5,8), (9,0)]

def g172 : Edges 9 := [(0,4), (1,2), (3,1), (4,5), (4,6), (4,7), (8,0)]

def g173 : Edges 3 := [(0,1), (2,0)]

theorem boundg173 : Universal (edge g173) 3 :=
  LeafCertificates.relabel g173 g120 ([0, 2, 1]).get false (by decide) (by decide) (by exact @boundg120) (by decide)

theorem boundg172 : Universal (edge g172) 9 :=
  combine_pieces g172 g60 g173 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg60) (by exact @boundg173) (by decide) (by decide)

def g171p1 : Rule (edge g171) :=
  labelled_rule g171 g172 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg172) (by exact @boundg8) (by decide) (by decide)

def g174 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (5,0)]

theorem boundg174 : Universal (edge g174) 7 :=
  LeafCertificates.relabel g174 PortBatch.g315 ([2, 1, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg315) (by decide)

def g171p5 : Rule (edge g171) :=
  labelled_rule g171 g174 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5]).get
    7 3 (by exact @boundg174) (by exact @boundg2) (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 14 :=
  by_window ([g171p1, g171p5] : List (Rule (edge g171))).get 14 7 0 (by decide) (by decide)

def g168p4 : Rule (edge g168) :=
  labelled_rule g168 g8 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg8) (by exact @boundg171) (by decide) (by decide)

def g175 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,0)]

theorem boundg175 : Universal (edge g175) 9 :=
  LeafCertificates.relabel g175 PortBatch.g351 ([2, 1, 0, 4, 5, 6, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg351) (by decide)

def g168p6 : Rule (edge g168) :=
  labelled_rule g168 g175 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6]).get
    9 3 (by exact @boundg175) (by exact @boundg2) (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 16 :=
  ScoreSeed.by_scores ([g168p1, g168p2, g168p4, g168p6] : List (Rule (edge g168))).get 16 7 8 (by decide) middle10

def g161p4 : Rule (edge g161) :=
  labelled_rule g161 g8 g168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg8) (by exact @boundg168) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 17 :=
  ScoreSeed.by_scores ([g161p2, g161p1, g161p0, g161p7, g161p4] : List (Rule (edge g161))).get 17 6 8 (by decide) middle9

def g149p12 : Rule (edge g149) :=
  labelled_rule g149 g4 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1]).get
    2 17 (by exact @boundg4) (by exact @boundg161) (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 24 :=
  by_window ([g149p2, g149p4, g149p0, g149p12] : List (Rule (edge g149))).get 24 0 12 (by decide) (by decide)

def g147p4 : Rule (edge g147) :=
  labelled_rule g147 g8 g149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg8) (by exact @boundg149) (by decide) (by decide)

theorem proofr4s0 : Universal (edge g147) 28 :=
  by_window ([g147p2, g147p4] : List (Rule (edge g147))).get 28 0 13 (by decide) (by decide)

theorem fixed4s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g54) 0 0 false) 28 :=
  SingleCatalog.placed _ g147 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr4s0) (by decide)

def cell4s0 : ShortWindow.Cell := ⟨4,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 12 true (edge ForkSavingsGroup0.g54) 0
    ForkSavingsGroup0.site004Labels ForkSavingsGroup0.site004Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed4s0)⟩

def g176 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g177 : Edges 11 := [(0,1), (0,3), (3,4), (3,5), (3,6), (7,0), (8,7), (8,9), (8,10)]

theorem boundg177 : Universal (edge g177) 14 :=
  combine_pieces g177 g101 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg101) (by exact @boundg15) (by decide) (by decide)

def g176p2 : Rule (edge g176) :=
  labelled_rule g176 g109 g177 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 14 (by exact @boundg109) (by exact @boundg177) (by decide) (by decide)

def g178 : Edges 15 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0)]

def g179 : Edges 13 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0)]

def g179p2 : Rule (edge g179) :=
  labelled_rule g179 g109 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 9 (by exact @boundg109) (by exact @boundg162) (by decide) (by decide)

def g180 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g181 : Edges 7 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1)]

theorem boundg181 : Universal (edge g181) 11 :=
  LeafCertificates.relabel g181 PendantCases.g660 ([5, 0, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg660) (by decide)

theorem boundg180 : Universal (edge g180) 13 :=
  combine_pieces g180 g181 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg181) (by exact @boundg6) (by decide) (by decide)

def g179p0 : Rule (edge g179) :=
  labelled_rule g179 g15 g180 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg15) (by exact @boundg180) (by decide) (by decide)

def g179p4 : Rule (edge g179) :=
  labelled_rule g179 g8 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg8) (by exact @boundg161) (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 18 :=
  by_window ([g179p2, g179p0, g179p4] : List (Rule (edge g179))).get 18 0 9 (by decide) (by decide)

theorem boundg178 : Universal (edge g178) 18 :=
  combine_pieces g178 g179 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    18 2 (by exact @boundg179) (by exact @boundg4) (by decide) (by decide)

def g176p13 : Rule (edge g176) :=
  labelled_rule g176 g8 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg8) (by exact @boundg178) (by decide) (by decide)

theorem targetg176at28 : Universal (edge g176) 28 :=
  by_window ([g176p2, g176p13] : List (Rule (edge g176))).get 28 0 14 (by decide) (by decide)

theorem fixed4s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g54) 0 0 true) 28 :=
  SingleCatalog.placed _ g176 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg176at28) (by decide)

def cell4s1 : ShortWindow.Cell := ⟨4,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g44) 12 true (edge ForkSavingsGroup0.g54) 0
    ForkSavingsGroup0.site004Labels ForkSavingsGroup0.site004Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed4s1)⟩

def g182 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def g183 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

def g184 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg184 : Universal (edge g184) 6 :=
  LeafCertificates.relabel g184 g29 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg29) (by decide)

theorem boundg183 : Universal (edge g183) 13 :=
  combine_pieces g183 g181 g184 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg181) (by exact @boundg184) (by decide) (by decide)

def g182p0 : Rule (edge g182) :=
  labelled_rule g182 g53 g183 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg53) (by exact @boundg183) (by decide) (by decide)

def g185 : Edges 15 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0), (12,11), (13,12), (14,12)]

def g186 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7)]

theorem boundg186 : Universal (edge g186) 11 :=
  combine_pieces g186 g181 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg181) (by exact @boundg10) (by decide) (by decide)

def g185p0 : Rule (edge g185) :=
  labelled_rule g185 g53 g186 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg53) (by exact @boundg186) (by decide) (by decide)

def g187 : Edges 12 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0)]

def g187p0 : Rule (edge g187) :=
  labelled_rule g187 g15 g186 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg15) (by exact @boundg186) (by decide) (by decide)

def g188 : Edges 7 := [(0,1), (0,3), (4,3), (5,3), (6,0)]

theorem boundg188 : Universal (edge g188) 8 :=
  LeafCertificates.relabel g188 PortBatch.g946 ([0, 4, 6, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg946) (by decide)

def g187p2 : Rule (edge g187) :=
  labelled_rule g187 g109 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg109) (by exact @boundg188) (by decide) (by decide)

def g189 : Edges 11 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,0)]

noncomputable def middle11grade : Fin 11 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g189) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g189) middle11grade 15 4 7 {2}
    [(1,2,true,0), (4,2,false,0), (0,1,false,0), (7,0,true,0), (5,2,false,0), (8,7,false,0), (9,7,false,0), (6,2,false,0), (10,0,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g189) (edge g15) middle11grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g190 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (5,1), (7,6), (8,6)]

theorem boundg190 : Universal (edge g190) 10 :=
  LeafCertificates.relabel g190 g144 ([0, 1, 2, 3, 4, 5, 7, 6, 8]).get true (by decide) (by decide) (by exact @boundg144) (by decide)

def g189p0 : Rule (edge g189) :=
  labelled_rule g189 g15 g190 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 10 (by exact @boundg15) (by exact @boundg190) (by decide) (by decide)

def g191 : Edges 10 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (9,0)]

theorem boundg191 : Universal (edge g191) 11 :=
  combine_pieces g191 g165 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    11 2 (by exact @boundg165) (by exact @boundg4) (by decide) (by decide)

def g189p7 : Rule (edge g189) :=
  labelled_rule g189 g191 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg191) (by exact @boundg8) (by decide) (by decide)

def g189p2 : Rule (edge g189) :=
  labelled_rule g189 g2 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg2) (by exact @boundg188) (by decide) (by decide)

def g192 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (7,6), (8,6), (9,0)]

noncomputable def middle12grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g192) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g192) middle12grade 14 5 7 {2}
    [(1,2,true,0), (4,2,false,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (5,2,false,0), (9,0,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g192) (edge g15) middle12grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g193 : Edges 9 := [(0,1), (2,1), (2,3), (4,2), (5,2), (8,0)]

theorem boundg193 : Universal (edge g193) 9 :=
  combine_pieces g193 g175 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg175) (by exact @boundg4) (by decide) (by decide)

def g192p6 : Rule (edge g192) :=
  labelled_rule g192 g193 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg193) (by exact @boundg8) (by decide) (by decide)

def g194 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (6,5), (7,5)]

theorem boundg194 : Universal (edge g194) 9 :=
  LeafCertificates.relabel g194 g134 ([0, 1, 2, 3, 4, 6, 5, 7]).get true (by decide) (by decide) (by exact @boundg134) (by decide)

def g192p0 : Rule (edge g192) :=
  labelled_rule g192 g15 g194 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg15) (by exact @boundg194) (by decide) (by decide)

def g192p2 : Rule (edge g192) :=
  labelled_rule g192 g4 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg4) (by exact @boundg188) (by decide) (by decide)

def g195 : Edges 9 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (7,6), (8,0)]

def g196 : Edges 7 := [(1,0), (1,2), (3,1), (4,1), (6,5)]

theorem boundg196 : Universal (edge g196) 7 :=
  combine_pieces g196 g152 g64 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg152) (by exact @boundg64) (by decide) (by decide)

def g195p0 : Rule (edge g195) :=
  labelled_rule g195 g15 g196 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg15) (by exact @boundg196) (by decide) (by decide)

def g197 : Edges 6 := [(0,1), (0,3), (4,3), (5,0)]

theorem boundg197 : Universal (edge g197) 6 :=
  LeafCertificates.relabel g197 PortBatch.g482 ([0, 3, 4, 1, 2, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg482) (by decide)

def g195p2 : Rule (edge g195) :=
  labelled_rule g195 g4 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg4) (by exact @boundg197) (by decide) (by decide)

def g198 : Edges 8 := [(0,1), (0,5), (2,1), (2,3), (4,2), (6,5), (7,0)]

noncomputable def middle13grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g198) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g198) middle13grade 11 4 5 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (3,2,true,0), (6,5,false,0), (7,0,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g198) (edge g15) middle13grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g199 : Edges 6 := [(1,0), (1,2), (3,1), (5,4)]

theorem boundg199 : Universal (edge g199) 6 :=
  LeafCertificates.relabel g199 PortPilot.g15 ([2, 1, 3, 4, 0, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

def g198p0 : Rule (edge g198) :=
  labelled_rule g198 g15 g199 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg15) (by exact @boundg199) (by decide) (by decide)

def g200 : Edges 7 := [(0,4), (1,2), (3,1), (5,4), (6,0)]

theorem boundg200 : Universal (edge g200) 7 :=
  LeafCertificates.relabel g200 g138 ([4, 1, 2, 3, 5, 6, 0]).get true (by decide) (by decide) (by exact @boundg138) (by decide)

def g198p1 : Rule (edge g198) :=
  labelled_rule g198 g200 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg200) (by exact @boundg8) (by decide) (by decide)

def g201 : Edges 7 := [(0,1), (0,4), (2,1), (2,3), (5,4), (6,0)]

def g202 : Edges 5 := [(1,0), (1,2), (4,3)]

theorem boundg202 : Universal (edge g202) 5 :=
  LeafCertificates.relabel g202 PortPilot.g35 ([2, 1, 3, 0, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g201p0 : Rule (edge g201) :=
  labelled_rule g201 g15 g202 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg15) (by exact @boundg202) (by decide) (by decide)

def g201p2 : Rule (edge g201) :=
  labelled_rule g201 g8 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg8) (by exact @boundg197) (by decide) (by decide)

theorem boundg201 : Universal (edge g201) 10 :=
  by_window ([g201p0, g201p2] : List (Rule (edge g201))).get 10 0 5 (by decide) (by decide)

def g198p4 : Rule (edge g198) :=
  labelled_rule g198 g8 g201 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg8) (by exact @boundg201) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 11 :=
  ScoreSeed.by_scores ([g198p0, g198p1, g198p4] : List (Rule (edge g198))).get 11 4 5 (by decide) middle13

def g195p4 : Rule (edge g195) :=
  labelled_rule g195 g8 g198 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg8) (by exact @boundg198) (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 12 :=
  by_window ([g195p0, g195p2, g195p4] : List (Rule (edge g195))).get 12 0 6 (by decide) (by decide)

def g192p7 : Rule (edge g192) :=
  labelled_rule g192 g8 g195 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg8) (by exact @boundg195) (by decide) (by decide)

theorem boundg192 : Universal (edge g192) 14 :=
  ScoreSeed.by_scores ([g192p6, g192p0, g192p2, g192p7] : List (Rule (edge g192))).get 14 5 7 (by decide) middle12

def g189p4 : Rule (edge g189) :=
  labelled_rule g189 g8 g192 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg8) (by exact @boundg192) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 15 :=
  ScoreSeed.by_scores ([g189p0, g189p7, g189p2, g189p4] : List (Rule (edge g189))).get 15 4 7 (by decide) middle11

def g187p4 : Rule (edge g187) :=
  labelled_rule g187 g8 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg8) (by exact @boundg189) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 16 :=
  by_window ([g187p0, g187p2, g187p4] : List (Rule (edge g187))).get 16 0 8 (by decide) (by decide)

def g185p12 : Rule (edge g185) :=
  labelled_rule g185 g4 g187 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1]).get
    2 16 (by exact @boundg4) (by exact @boundg187) (by decide) (by decide)

def g203 : Edges 14 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,0), (11,10), (12,11), (13,11)]

def g203p0 : Rule (edge g203) :=
  labelled_rule g203 g53 g190 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 10 (by exact @boundg53) (by exact @boundg190) (by decide) (by decide)

def g203p11 : Rule (edge g203) :=
  labelled_rule g203 g4 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1]).get
    2 15 (by exact @boundg4) (by exact @boundg189) (by decide) (by decide)

def g204 : Edges 13 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (11,10), (12,10)]

def g204p0 : Rule (edge g204) :=
  labelled_rule g204 g53 g194 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 9 (by exact @boundg53) (by exact @boundg194) (by decide) (by decide)

def g205 : Edges 10 := [(0,1), (0,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,7)]

def g206 : Edges 9 := [(0,1), (0,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,6)]

def g206p2 : Rule (edge g206) :=
  labelled_rule g206 g96 g8 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg96) (by exact @boundg8) (by decide) (by decide)

def g207 : Edges 4 := [(2,1), (3,1)]

theorem boundg207 : Universal (edge g207) 4 :=
  LeafCertificates.relabel g207 g36 ([0, 2, 1, 3]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

def g206p0 : Rule (edge g206) :=
  labelled_rule g206 g53 g207 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 4 (by exact @boundg53) (by exact @boundg207) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 12 :=
  by_window ([g206p2, g206p0] : List (Rule (edge g206))).get 12 5 0 (by decide) (by decide)

theorem boundg205 : Universal (edge g205) 12 :=
  combine_pieces g205 g206 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg206) (by exact @boundg15) (by decide) (by decide)

def g204p2 : Rule (edge g204) :=
  labelled_rule g204 g4 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 12 (by exact @boundg4) (by exact @boundg205) (by decide) (by decide)

def g208 : Edges 12 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (7,6), (8,0), (9,8), (10,9), (11,9)]

def g209 : Edges 9 := [(0,1), (0,3), (4,3), (5,0), (6,5), (7,6), (8,6)]

def g210 : Edges 8 := [(0,1), (0,2), (3,2), (4,0), (5,4), (6,5), (7,5)]

def g211 : Edges 5 := [(0,1), (0,2), (3,2), (4,0)]

theorem boundg211 : Universal (edge g211) 5 :=
  LeafCertificates.relabel g211 g121 ([2, 3, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg121) (by decide)

def g210p5 : Rule (edge g210) :=
  labelled_rule g210 g4 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg211) (by decide) (by decide)

def g212 : Edges 7 := [(0,1), (0,2), (3,2), (4,0), (5,4), (6,5)]

def g212p0 : Rule (edge g212) :=
  labelled_rule g212 g63 g47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg63) (by exact @boundg47) (by decide) (by decide)

def g213 : Edges 4 := [(0,1), (0,2), (3,2)]

theorem boundg213 : Universal (edge g213) 4 :=
  LeafCertificates.relabel g213 g127 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg127) (by decide)

def g212p4 : Rule (edge g212) :=
  labelled_rule g212 g64 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg64) (by exact @boundg213) (by decide) (by decide)

def g212p5 : Rule (edge g212) :=
  labelled_rule g212 g15 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0]).get
    1 5 (by exact @boundg15) (by exact @boundg211) (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 7 :=
  by_window ([g212p0, g212p4, g212p5] : List (Rule (edge g212))).get 7 1 3 (by decide) (by decide)

def g210p6 : Rule (edge g210) :=
  labelled_rule g210 g8 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg8) (by exact @boundg212) (by decide) (by decide)

def g210p4 : Rule (edge g210) :=
  labelled_rule g210 g10 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg10) (by exact @boundg213) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 9 :=
  by_window ([g210p5, g210p6, g210p4] : List (Rule (edge g210))).get 9 0 4 (by decide) (by decide)

theorem boundg209 : Universal (edge g209) 9 :=
  combine_pieces g209 g210 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 1 (by exact @boundg210) (by exact @boundg15) (by decide) (by decide)

def g208p2 : Rule (edge g208) :=
  labelled_rule g208 g4 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 9 (by exact @boundg4) (by exact @boundg209) (by decide) (by decide)

def g208p0 : Rule (edge g208) :=
  labelled_rule g208 g53 g196 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 7 (by exact @boundg53) (by exact @boundg196) (by decide) (by decide)

def g214 : Edges 11 := [(0,1), (0,5), (2,1), (2,3), (4,2), (6,5), (7,0), (8,7), (9,8), (10,8)]

def g214p2 : Rule (edge g214) :=
  labelled_rule g214 g15 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg15) (by exact @boundg209) (by decide) (by decide)

def g214p0 : Rule (edge g214) :=
  labelled_rule g214 g53 g199 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg53) (by exact @boundg199) (by decide) (by decide)

theorem boundg214 : Universal (edge g214) 14 :=
  by_window ([g214p2, g214p0] : List (Rule (edge g214))).get 14 1 6 (by decide) (by decide)

def g208p4 : Rule (edge g208) :=
  labelled_rule g208 g8 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg8) (by exact @boundg214) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 16 :=
  by_window ([g208p2, g208p0, g208p4] : List (Rule (edge g208))).get 16 0 7 (by decide) (by decide)

def g204p7 : Rule (edge g204) :=
  labelled_rule g204 g8 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg8) (by exact @boundg208) (by decide) (by decide)

theorem boundg204 : Universal (edge g204) 18 :=
  by_window ([g204p0, g204p2, g204p7] : List (Rule (edge g204))).get 18 0 9 (by decide) (by decide)

def g203p4 : Rule (edge g203) :=
  labelled_rule g203 g8 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg8) (by exact @boundg204) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 20 :=
  by_window ([g203p0, g203p11, g203p4] : List (Rule (edge g203))).get 20 0 10 (by decide) (by decide)

def g185p4 : Rule (edge g185) :=
  labelled_rule g185 g8 g203 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg8) (by exact @boundg203) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 22 :=
  by_window ([g185p0, g185p12, g185p4] : List (Rule (edge g185))).get 22 0 11 (by decide) (by decide)

def g182p9 : Rule (edge g182) :=
  labelled_rule g182 g8 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg8) (by exact @boundg185) (by decide) (by decide)

theorem proofr5s0 : Universal (edge g182) 28 :=
  by_window ([g182p0, g182p9] : List (Rule (edge g182))).get 28 0 13 (by decide) (by decide)

theorem fixed5s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g62) 0 0 false) 28 :=
  SingleCatalog.placed _ g182 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr5s0) (by decide)

def cell5s0 : ShortWindow.Cell := ⟨5,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g61) 12 true (edge ForkSavingsGroup0.g62) 0
    ForkSavingsGroup0.site005Labels ForkSavingsGroup0.site005Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed5s0)⟩

def g215 : Edges 16 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def g215p0 : Rule (edge g215) :=
  labelled_rule g215 g29 g183 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg29) (by exact @boundg183) (by decide) (by decide)

def g216 : Edges 15 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0)]

def g217 : Edges 13 := [(0,1), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0)]

noncomputable def middle14grade : Fin 13 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g217) 19 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g217) middle14grade 19 6 9 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (7,2,false,0), (12,0,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g217) (edge g15) middle14grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g218 : Edges 12 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (11,0)]

def g219 : Edges 9 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0)]

def g219p2 : Rule (edge g219) :=
  labelled_rule g219 g109 g167 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3)]).get
    4 4 (by exact @boundg109) (by exact @boundg167) (by decide) (by decide)

def g220 : Edges 8 := [(1,2), (3,1), (4,1), (5,1), (6,1), (7,0)]

def g221 : Edges 6 := [(0,1), (2,0), (3,0), (4,0), (5,0)]

theorem boundg221 : Universal (edge g221) 9 :=
  LeafCertificates.relabel g221 PortBatch.g290 ([1, 5, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg220 : Universal (edge g220) 9 :=
  combine_pieces g220 g221 g64 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1]).get
    9 2 (by exact @boundg221) (by exact @boundg64) (by decide) (by decide)

def g219p1 : Rule (edge g219) :=
  labelled_rule g219 g220 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg220) (by exact @boundg8) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 13 :=
  by_window ([g219p2, g219p1] : List (Rule (edge g219))).get 13 4 0 (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 13 :=
  combine_pieces g218 g219 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8]).get
    13 3 (by exact @boundg219) (by exact @boundg2) (by decide) (by decide)

def g217p8 : Rule (edge g217) :=
  labelled_rule g217 g218 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg218) (by exact @boundg8) (by decide) (by decide)

def g217p0 : Rule (edge g217) :=
  labelled_rule g217 g15 g183 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg15) (by exact @boundg183) (by decide) (by decide)

def g222 : Edges 8 := [(0,1), (0,3), (4,3), (5,3), (6,3), (7,0)]

def g223 : Edges 7 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0)]

theorem boundg223 : Universal (edge g223) 10 :=
  LeafCertificates.relabel g223 PortBatch.g898 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

theorem boundg222 : Universal (edge g222) 10 :=
  combine_pieces g222 g223 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg223) (by exact @boundg15) (by decide) (by decide)

def g217p2 : Rule (edge g217) :=
  labelled_rule g217 g109 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg109) (by exact @boundg222) (by decide) (by decide)

def g224 : Edges 12 := [(0,1), (0,7), (2,1), (2,3), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7), (11,0)]

noncomputable def middle15grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g224) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g224) middle15grade 18 7 9 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (6,2,false,0), (11,0,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g224) (edge g15) middle15grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g225 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (10,0)]

theorem boundg225 : Universal (edge g225) 11 :=
  combine_pieces g225 g165 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    11 3 (by exact @boundg165) (by exact @boundg2) (by decide) (by decide)

def g224p7 : Rule (edge g224) :=
  labelled_rule g224 g225 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg225) (by exact @boundg8) (by decide) (by decide)

def g226 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1), (7,6), (8,6), (9,6)]

theorem boundg226 : Universal (edge g226) 12 :=
  LeafCertificates.relabel g226 g146 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9]).get true (by decide) (by decide) (by exact @boundg146) (by decide)

def g224p0 : Rule (edge g224) :=
  labelled_rule g224 g15 g226 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 12 (by exact @boundg15) (by exact @boundg226) (by decide) (by decide)

def g224p2 : Rule (edge g224) :=
  labelled_rule g224 g2 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg2) (by exact @boundg222) (by decide) (by decide)

def g227 : Edges 11 := [(0,1), (0,6), (2,1), (2,3), (4,2), (5,2), (7,6), (8,6), (9,6), (10,0)]

noncomputable def middle16grade : Fin 11 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g227) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g227) middle16grade 17 7 9 {2}
    [(1,2,true,0), (4,2,false,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (5,2,false,0), (10,0,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g227) (edge g15) middle16grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g228 : Edges 10 := [(0,1), (2,1), (2,3), (4,2), (5,2), (9,0)]

theorem boundg228 : Universal (edge g228) 10 :=
  combine_pieces g228 g175 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6]).get
    9 3 (by exact @boundg175) (by exact @boundg2) (by decide) (by decide)

def g227p6 : Rule (edge g227) :=
  labelled_rule g227 g228 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg228) (by exact @boundg8) (by decide) (by decide)

def g229 : Edges 9 := [(1,0), (1,2), (3,1), (4,1), (6,5), (7,5), (8,5)]

theorem boundg229 : Universal (edge g229) 11 :=
  LeafCertificates.relabel g229 g151 ([3, 1, 4, 0, 2, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg151) (by decide)

def g227p0 : Rule (edge g227) :=
  labelled_rule g227 g15 g229 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 11 (by exact @boundg15) (by exact @boundg229) (by decide) (by decide)

def g227p2 : Rule (edge g227) :=
  labelled_rule g227 g4 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 10 (by exact @boundg4) (by exact @boundg222) (by decide) (by decide)

def g230 : Edges 10 := [(0,1), (0,5), (2,1), (2,3), (4,2), (6,5), (7,5), (8,5), (9,0)]

noncomputable def middle17grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g230) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g230) middle17grade 16 7 8 {5}
    [(0,5,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (9,0,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g230) (edge g15) middle17grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g231 : Edges 9 := [(0,1), (2,1), (2,3), (4,2), (8,0)]

theorem boundg231 : Universal (edge g231) 9 :=
  combine_pieces g231 g174 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    7 3 (by exact @boundg174) (by exact @boundg2) (by decide) (by decide)

def g230p5 : Rule (edge g230) :=
  labelled_rule g230 g231 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg231) (by exact @boundg8) (by decide) (by decide)

def g232 : Edges 8 := [(1,0), (1,2), (3,1), (5,4), (6,4), (7,4)]

theorem boundg232 : Universal (edge g232) 9 :=
  LeafCertificates.relabel g232 PendantCorners61.g45 ([6, 4, 7, 5, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg45) (by decide)

def g230p0 : Rule (edge g230) :=
  labelled_rule g230 g15 g232 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg15) (by exact @boundg232) (by decide) (by decide)

def g233 : Edges 9 := [(0,1), (0,4), (2,1), (2,3), (5,4), (6,4), (7,4), (8,0)]

noncomputable def middle18grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g233) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g233) middle18grade 14 6 7 {2}
    [(1,2,true,0), (0,1,false,0), (4,0,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (3,2,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g233) (edge g15) middle18grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g234 : Edges 8 := [(0,1), (2,1), (2,3), (7,0)]

theorem boundg234 : Universal (edge g234) 8 :=
  combine_pieces g234 g159 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4]).get
    5 3 (by exact @boundg159) (by exact @boundg2) (by decide) (by decide)

def g233p4 : Rule (edge g233) :=
  labelled_rule g233 g234 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg234) (by exact @boundg8) (by decide) (by decide)

def g235 : Edges 7 := [(1,0), (1,2), (4,3), (5,3), (6,3)]

theorem boundg235 : Universal (edge g235) 8 :=
  LeafCertificates.relabel g235 PortBatch.g652 ([5, 4, 6, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

def g233p0 : Rule (edge g233) :=
  labelled_rule g233 g15 g235 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 8 (by exact @boundg15) (by exact @boundg235) (by decide) (by decide)

def g233p2 : Rule (edge g233) :=
  labelled_rule g233 g8 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg8) (by exact @boundg222) (by decide) (by decide)

theorem boundg233 : Universal (edge g233) 14 :=
  ScoreSeed.by_scores ([g233p4, g233p0, g233p2] : List (Rule (edge g233))).get 14 6 7 (by decide) middle18

def g230p4 : Rule (edge g230) :=
  labelled_rule g230 g8 g233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg8) (by exact @boundg233) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 16 :=
  ScoreSeed.by_scores ([g230p5, g230p0, g230p4] : List (Rule (edge g230))).get 16 7 8 (by decide) middle17

def g227p4 : Rule (edge g227) :=
  labelled_rule g227 g8 g230 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg8) (by exact @boundg230) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 17 :=
  ScoreSeed.by_scores ([g227p6, g227p0, g227p2, g227p4] : List (Rule (edge g227))).get 17 7 9 (by decide) middle16

def g224p4 : Rule (edge g224) :=
  labelled_rule g224 g8 g227 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg8) (by exact @boundg227) (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 18 :=
  ScoreSeed.by_scores ([g224p7, g224p0, g224p2, g224p4] : List (Rule (edge g224))).get 18 7 9 (by decide) middle15

def g217p4 : Rule (edge g217) :=
  labelled_rule g217 g8 g224 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg8) (by exact @boundg224) (by decide) (by decide)

theorem boundg217 : Universal (edge g217) 19 :=
  ScoreSeed.by_scores ([g217p8, g217p0, g217p2, g217p4] : List (Rule (edge g217))).get 19 6 9 (by decide) middle14

theorem boundg216 : Universal (edge g216) 19 :=
  combine_pieces g216 g217 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg217) (by exact @boundg4) (by decide) (by decide)

def g215p13 : Rule (edge g215) :=
  labelled_rule g215 g8 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg8) (by exact @boundg216) (by decide) (by decide)

theorem targetg215at28 : Universal (edge g215) 28 :=
  by_window ([g215p0, g215p13] : List (Rule (edge g215))).get 28 0 13 (by decide) (by decide)

theorem fixed5s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g62) 0 0 true) 28 :=
  SingleCatalog.placed _ g215 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg215at28) (by decide)

def cell5s1 : ShortWindow.Cell := ⟨5,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g61) 12 true (edge ForkSavingsGroup0.g62) 0
    ForkSavingsGroup0.site005Labels ForkSavingsGroup0.site005Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed5s1)⟩

def g236 : Edges 16 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g237 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (8,7), (9,8), (10,8)]

def g238 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6)]

theorem boundg238 : Universal (edge g238) 11 :=
  LeafCertificates.relabel g238 PendantCases.g669 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg669) (by decide)

theorem boundg237 : Universal (edge g237) 12 :=
  combine_pieces g237 g238 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 5 (by exact @boundg238) (by exact @boundg53) (by decide) (by decide)

def g236p0 : Rule (edge g236) :=
  labelled_rule g236 g237 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 6 (by exact @boundg237) (by exact @boundg6) (by decide) (by decide)

def g239 : Edges 15 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (11,0), (12,11), (13,12), (14,12)]

def g239p0 : Rule (edge g239) :=
  labelled_rule g239 g237 g23 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 4 (by exact @boundg237) (by exact @boundg23) (by decide) (by decide)

def g240 : Edges 14 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (10,0), (11,10), (12,11), (13,11)]

def g240p0 : Rule (edge g240) :=
  labelled_rule g240 g237 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 2 (by exact @boundg237) (by exact @boundg37) (by decide) (by decide)

def g241 : Edges 8 := [(0,2), (1,0), (2,3), (4,0), (5,4), (6,5), (7,5)]

def g242 : Edges 5 := []

def g243 : Edges 7 := [(0,1), (1,2), (3,0), (4,3), (5,4), (6,4)]

def g244 : Edges 4 := [(0,1), (1,2), (3,0)]

theorem boundg244 : Universal (edge g244) 4 :=
  LeafCertificates.relabel g244 g83 ([2, 0, 1, 3]).get false (by decide) (by decide) (by exact @boundg83) (by decide)

def g243p4 : Rule (edge g243) :=
  labelled_rule g243 g4 g244 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg4) (by exact @boundg244) (by decide) (by decide)

def g245 : Edges 6 := [(0,1), (1,2), (3,0), (4,3), (5,4)]

theorem boundg245 : Universal (edge g245) 6 :=
  linear g245 ([3, 4, 5, 2, 1, 0]).get (by decide) (by decide)

def g243p5 : Rule (edge g243) :=
  labelled_rule g243 g8 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg8) (by exact @boundg245) (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 8 :=
  by_window ([g243p4, g243p5] : List (Rule (edge g243))).get 8 0 4 (by decide) (by decide)

def g241p1 : Rule (edge g241) :=
  labelled_rule g241 g8 g243 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg8) (by exact @boundg243) (by decide) (by decide)

def g246 : Edges 4 := [(0,2), (1,0), (2,3)]

theorem boundg246 : Universal (edge g246) 4 :=
  LeafCertificates.relabel g246 g244 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @boundg244) (by decide)

def g241p4 : Rule (edge g241) :=
  labelled_rule g241 g10 g246 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg10) (by exact @boundg246) (by decide) (by decide)

def g247 : Edges 5 := [(0,2), (1,0), (2,3), (4,0)]

theorem boundg247 : Universal (edge g247) 6 :=
  LeafCertificates.relabel g247 g98 ([2, 3, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg98) (by decide)

def g241p5 : Rule (edge g241) :=
  labelled_rule g241 g4 g247 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg4) (by exact @boundg247) (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 10 :=
  by_window ([g241p1, g241p4, g241p5] : List (Rule (edge g241))).get 10 0 4 (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 5 :=
  LeafCertificates.relabel g242 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g240p2 : Rule (edge g240) :=
  labelled_rule g240 g241 g242 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 5 (by exact @boundg241) (by exact @boundg242) (by decide) (by decide)

def g248 : Edges 13 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (9,0), (10,9), (11,10), (12,10)]

def g248p0 : Rule (edge g248) :=
  labelled_rule g248 g237 g15 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg237) (by exact @boundg15) (by decide) (by decide)

def g249 : Edges 7 := [(0,2), (1,0), (3,0), (4,3), (5,4), (6,4)]

def g249p3 : Rule (edge g249) :=
  labelled_rule g249 g10 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg10) (by exact @boundg120) (by decide) (by decide)

def g250 : Edges 4 := [(0,2), (1,0), (3,0)]

theorem boundg250 : Universal (edge g250) 5 :=
  LeafCertificates.relabel g250 g170 ([0, 2, 1, 3]).get false (by decide) (by decide) (by exact @boundg170) (by decide)

def g249p4 : Rule (edge g249) :=
  labelled_rule g249 g4 g250 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg250) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 9 :=
  by_window ([g249p3, g249p4] : List (Rule (edge g249))).get 9 2 3 (by decide) (by decide)

def g248p2 : Rule (edge g248) :=
  labelled_rule g248 g249 g242 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 5 (by exact @boundg249) (by exact @boundg242) (by decide) (by decide)

def g251 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,0), (9,8), (10,9), (11,9)]

def g251p0 : Rule (edge g251) :=
  labelled_rule g251 g237 g8 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg237) (by exact @boundg8) (by decide) (by decide)

def g251p2 : Rule (edge g251) :=
  labelled_rule g251 g7 g242 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg7) (by exact @boundg242) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 17 :=
  by_window ([g251p0, g251p2] : List (Rule (edge g251))).get 17 8 0 (by decide) (by decide)

def g248p8 : Rule (edge g248) :=
  labelled_rule g248 g251 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg251) (by exact @boundg8) (by decide) (by decide)

theorem boundg248 : Universal (edge g248) 18 :=
  by_window ([g248p0, g248p2, g248p8] : List (Rule (edge g248))).get 18 9 0 (by decide) (by decide)

def g240p9 : Rule (edge g240) :=
  labelled_rule g240 g248 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg248) (by exact @boundg8) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 20 :=
  by_window ([g240p0, g240p2, g240p9] : List (Rule (edge g240))).get 20 10 0 (by decide) (by decide)

def g239p9 : Rule (edge g239) :=
  labelled_rule g239 g240 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg240) (by exact @boundg8) (by decide) (by decide)

theorem boundg239 : Universal (edge g239) 24 :=
  by_window ([g239p0, g239p9] : List (Rule (edge g239))).get 24 12 0 (by decide) (by decide)

def g236p9 : Rule (edge g236) :=
  labelled_rule g236 g239 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg239) (by exact @boundg8) (by decide) (by decide)

def g236p8 : Rule (edge g236) :=
  labelled_rule g236 g251 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg251) (by exact @boundg2) (by decide) (by decide)

theorem proofr6s0 : Universal (edge g236) 28 :=
  by_window ([g236p0, g236p9, g236p8] : List (Rule (edge g236))).get 28 12 0 (by decide) (by decide)

theorem fixed6s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g76) 0 0 false) 28 :=
  SingleCatalog.placed _ g236 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr6s0) (by decide)

def cell6s1 : ShortWindow.Cell := ⟨6,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 8 false (edge ForkSavingsGroup0.g76) 0
    ForkSavingsGroup0.site006Labels ForkSavingsGroup0.site006Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed6s0)⟩

def g252 : Edges 16 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g252p2 : Rule (edge g252) :=
  labelled_rule g252 g19 g242 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 5 (by exact @boundg19) (by exact @boundg242) (by decide) (by decide)

def g253 : Edges 15 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14)]

def g254 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (1,5), (1,6), (8,7), (8,9)]

theorem boundg254 : Universal (edge g254) 11 :=
  combine_pieces g254 g238 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @boundg238) (by exact @boundg40) (by decide) (by decide)

def g253p0 : Rule (edge g253) :=
  labelled_rule g253 g254 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    11 6 (by exact @boundg254) (by exact @boundg6) (by decide) (by decide)

def g255 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,0), (9,8), (9,10)]

def g256 : Edges 10 := [(1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,7), (8,9)]

def g257 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]

theorem boundg257 : Universal (edge g257) 10 :=
  LeafCertificates.relabel g257 PendantCases.g101 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg101) (by decide)

theorem boundg256 : Universal (edge g256) 10 :=
  combine_pieces g256 g257 g139 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg257) (by exact @boundg139) (by decide) (by decide)

def g255p1 : Rule (edge g255) :=
  labelled_rule g255 g8 g256 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg8) (by exact @boundg256) (by decide) (by decide)

def g258 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg258 : Universal (edge g258) 5 :=
  PortSmall.certified g258 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g255p2 : Rule (edge g255) :=
  labelled_rule g255 g258 g242 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4]).get
    5 5 (by exact @boundg258) (by exact @boundg242) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 15 :=
  by_window ([g255p1, g255p2] : List (Rule (edge g255))).get 15 0 5 (by decide) (by decide)

def g253p8 : Rule (edge g253) :=
  labelled_rule g253 g255 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg255) (by exact @boundg2) (by decide) (by decide)

def g259 : Edges 14 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (8,10), (11,0), (12,11), (12,13)]

def g259p0 : Rule (edge g259) :=
  labelled_rule g259 g254 g23 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg254) (by exact @boundg23) (by decide) (by decide)

def g260 : Edges 13 := [(0,8), (1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,9), (10,0), (11,10), (11,12)]

def g260p0 : Rule (edge g260) :=
  labelled_rule g260 g254 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9]).get
    11 2 (by exact @boundg254) (by exact @boundg37) (by decide) (by decide)

def g261 : Edges 7 := [(0,2), (1,0), (2,3), (4,0), (5,4), (5,6)]

def g261p4 : Rule (edge g261) :=
  labelled_rule g261 g37 g246 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg37) (by exact @boundg246) (by decide) (by decide)

def g262 : Edges 6 := [(0,2), (1,0), (2,3), (4,0)]

theorem boundg262 : Universal (edge g262) 6 :=
  LeafCertificates.relabel g262 PortBatch.g306 ([1, 2, 0, 4, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g261p5 : Rule (edge g261) :=
  labelled_rule g261 g8 g262 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg8) (by exact @boundg262) (by decide) (by decide)

theorem boundg261 : Universal (edge g261) 8 :=
  by_window ([g261p4, g261p5] : List (Rule (edge g261))).get 8 0 4 (by decide) (by decide)

def g260p2 : Rule (edge g260) :=
  labelled_rule g260 g261 g242 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 5 (by exact @boundg261) (by exact @boundg242) (by decide) (by decide)

def g260p8 : Rule (edge g260) :=
  labelled_rule g260 g255 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg255) (by exact @boundg15) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 17 :=
  by_window ([g260p0, g260p2, g260p8] : List (Rule (edge g260))).get 17 8 1 (by decide) (by decide)

def g259p9 : Rule (edge g259) :=
  labelled_rule g259 g260 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 0 (by exact @boundg260) (by exact @boundg8) (by decide) (by decide)

def g263 : Edges 8 := [(0,2), (1,0), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g263p2 : Rule (edge g263) :=
  labelled_rule g263 g258 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg258) (by exact @boundg4) (by decide) (by decide)

def g263p3 : Rule (edge g263) :=
  labelled_rule g263 g261 g8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg261) (by exact @boundg8) (by decide) (by decide)

theorem boundg263 : Universal (edge g263) 10 :=
  by_window ([g263p2, g263p3] : List (Rule (edge g263))).get 10 5 0 (by decide) (by decide)

def g259p2 : Rule (edge g259) :=
  labelled_rule g259 g263 g242 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 5 (by exact @boundg263) (by exact @boundg242) (by decide) (by decide)

def g259p8 : Rule (edge g259) :=
  labelled_rule g259 g255 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg255) (by exact @boundg4) (by decide) (by decide)

theorem boundg259 : Universal (edge g259) 20 :=
  by_window ([g259p0, g259p9, g259p2, g259p8] : List (Rule (edge g259))).get 20 10 0 (by decide) (by decide)

def g253p9 : Rule (edge g253) :=
  labelled_rule g253 g259 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg259) (by exact @boundg8) (by decide) (by decide)

theorem boundg253 : Universal (edge g253) 23 :=
  by_window ([g253p0, g253p8, g253p9] : List (Rule (edge g253))).get 23 11 0 (by decide) (by decide)

def g252p14 : Rule (edge g252) :=
  labelled_rule g252 g253 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inr ()), .inl 14]).get
    23 0 (by exact @boundg253) (by exact @boundg8) (by decide) (by decide)

theorem proofr6s1 : Universal (edge g252) 28 :=
  by_window ([g252p2, g252p14] : List (Rule (edge g252))).get 28 14 0 (by decide) (by decide)

theorem fixed6s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g76) 0 0 true) 28 :=
  SingleCatalog.placed _ g252 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr6s1) (by decide)

def cell6s0 : ShortWindow.Cell := ⟨6,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 8 false (edge ForkSavingsGroup0.g76) 0
    ForkSavingsGroup0.site006Labels ForkSavingsGroup0.site006Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed6s1)⟩

def g264 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13), (15,13)]

def g265 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,8), (7,9), (7,10)]

def g266 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg266 : Universal (edge g266) 11 :=
  LeafCertificates.relabel g266 g238 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg238) (by decide)

theorem boundg265 : Universal (edge g265) 13 :=
  combine_pieces g265 g266 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg266) (by exact @boundg6) (by decide) (by decide)

def g264p0 : Rule (edge g264) :=
  labelled_rule g264 g53 g265 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg53) (by exact @boundg265) (by decide) (by decide)

def g267 : Edges 15 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (14,13)]

def g267p0 : Rule (edge g267) :=
  labelled_rule g267 g63 g265 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    3 13 (by exact @boundg63) (by exact @boundg265) (by decide) (by decide)

def g267p2 : Rule (edge g267) :=
  labelled_rule g267 g242 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 11 (by exact @boundg242) (by exact @boundg67) (by decide) (by decide)

def g268 : Edges 13 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0)]

def g268p0 : Rule (edge g268) :=
  labelled_rule g268 g15 g265 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg15) (by exact @boundg265) (by decide) (by decide)

def g268p2 : Rule (edge g268) :=
  labelled_rule g268 g242 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @boundg242) (by exact @boundg88) (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 19 :=
  by_window ([g268p0, g268p2] : List (Rule (edge g268))).get 19 1 9 (by decide) (by decide)

def g267p13 : Rule (edge g267) :=
  labelled_rule g267 g15 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0]).get
    1 19 (by exact @boundg15) (by exact @boundg268) (by decide) (by decide)

def g269 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12)]

def g269p0 : Rule (edge g269) :=
  labelled_rule g269 g64 g265 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg64) (by exact @boundg265) (by decide) (by decide)

def g269p2 : Rule (edge g269) :=
  labelled_rule g269 g242 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 10 (by exact @boundg242) (by exact @boundg82) (by decide) (by decide)

def g270 : Edges 12 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11)]

def g270p0 : Rule (edge g270) :=
  labelled_rule g270 g8 g265 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg8) (by exact @boundg265) (by decide) (by decide)

def g270p2 : Rule (edge g270) :=
  labelled_rule g270 g242 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg242) (by exact @boundg55) (by decide) (by decide)

theorem boundg270 : Universal (edge g270) 18 :=
  by_window ([g270p0, g270p2] : List (Rule (edge g270))).get 18 0 8 (by decide) (by decide)

def g269p12 : Rule (edge g269) :=
  labelled_rule g269 g15 g270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0]).get
    1 18 (by exact @boundg15) (by exact @boundg270) (by decide) (by decide)

def g269p13 : Rule (edge g269) :=
  labelled_rule g269 g8 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ())]).get
    0 19 (by exact @boundg8) (by exact @boundg268) (by decide) (by decide)

theorem boundg269 : Universal (edge g269) 20 :=
  by_window ([g269p0, g269p2, g269p12, g269p13] : List (Rule (edge g269))).get 20 0 10 (by decide) (by decide)

def g267p14 : Rule (edge g267) :=
  labelled_rule g267 g8 g269 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ())]).get
    0 20 (by exact @boundg8) (by exact @boundg269) (by decide) (by decide)

theorem boundg267 : Universal (edge g267) 22 :=
  by_window ([g267p0, g267p2, g267p13, g267p14] : List (Rule (edge g267))).get 22 0 11 (by decide) (by decide)

def g264p14 : Rule (edge g264) :=
  labelled_rule g264 g8 g267 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14)]).get
    0 22 (by exact @boundg8) (by exact @boundg267) (by decide) (by decide)

theorem proofr7s0 : Universal (edge g264) 28 :=
  by_window ([g264p0, g264p14] : List (Rule (edge g264))).get 28 0 13 (by decide) (by decide)

theorem fixed7s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g84) 0 0 false) 28 :=
  SingleCatalog.placed _ g264 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr7s0) (by decide)

def cell7s0 : ShortWindow.Cell := ⟨7,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 12 true (edge ForkSavingsGroup0.g84) 0
    ForkSavingsGroup0.site007Labels ForkSavingsGroup0.site007Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed7s0)⟩

def g271 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0), (13,12), (13,14), (13,15)]

def g271p0 : Rule (edge g271) :=
  labelled_rule g271 g29 g265 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg29) (by exact @boundg265) (by decide) (by decide)

def g272 : Edges 15 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,9), (8,10), (8,11), (12,0)]

theorem boundg272 : Universal (edge g272) 19 :=
  combine_pieces g272 g268 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    19 2 (by exact @boundg268) (by exact @boundg4) (by decide) (by decide)

def g271p13 : Rule (edge g271) :=
  labelled_rule g271 g8 g272 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg8) (by exact @boundg272) (by decide) (by decide)

theorem targetg271at28 : Universal (edge g271) 28 :=
  by_window ([g271p0, g271p13] : List (Rule (edge g271))).get 28 0 13 (by decide) (by decide)

theorem fixed7s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g84) 0 0 true) 28 :=
  SingleCatalog.placed _ g271 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg271at28) (by decide)

def cell7s1 : ShortWindow.Cell := ⟨7,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g75) 12 true (edge ForkSavingsGroup0.g84) 0
    ForkSavingsGroup0.site007Labels ForkSavingsGroup0.site007Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed7s1)⟩

def g273 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def g274 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7), (10,7)]

theorem boundg274 : Universal (edge g274) 13 :=
  combine_pieces g274 g266 g184 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @boundg266) (by exact @boundg184) (by decide) (by decide)

def g273p0 : Rule (edge g273) :=
  labelled_rule g273 g53 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 13 (by exact @boundg53) (by exact @boundg274) (by decide) (by decide)

def g275 : Edges 15 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0), (12,11), (13,12), (14,12)]

def g276 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,7)]

theorem boundg276 : Universal (edge g276) 11 :=
  LeafCertificates.relabel g276 g254 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9]).get true (by decide) (by decide) (by exact @boundg254) (by decide)

def g275p0 : Rule (edge g275) :=
  labelled_rule g275 g53 g276 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 11 (by exact @boundg53) (by exact @boundg276) (by decide) (by decide)

def g277 : Edges 14 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,0), (11,10), (12,11), (13,11)]

def g277p2 : Rule (edge g277) :=
  labelled_rule g277 g242 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 9 (by exact @boundg242) (by exact @boundg210) (by decide) (by decide)

def g278 : Edges 11 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,0)]

def g279 : Edges 10 := [(0,7), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7), (9,0)]

theorem boundg279 : Universal (edge g279) 10 :=
  LeafCertificates.relabel g279 g256 ([7, 1, 2, 3, 4, 5, 6, 8, 9, 0]).get true (by decide) (by decide) (by exact @boundg256) (by decide)

def g278p1 : Rule (edge g278) :=
  labelled_rule g278 g279 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg279) (by exact @boundg8) (by decide) (by decide)

def g278p2 : Rule (edge g278) :=
  labelled_rule g278 g242 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @boundg242) (by exact @boundg211) (by decide) (by decide)

theorem boundg278 : Universal (edge g278) 15 :=
  by_window ([g278p1, g278p2] : List (Rule (edge g278))).get 15 5 0 (by decide) (by decide)

def g277p11 : Rule (edge g277) :=
  labelled_rule g277 g4 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1]).get
    2 15 (by exact @boundg4) (by exact @boundg278) (by decide) (by decide)

def g280 : Edges 13 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,0), (11,10), (12,11)]

def g280p2 : Rule (edge g280) :=
  labelled_rule g280 g242 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 7 (by exact @boundg242) (by exact @boundg212) (by decide) (by decide)

def g281 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7)]

theorem boundg281 : Universal (edge g281) 11 :=
  combine_pieces g281 g266 g64 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg266) (by exact @boundg64) (by decide) (by decide)

def g280p0 : Rule (edge g280) :=
  labelled_rule g280 g63 g281 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    3 11 (by exact @boundg63) (by exact @boundg281) (by decide) (by decide)

def g282 : Edges 10 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8)]

def g282p2 : Rule (edge g282) :=
  labelled_rule g282 g242 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3)]).get
    5 4 (by exact @boundg242) (by exact @boundg213) (by decide) (by decide)

def g283 : Edges 9 := [(0,7), (2,1), (3,1), (4,1), (5,1), (6,1), (8,7)]

def g284 : Edges 6 := [(1,0), (2,0), (3,0), (4,0), (5,0)]

theorem boundg284 : Universal (edge g284) 10 :=
  LeafCertificates.relabel g284 g257 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg257) (by decide)

theorem boundg283 : Universal (edge g283) 10 :=
  combine_pieces g283 g284 g124 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2]).get
    10 4 (by exact @boundg284) (by exact @boundg124) (by decide) (by decide)

def g282p1 : Rule (edge g282) :=
  labelled_rule g282 g283 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg283) (by exact @boundg8) (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 14 :=
  by_window ([g282p2, g282p1] : List (Rule (edge g282))).get 14 5 0 (by decide) (by decide)

def g280p10 : Rule (edge g280) :=
  labelled_rule g280 g64 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg64) (by exact @boundg282) (by decide) (by decide)

theorem boundg280 : Universal (edge g280) 17 :=
  by_window ([g280p2, g280p0, g280p10] : List (Rule (edge g280))).get 17 2 7 (by decide) (by decide)

def g277p12 : Rule (edge g277) :=
  labelled_rule g277 g8 g280 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 17 (by exact @boundg8) (by exact @boundg280) (by decide) (by decide)

def g277p10 : Rule (edge g277) :=
  labelled_rule g277 g10 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg10) (by exact @boundg282) (by decide) (by decide)

theorem boundg277 : Universal (edge g277) 19 :=
  by_window ([g277p2, g277p11, g277p12, g277p10] : List (Rule (edge g277))).get 19 0 9 (by decide) (by decide)

def g275p9 : Rule (edge g275) :=
  labelled_rule g275 g8 g277 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @boundg8) (by exact @boundg277) (by decide) (by decide)

def g285 : Edges 12 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,0)]

def g285p0 : Rule (edge g285) :=
  labelled_rule g285 g15 g276 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg15) (by exact @boundg276) (by decide) (by decide)

def g286 : Edges 6 := [(0,1), (0,2), (3,2), (4,2), (5,0)]

theorem boundg286 : Universal (edge g286) 8 :=
  LeafCertificates.relabel g286 PortBatch.g901 ([0, 4, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

def g285p2 : Rule (edge g285) :=
  labelled_rule g285 g242 g286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg242) (by exact @boundg286) (by decide) (by decide)

def g285p9 : Rule (edge g285) :=
  labelled_rule g285 g8 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg8) (by exact @boundg278) (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 16 :=
  by_window ([g285p0, g285p2, g285p9] : List (Rule (edge g285))).get 16 0 8 (by decide) (by decide)

def g275p12 : Rule (edge g275) :=
  labelled_rule g275 g4 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1]).get
    2 16 (by exact @boundg4) (by exact @boundg285) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 22 :=
  by_window ([g275p0, g275p9, g275p12] : List (Rule (edge g275))).get 22 0 11 (by decide) (by decide)

def g273p9 : Rule (edge g273) :=
  labelled_rule g273 g8 g275 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg8) (by exact @boundg275) (by decide) (by decide)

theorem proofr8s0 : Universal (edge g273) 28 :=
  by_window ([g273p0, g273p9] : List (Rule (edge g273))).get 28 0 13 (by decide) (by decide)

theorem fixed8s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g91) 0 0 false) 28 :=
  SingleCatalog.placed _ g273 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr8s0) (by decide)

def cell8s0 : ShortWindow.Cell := ⟨8,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g90) 12 true (edge ForkSavingsGroup0.g91) 0
    ForkSavingsGroup0.site008Labels ForkSavingsGroup0.site008Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed8s0)⟩

def g287 : Edges 16 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def g287p0 : Rule (edge g287) :=
  labelled_rule g287 g29 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @boundg29) (by exact @boundg274) (by decide) (by decide)

def g288 : Edges 15 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0)]

def g289 : Edges 13 := [(0,1), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (9,8), (10,8), (11,8), (12,0)]

def g289p0 : Rule (edge g289) :=
  labelled_rule g289 g15 g274 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @boundg15) (by exact @boundg274) (by decide) (by decide)

def g289p2 : Rule (edge g289) :=
  labelled_rule g289 g242 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 10 (by exact @boundg242) (by exact @boundg223) (by decide) (by decide)

def g290 : Edges 12 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7), (10,7), (11,0)]

noncomputable def middle19grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g290) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g290) middle19grade 19 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (6,2,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g290) (edge g15) middle19grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g291 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,2), (10,0)]

theorem boundg291 : Universal (edge g291) 11 :=
  LeafCertificates.relabel g291 PendantCorners09.g47 ([4, 0, 6, 7, 8, 9, 10, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg47) (by decide)

def g290p7 : Rule (edge g290) :=
  labelled_rule g290 g291 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg291) (by exact @boundg8) (by decide) (by decide)

def g292 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (7,6), (8,6), (9,6)]

def g293 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg293 : Universal (edge g293) 9 :=
  LeafCertificates.relabel g293 g221 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg221) (by decide)

theorem boundg292 : Universal (edge g292) 12 :=
  combine_pieces g292 g293 g184 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @boundg293) (by exact @boundg184) (by decide) (by decide)

def g290p0 : Rule (edge g290) :=
  labelled_rule g290 g15 g292 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 12 (by exact @boundg15) (by exact @boundg292) (by decide) (by decide)

def g290p2 : Rule (edge g290) :=
  labelled_rule g290 g109 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @boundg109) (by exact @boundg223) (by decide) (by decide)

def g294 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (10,0)]

noncomputable def middle20grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g294) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g294) middle20grade 18 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (5,2,false,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g294) (edge g15) middle20grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g295 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (9,0)]

def g296 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0)]

theorem boundg296 : Universal (edge g296) 9 :=
  LeafCertificates.relabel g296 PortBatch.g287 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg295 : Universal (edge g295) 10 :=
  combine_pieces g295 g296 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6]).get
    9 3 (by exact @boundg296) (by exact @boundg2) (by decide) (by decide)

def g294p6 : Rule (edge g294) :=
  labelled_rule g294 g295 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg295) (by exact @boundg8) (by decide) (by decide)

def g297 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5)]

def g298 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg298 : Universal (edge g298) 7 :=
  LeafCertificates.relabel g298 g164 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg164) (by decide)

theorem boundg297 : Universal (edge g297) 11 :=
  combine_pieces g297 g298 g184 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 6 (by exact @boundg298) (by exact @boundg184) (by decide) (by decide)

def g294p0 : Rule (edge g294) :=
  labelled_rule g294 g15 g297 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 11 (by exact @boundg15) (by exact @boundg297) (by decide) (by decide)

def g294p2 : Rule (edge g294) :=
  labelled_rule g294 g2 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg2) (by exact @boundg223) (by decide) (by decide)

def g299 : Edges 10 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,5), (7,5), (8,5), (9,0)]

noncomputable def middle21grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g299) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g299) middle21grade 16 7 8 {5}
    [(0,5,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g299) (edge g15) middle21grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g300 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (8,0)]

def g301 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,0)]

theorem boundg301 : Universal (edge g301) 7 :=
  LeafCertificates.relabel g301 PortBatch.g254 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg254) (by decide)

theorem boundg300 : Universal (edge g300) 9 :=
  combine_pieces g300 g301 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    7 3 (by exact @boundg301) (by exact @boundg2) (by decide) (by decide)

def g299p5 : Rule (edge g299) :=
  labelled_rule g299 g300 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg300) (by exact @boundg8) (by decide) (by decide)

def g302 : Edges 8 := [(1,0), (2,1), (3,1), (5,4), (6,4), (7,4)]

theorem boundg302 : Universal (edge g302) 9 :=
  LeafCertificates.relabel g302 g154 ([3, 1, 0, 2, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg154) (by decide)

def g299p0 : Rule (edge g299) :=
  labelled_rule g299 g15 g302 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg15) (by exact @boundg302) (by decide) (by decide)

def g303 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (5,4), (6,4), (7,4), (8,0)]

noncomputable def middle22grade : Fin 9 → ℕ := ([0, 0, 0, 0, 6, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g303) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g303) middle22grade 13 5 6 {4}
    [(0,4,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g303) (edge g15) middle22grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g304 : Edges 7 := [(1,0), (2,1), (4,3), (5,3), (6,3)]

theorem boundg304 : Universal (edge g304) 7 :=
  LeafCertificates.relabel g304 PortPilot.g53 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg53) (by decide)

def g303p0 : Rule (edge g303) :=
  labelled_rule g303 g15 g304 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg15) (by exact @boundg304) (by decide) (by decide)

def g305 : Edges 8 := [(0,1), (2,1), (3,2), (7,0)]

def g306 : Edges 5 := [(0,1), (2,1), (3,2), (4,0)]

theorem boundg306 : Universal (edge g306) 5 :=
  LeafCertificates.relabel g306 PortPilot.g27 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

theorem boundg305 : Universal (edge g305) 8 :=
  combine_pieces g305 g306 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4]).get
    5 3 (by exact @boundg306) (by exact @boundg2) (by decide) (by decide)

def g303p4 : Rule (edge g303) :=
  labelled_rule g303 g305 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg305) (by exact @boundg8) (by decide) (by decide)

def g307 : Edges 8 := [(0,1), (0,3), (2,1), (4,3), (5,3), (6,3), (7,0)]

def g308 : Edges 6 := [(1,0), (3,2), (4,2), (5,2)]

theorem boundg308 : Universal (edge g308) 6 :=
  LeafCertificates.relabel g308 PortPilot.g39 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g307p0 : Rule (edge g307) :=
  labelled_rule g307 g15 g308 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg15) (by exact @boundg308) (by decide) (by decide)

def g307p2 : Rule (edge g307) :=
  labelled_rule g307 g8 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg8) (by exact @boundg223) (by decide) (by decide)

theorem boundg307 : Universal (edge g307) 12 :=
  by_window ([g307p0, g307p2] : List (Rule (edge g307))).get 12 0 6 (by decide) (by decide)

def g303p3 : Rule (edge g303) :=
  labelled_rule g303 g8 g307 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @boundg8) (by exact @boundg307) (by decide) (by decide)

theorem boundg303 : Universal (edge g303) 13 :=
  ScoreSeed.by_scores ([g303p0, g303p4, g303p3] : List (Rule (edge g303))).get 13 5 6 (by decide) middle22

def g299p3 : Rule (edge g299) :=
  labelled_rule g299 g8 g303 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg8) (by exact @boundg303) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 16 :=
  ScoreSeed.by_scores ([g299p5, g299p0, g299p3] : List (Rule (edge g299))).get 16 7 8 (by decide) middle21

def g294p3 : Rule (edge g294) :=
  labelled_rule g294 g8 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg8) (by exact @boundg299) (by decide) (by decide)

theorem boundg294 : Universal (edge g294) 18 :=
  ScoreSeed.by_scores ([g294p6, g294p0, g294p2, g294p3] : List (Rule (edge g294))).get 18 8 9 (by decide) middle20

def g290p3 : Rule (edge g290) :=
  labelled_rule g290 g8 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @boundg8) (by exact @boundg294) (by decide) (by decide)

theorem boundg290 : Universal (edge g290) 19 :=
  ScoreSeed.by_scores ([g290p7, g290p0, g290p2, g290p3] : List (Rule (edge g290))).get 19 8 9 (by decide) middle19

def g289p3 : Rule (edge g289) :=
  labelled_rule g289 g8 g290 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 19 (by exact @boundg8) (by exact @boundg290) (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 20 :=
  by_window ([g289p0, g289p2, g289p3] : List (Rule (edge g289))).get 20 0 10 (by decide) (by decide)

theorem boundg288 : Universal (edge g288) 20 :=
  combine_pieces g288 g289 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    20 2 (by exact @boundg289) (by exact @boundg4) (by decide) (by decide)

def g287p13 : Rule (edge g287) :=
  labelled_rule g287 g8 g288 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg8) (by exact @boundg288) (by decide) (by decide)

theorem targetg287at28 : Universal (edge g287) 28 :=
  by_window ([g287p0, g287p13] : List (Rule (edge g287))).get 28 0 13 (by decide) (by decide)

theorem fixed8s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g91) 0 0 true) 28 :=
  SingleCatalog.placed _ g287 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg287at28) (by decide)

def cell8s1 : ShortWindow.Cell := ⟨8,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g90) 12 true (edge ForkSavingsGroup0.g91) 0
    ForkSavingsGroup0.site008Labels ForkSavingsGroup0.site008Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed8s1)⟩

def g309 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (13,12), (14,13), (15,13)]

def g310 : Edges 16 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,13), (13,14), (13,15)]

noncomputable def middle23grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g310) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g310) middle23grade 28 8 15 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,false,0), (13,12,true,0), (11,10,true,0), (14,13,true,0), (15,13,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g310) (edge g15) middle23grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g311 : Edges 15 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (12,11), (13,12), (14,12)]

def g312 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,5), (8,7), (9,8), (10,8)]

theorem boundg312 : Universal (edge g312) 12 :=
  combine_pieces g312 g184 g123 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg184) (by exact @boundg123) (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 16 :=
  combine_pieces g311 g6 g312 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg6) (by exact @boundg312) (by decide) (by decide)

def g309p1 : Rule (edge g309) :=
  labelled_rule g309 g311 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg311) (by exact @boundg8) (by decide) (by decide)

def g313 : Edges 15 := [(0,1), (0,9), (5,1), (6,5), (7,5), (8,5), (10,9), (11,1), (12,11), (13,12), (14,12)]

def g314 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,1), (9,8), (10,9), (11,9)]

def g315 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,0), (8,7), (9,8), (10,8)]

def g316 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

def g316p1 : Rule (edge g316) :=
  labelled_rule g316 g2 g98 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @boundg2) (by exact @boundg98) (by decide) (by decide)

def g317 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5), (7,5)]

def g318 : Edges 5 := [(1,0), (2,1), (3,1), (4,0)]

theorem boundg318 : Universal (edge g318) 5 :=
  LeafCertificates.relabel g318 PortBatch.g358 ([1, 0, 3, 4, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g317p5 : Rule (edge g317) :=
  labelled_rule g317 g4 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg318) (by decide) (by decide)

def g319 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,4)]

def g320 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg320 : Universal (edge g320) 4 :=
  LeafCertificates.relabel g320 g139 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg139) (by decide)

def g319p4 : Rule (edge g319) :=
  labelled_rule g319 g4 g320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg4) (by exact @boundg320) (by decide) (by decide)

def g321 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (5,4)]

def g321p1 : Rule (edge g321) :=
  labelled_rule g321 g15 g62 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg15) (by exact @boundg62) (by decide) (by decide)

def g321p2 : Rule (edge g321) :=
  labelled_rule g321 g8 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

def g321p3 : Rule (edge g321) :=
  labelled_rule g321 g64 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg64) (by exact @boundg63) (by decide) (by decide)

theorem boundg321 : Universal (edge g321) 6 :=
  by_window ([g321p1, g321p2, g321p3] : List (Rule (edge g321))).get 6 0 3 (by decide) (by decide)

def g319p5 : Rule (edge g319) :=
  labelled_rule g319 g8 g321 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg8) (by exact @boundg321) (by decide) (by decide)

theorem boundg319 : Universal (edge g319) 8 :=
  by_window ([g319p4, g319p5] : List (Rule (edge g319))).get 8 0 4 (by decide) (by decide)

def g317p2 : Rule (edge g317) :=
  labelled_rule g317 g8 g319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg8) (by exact @boundg319) (by decide) (by decide)

theorem boundg317 : Universal (edge g317) 10 :=
  by_window ([g317p5, g317p2] : List (Rule (edge g317))).get 10 0 5 (by decide) (by decide)

def g316p2 : Rule (edge g316) :=
  labelled_rule g316 g8 g317 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg8) (by exact @boundg317) (by decide) (by decide)

def g322 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

theorem boundg322 : Universal (edge g322) 8 :=
  LeafCertificates.relabel g322 g55 ([0, 2, 3, 4, 5, 1]).get true (by decide) (by decide) (by exact @boundg55) (by decide)

def g316p6 : Rule (edge g316) :=
  labelled_rule g316 g4 g322 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg4) (by exact @boundg322) (by decide) (by decide)

theorem boundg316 : Universal (edge g316) 12 :=
  by_window ([g316p1, g316p2, g316p6] : List (Rule (edge g316))).get 12 0 6 (by decide) (by decide)

theorem boundg315 : Universal (edge g315) 12 :=
  combine_pieces g315 g316 g64 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg316) (by exact @boundg64) (by decide) (by decide)

def g314p0 : Rule (edge g314) :=
  labelled_rule g314 g8 g315 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg8) (by exact @boundg315) (by decide) (by decide)

def g323 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6)]

def g324 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (6,5)]

theorem boundg324 : Universal (edge g324) 7 :=
  LeafCertificates.relabel g324 g166 ([2, 1, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @boundg166) (by decide)

def g323p0 : Rule (edge g323) :=
  labelled_rule g323 g8 g324 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg8) (by exact @boundg324) (by decide) (by decide)

def g323p2 : Rule (edge g323) :=
  labelled_rule g323 g2 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg2) (by exact @boundg213) (by decide) (by decide)

theorem boundg323 : Universal (edge g323) 10 :=
  by_window ([g323p0, g323p2] : List (Rule (edge g323))).get 10 0 4 (by decide) (by decide)

def g314p8 : Rule (edge g314) :=
  labelled_rule g314 g10 g323 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg10) (by exact @boundg323) (by decide) (by decide)

theorem boundg314 : Universal (edge g314) 20 :=
  by_window ([g314p0, g314p8] : List (Rule (edge g314))).get 20 0 10 (by decide) (by decide)

theorem boundg313 : Universal (edge g313) 20 :=
  combine_pieces g313 g314 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg314) (by exact @boundg2) (by decide) (by decide)

def g309p2 : Rule (edge g309) :=
  labelled_rule g309 g8 g313 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg8) (by exact @boundg313) (by decide) (by decide)

theorem proofr10s0 : Universal (edge g309) 28 :=
  ScoreSeed.by_scores ([g309p1, g309p2] : List (Rule (edge g309))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g309) (E:=edge g310) (by decide) middle23 (by decide))

theorem fixed10s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 0 false) 28 :=
  SingleCatalog.placed _ g309 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr10s0) (by decide)

def cell10s0 : ShortWindow.Cell := ⟨10,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 6 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site010Labels ForkSavingsGroup0.site010Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed10s0)⟩

theorem fixed11s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 0 false) 28 :=
  SingleCatalog.placed _ g309 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr10s0) (by decide)

def cell11s0 : ShortWindow.Cell := ⟨11,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 10 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site011Labels ForkSavingsGroup0.site011Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed11s0)⟩

def g325 : Edges 16 := [(0,1), (0,10), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (11,10), (12,1), (13,12), (13,14), (13,15)]

def g326 : Edges 16 := [(1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (10,0), (10,11), (12,13), (14,13), (15,13)]

noncomputable def middle24grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g326) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g326) middle24grade 28 8 15 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (11,10,true,0), (13,12,true,0), (5,2,false,0), (14,13,false,0), (15,13,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g326) (edge g15) middle24grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g327 : Edges 15 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (12,11), (12,13), (12,14)]

def g328 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,5), (8,7), (8,9), (8,10)]

def g329 : Edges 7 := [(0,1), (2,1), (4,3), (4,5), (4,6)]

theorem boundg329 : Universal (edge g329) 8 :=
  LeafCertificates.relabel g329 g235 ([0, 1, 2, 4, 3, 5, 6]).get true (by decide) (by decide) (by exact @boundg235) (by decide)

theorem boundg328 : Universal (edge g328) 12 :=
  combine_pieces g328 g184 g329 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg184) (by exact @boundg329) (by decide) (by decide)

theorem boundg327 : Universal (edge g327) 16 :=
  combine_pieces g327 g6 g328 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg6) (by exact @boundg328) (by decide) (by decide)

def g325p1 : Rule (edge g325) :=
  labelled_rule g325 g327 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg327) (by exact @boundg8) (by decide) (by decide)

def g330 : Edges 15 := [(0,1), (0,9), (5,1), (6,5), (7,5), (8,5), (10,9), (11,1), (12,11), (12,13), (12,14)]

def g331 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (8,1), (9,8), (9,10), (9,11)]

def g332 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (6,5), (7,0), (8,7), (8,9), (8,10)]

def g333 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (6,7), (6,8)]

def g334 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

theorem boundg334 : Universal (edge g334) 8 :=
  LeafCertificates.relabel g334 g91 ([0, 4, 5, 6, 7, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg91) (by decide)

def g333p6 : Rule (edge g333) :=
  labelled_rule g333 g8 g334 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg8) (by exact @boundg334) (by decide) (by decide)

def g335 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg335 : Universal (edge g335) 7 :=
  LeafCertificates.relabel g335 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g333p1 : Rule (edge g333) :=
  labelled_rule g333 g2 g335 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg2) (by exact @boundg335) (by decide) (by decide)

theorem boundg333 : Universal (edge g333) 14 :=
  by_window ([g333p6, g333p1] : List (Rule (edge g333))).get 14 0 7 (by decide) (by decide)

theorem boundg332 : Universal (edge g332) 14 :=
  combine_pieces g332 g333 g64 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg333) (by exact @boundg64) (by decide) (by decide)

def g331p0 : Rule (edge g331) :=
  labelled_rule g331 g8 g332 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg8) (by exact @boundg332) (by decide) (by decide)

def g331p8 : Rule (edge g331) :=
  labelled_rule g331 g23 g323 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg23) (by exact @boundg323) (by decide) (by decide)

theorem boundg331 : Universal (edge g331) 20 :=
  by_window ([g331p0, g331p8] : List (Rule (edge g331))).get 20 0 10 (by decide) (by decide)

theorem boundg330 : Universal (edge g330) 20 :=
  combine_pieces g330 g331 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg331) (by exact @boundg2) (by decide) (by decide)

def g325p2 : Rule (edge g325) :=
  labelled_rule g325 g8 g330 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg8) (by exact @boundg330) (by decide) (by decide)

theorem proofr10s1 : Universal (edge g325) 28 :=
  ScoreSeed.by_scores ([g325p1, g325p2] : List (Rule (edge g325))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g325) (E:=edge g326) (by decide) middle24 (by decide))

theorem fixed10s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 0 true) 28 :=
  SingleCatalog.placed _ g325 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr10s1) (by decide)

def cell10s1 : ShortWindow.Cell := ⟨10,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 6 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site010Labels ForkSavingsGroup0.site010Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed10s1)⟩

theorem fixed11s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g101) 1 0 true) 28 :=
  SingleCatalog.placed _ g325 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr10s1) (by decide)

def cell11s1 : ShortWindow.Cell := ⟨11,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g100) 10 true (edge ForkSavingsGroup0.g101) 1
    ForkSavingsGroup0.site011Labels ForkSavingsGroup0.site011Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed11s1)⟩

def g336 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11), (12,1), (13,12), (14,13), (15,13)]

def g337 : Edges 16 := [(0,10), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,10), (12,13), (13,14), (13,15)]

noncomputable def middle25grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle25 : PortOrder.Middle (edge g337) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g337) middle25grade 28 8 15 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,true,0), (3,2,false,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (4,2,false,0), (5,2,false,0), (11,10,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g337) (edge g15) middle25grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g338 : Edges 15 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10), (12,11), (13,12), (14,12)]

def g339 : Edges 11 := [(2,1), (3,1), (4,1), (5,0), (5,6), (8,7), (9,8), (10,8)]

def g340 : Edges 7 := [(1,0), (1,2), (4,3), (5,4), (6,4)]

theorem boundg340 : Universal (edge g340) 8 :=
  LeafCertificates.relabel g340 g136 ([4, 5, 6, 3, 1, 0, 2]).get false (by decide) (by decide) (by exact @boundg136) (by decide)

theorem boundg339 : Universal (edge g339) 12 :=
  combine_pieces g339 g184 g340 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg184) (by exact @boundg340) (by decide) (by decide)

theorem boundg338 : Universal (edge g338) 16 :=
  combine_pieces g338 g6 g339 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg6) (by exact @boundg339) (by decide) (by decide)

def g336p1 : Rule (edge g336) :=
  labelled_rule g336 g338 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg338) (by exact @boundg8) (by decide) (by decide)

def g341 : Edges 15 := [(0,1), (5,1), (6,5), (7,5), (8,5), (9,0), (9,10), (11,1), (12,11), (13,12), (14,12)]

def g342 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,1), (9,8), (10,9), (11,9)]

def g343 : Edges 8 := [(0,1), (2,0), (2,3), (4,1), (5,4), (6,5), (7,5)]

def g344 : Edges 5 := [(0,1), (2,0), (2,3), (4,1)]

theorem boundg344 : Universal (edge g344) 5 :=
  LeafCertificates.relabel g344 g258 ([2, 0, 3, 4, 1]).get false (by decide) (by decide) (by exact @boundg258) (by decide)

def g343p5 : Rule (edge g343) :=
  labelled_rule g343 g4 g344 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg4) (by exact @boundg344) (by decide) (by decide)

def g345 : Edges 7 := [(0,1), (3,1), (4,3), (5,4), (6,4)]

def g346 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

theorem boundg346 : Universal (edge g346) 8 :=
  LeafCertificates.relabel g346 g7 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg345 : Universal (edge g345) 8 :=
  combine_pieces g345 g346 g15 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg346) (by exact @boundg15) (by decide) (by decide)

def g343p2 : Rule (edge g343) :=
  labelled_rule g343 g8 g345 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg8) (by exact @boundg345) (by decide) (by decide)

theorem boundg343 : Universal (edge g343) 10 :=
  by_window ([g343p5, g343p2] : List (Rule (edge g343))).get 10 0 5 (by decide) (by decide)

def g342p2 : Rule (edge g342) :=
  labelled_rule g342 g2 g343 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg2) (by exact @boundg343) (by decide) (by decide)

def g347 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (7,1), (8,7), (9,8), (10,8)]

def g347p0 : Rule (edge g347) :=
  labelled_rule g347 g37 g317 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 10 (by exact @boundg37) (by exact @boundg317) (by decide) (by decide)

def g348 : Edges 10 := [(0,1), (2,1), (3,2), (4,0), (4,5), (6,1), (7,6), (8,7), (9,7)]

def g348p0 : Rule (edge g348) :=
  labelled_rule g348 g37 g319 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg37) (by exact @boundg319) (by decide) (by decide)

def g349 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (4,5)]

def g349p0 : Rule (edge g349) :=
  labelled_rule g349 g37 g63 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg37) (by exact @boundg63) (by decide) (by decide)

def g350 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg350 : Universal (edge g350) 4 :=
  LeafCertificates.relabel g350 g320 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @boundg320) (by decide)

def g349p2 : Rule (edge g349) :=
  labelled_rule g349 g15 g350 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg15) (by exact @boundg350) (by decide) (by decide)

def g351 : Edges 5 := [(0,1), (2,1), (3,0), (3,4)]

theorem boundg351 : Universal (edge g351) 5 :=
  LeafCertificates.relabel g351 g344 ([0, 1, 4, 2, 3]).get false (by decide) (by decide) (by exact @boundg344) (by decide)

def g349p3 : Rule (edge g349) :=
  labelled_rule g349 g8 g351 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg8) (by exact @boundg351) (by decide) (by decide)

theorem boundg349 : Universal (edge g349) 6 :=
  by_window ([g349p0, g349p2, g349p3] : List (Rule (edge g349))).get 6 0 3 (by decide) (by decide)

def g348p6 : Rule (edge g348) :=
  labelled_rule g348 g10 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg10) (by exact @boundg349) (by decide) (by decide)

def g348p2 : Rule (edge g348) :=
  labelled_rule g348 g15 g343 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 10 (by exact @boundg15) (by exact @boundg343) (by decide) (by decide)

def g352 : Edges 9 := [(0,1), (2,1), (3,2), (5,1), (6,5), (7,6), (8,6)]

def g353 : Edges 8 := [(0,1), (2,1), (3,2), (4,1), (5,4), (6,5), (7,5)]

def g354 : Edges 4 := [(0,1), (2,1), (3,2)]

theorem boundg354 : Universal (edge g354) 4 :=
  LeafCertificates.relabel g354 g350 ([3, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg350) (by decide)

def g353p4 : Rule (edge g353) :=
  labelled_rule g353 g10 g354 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg10) (by exact @boundg354) (by decide) (by decide)

def g355 : Edges 5 := [(0,1), (2,1), (3,2), (4,1)]

theorem boundg355 : Universal (edge g355) 7 :=
  LeafCertificates.relabel g355 g335 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg335) (by decide)

def g353p5 : Rule (edge g353) :=
  labelled_rule g353 g4 g355 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg4) (by exact @boundg355) (by decide) (by decide)

theorem boundg353 : Universal (edge g353) 11 :=
  by_window ([g353p4, g353p5] : List (Rule (edge g353))).get 11 2 4 (by decide) (by decide)

theorem boundg352 : Universal (edge g352) 11 :=
  combine_pieces g352 g353 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg353) (by exact @boundg15) (by decide) (by decide)

def g348p4 : Rule (edge g348) :=
  labelled_rule g348 g8 g352 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg8) (by exact @boundg352) (by decide) (by decide)

theorem boundg348 : Universal (edge g348) 12 :=
  by_window ([g348p0, g348p6, g348p2, g348p4] : List (Rule (edge g348))).get 12 0 6 (by decide) (by decide)

def g347p3 : Rule (edge g347) :=
  labelled_rule g347 g8 g348 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg8) (by exact @boundg348) (by decide) (by decide)

def g356 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6)]

def g356p2 : Rule (edge g356) :=
  labelled_rule g356 g4 g350 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg4) (by exact @boundg350) (by decide) (by decide)

def g356p3 : Rule (edge g356) :=
  labelled_rule g356 g8 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg8) (by exact @boundg349) (by decide) (by decide)

theorem boundg356 : Universal (edge g356) 8 :=
  by_window ([g356p2, g356p3] : List (Rule (edge g356))).get 8 0 4 (by decide) (by decide)

def g347p7 : Rule (edge g347) :=
  labelled_rule g347 g10 g356 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg10) (by exact @boundg356) (by decide) (by decide)

theorem boundg347 : Universal (edge g347) 16 :=
  by_window ([g347p0, g347p3, g347p7] : List (Rule (edge g347))).get 16 0 8 (by decide) (by decide)

def g342p3 : Rule (edge g342) :=
  labelled_rule g342 g8 g347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg8) (by exact @boundg347) (by decide) (by decide)

theorem boundg342 : Universal (edge g342) 20 :=
  by_window ([g342p2, g342p3] : List (Rule (edge g342))).get 20 0 10 (by decide) (by decide)

theorem boundg341 : Universal (edge g341) 20 :=
  combine_pieces g341 g342 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg342) (by exact @boundg2) (by decide) (by decide)

def g336p2 : Rule (edge g336) :=
  labelled_rule g336 g8 g341 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg8) (by exact @boundg341) (by decide) (by decide)

theorem proofr16s0 : Universal (edge g336) 28 :=
  ScoreSeed.by_scores ([g336p1, g336p2] : List (Rule (edge g336))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g336) (E:=edge g337) (by decide) middle25 (by decide))

theorem fixed16s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 0 false) 28 :=
  SingleCatalog.placed _ g336 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr16s0) (by decide)

def cell16s0 : ShortWindow.Cell := ⟨16,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 6 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site016Labels ForkSavingsGroup0.site016Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed16s0)⟩

theorem fixed17s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 0 false) 28 :=
  SingleCatalog.placed _ g336 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr16s0) (by decide)

def cell17s0 : ShortWindow.Cell := ⟨17,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 10 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site017Labels ForkSavingsGroup0.site017Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed17s0)⟩

def g357 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,0), (10,11), (12,1), (13,12), (13,14), (13,15)]

def g358 : Edges 16 := [(0,10), (1,0), (1,2), (1,6), (1,12), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,10), (12,13), (14,13), (15,13)]

noncomputable def middle26grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle26 : PortOrder.Middle (edge g358) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g358) middle26grade 28 8 15 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (12,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,12,true,0), (11,10,false,0), (14,13,false,0), (15,13,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g358) (edge g15) middle26grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg15) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g359 : Edges 15 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10), (12,11), (12,13), (12,14)]

def g360 : Edges 11 := [(2,1), (3,1), (4,1), (5,0), (5,6), (8,7), (8,9), (8,10)]

theorem boundg360 : Universal (edge g360) 12 :=
  LeafCertificates.relabel g360 g328 ([0, 8, 7, 9, 10, 5, 6, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg328) (by decide)

theorem boundg359 : Universal (edge g359) 16 :=
  combine_pieces g359 g6 g360 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg6) (by exact @boundg360) (by decide) (by decide)

def g357p1 : Rule (edge g357) :=
  labelled_rule g357 g359 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg359) (by exact @boundg8) (by decide) (by decide)

def g361 : Edges 15 := [(0,1), (5,1), (6,5), (7,5), (8,5), (9,0), (9,10), (11,1), (12,11), (12,13), (12,14)]

def g362 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,1), (9,8), (9,10), (9,11)]

def g363 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,1)]

def g364 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,1)]

def g364p2 : Rule (edge g364) :=
  labelled_rule g364 g2 g344 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg2) (by exact @boundg344) (by decide) (by decide)

def g365 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,0), (5,6), (7,1)]

def g365p0 : Rule (edge g365) :=
  labelled_rule g365 g37 g318 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4)]).get
    2 5 (by exact @boundg37) (by exact @boundg318) (by decide) (by decide)

def g366 : Edges 7 := [(0,1), (2,1), (3,2), (4,0), (4,5), (6,1)]

def g366p0 : Rule (edge g366) :=
  labelled_rule g366 g37 g320 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg37) (by exact @boundg320) (by decide) (by decide)

def g366p6 : Rule (edge g366) :=
  labelled_rule g366 g8 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ())]).get
    0 6 (by exact @boundg8) (by exact @boundg349) (by decide) (by decide)

theorem boundg366 : Universal (edge g366) 8 :=
  by_window ([g366p0, g366p6] : List (Rule (edge g366))).get 8 0 4 (by decide) (by decide)

def g365p3 : Rule (edge g365) :=
  labelled_rule g365 g8 g366 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg8) (by exact @boundg366) (by decide) (by decide)

theorem boundg365 : Universal (edge g365) 10 :=
  by_window ([g365p0, g365p3] : List (Rule (edge g365))).get 10 0 5 (by decide) (by decide)

def g364p3 : Rule (edge g364) :=
  labelled_rule g364 g8 g365 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg8) (by exact @boundg365) (by decide) (by decide)

def g364p0 : Rule (edge g364) :=
  labelled_rule g364 g37 g322 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5)]).get
    2 8 (by exact @boundg37) (by exact @boundg322) (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 12 :=
  by_window ([g364p2, g364p3, g364p0] : List (Rule (edge g364))).get 12 0 5 (by decide) (by decide)

theorem boundg363 : Universal (edge g363) 12 :=
  combine_pieces g363 g364 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg364) (by exact @boundg4) (by decide) (by decide)

def g362p9 : Rule (edge g362) :=
  labelled_rule g362 g8 g363 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg8) (by exact @boundg363) (by decide) (by decide)

def g367 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g367p2 : Rule (edge g367) :=
  labelled_rule g367 g2 g350 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg2) (by exact @boundg350) (by decide) (by decide)

def g367p3 : Rule (edge g367) :=
  labelled_rule g367 g8 g356 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg8) (by exact @boundg356) (by decide) (by decide)

def g367p0 : Rule (edge g367) :=
  labelled_rule g367 g37 g298 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 7 (by exact @boundg37) (by exact @boundg298) (by decide) (by decide)

theorem boundg367 : Universal (edge g367) 10 :=
  by_window ([g367p2, g367p3, g367p0] : List (Rule (edge g367))).get 10 0 4 (by decide) (by decide)

def g362p8 : Rule (edge g362) :=
  labelled_rule g362 g23 g367 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg23) (by exact @boundg367) (by decide) (by decide)

theorem boundg362 : Universal (edge g362) 20 :=
  by_window ([g362p9, g362p8] : List (Rule (edge g362))).get 20 0 10 (by decide) (by decide)

theorem boundg361 : Universal (edge g361) 20 :=
  combine_pieces g361 g362 g2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg362) (by exact @boundg2) (by decide) (by decide)

def g357p2 : Rule (edge g357) :=
  labelled_rule g357 g8 g361 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg8) (by exact @boundg361) (by decide) (by decide)

theorem proofr16s1 : Universal (edge g357) 28 :=
  ScoreSeed.by_scores ([g357p1, g357p2] : List (Rule (edge g357))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g357) (E:=edge g358) (by decide) middle26 (by decide))

theorem fixed16s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 0 true) 28 :=
  SingleCatalog.placed _ g357 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr16s1) (by decide)

def cell16s1 : ShortWindow.Cell := ⟨16,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 6 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site016Labels ForkSavingsGroup0.site016Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed16s1)⟩

theorem fixed17s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g121) 1 0 true) 28 :=
  SingleCatalog.placed _ g357 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr16s1) (by decide)

def cell17s1 : ShortWindow.Cell := ⟨17,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup0.g120) 10 true (edge ForkSavingsGroup0.g121) 1
    ForkSavingsGroup0.site017Labels ForkSavingsGroup0.site017Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed17s1)⟩

def cells : List ShortWindow.Cell := [cell1s1, cell1s0, cell2s0, cell2s1, cell3s1, cell3s0, cell4s0, cell4s1, cell5s0, cell5s1, cell6s1, cell6s0, cell7s0, cell7s1, cell8s0, cell8s1, cell10s0, cell11s0, cell10s1, cell11s1, cell16s0, cell17s0, cell16s1, cell17s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group0
