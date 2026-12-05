import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group3
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g1 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g1) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) middle0grade 30 8 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (10,9,false,0), (11,9,false,0), (7,6,false,0), (8,6,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) middle0grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 16 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (8,9), (8,10), (11,12), (13,11), (14,13), (15,13)]

def g4 : Edges 0 := []

def g5 : Edges 4 := [(0,1), (2,1), (3,1)]

def g6 : Edges 12 := [(1,0), (1,2), (1,3), (4,5), (4,6), (7,8), (9,7), (10,9), (11,9)]

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g7 : Edges 4 := [(1,0), (1,2), (1,3)]

def g8 : Edges 8 := [(0,1), (0,2), (3,4), (5,3), (6,5), (7,5)]

theorem boundg7 : Universal (edge g7) 6 :=
  LeafCertificates.relabel g7 g5 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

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
  combine_pieces g3 g5 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g11 : Edges 16 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (8,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g12 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (5,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g13 : Edges 3 := [(1,0), (2,0)]

noncomputable def middle1grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g12) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g12) middle1grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (5,0,false,0), (2,1,false,0), (6,5,true,0), (7,5,true,0), (3,2,true,0), (4,2,true,0), (11,10,false,0), (12,10,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g12) (edge g2) middle1grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g12p0 : Rule (edge g12) :=
  labelled_rule g12 g6 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg6) (by exact @boundg4) (by decide) (by decide)

def g14 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g15 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g16 : Edges 2 := []

def g17 : Edges 9 := [(1,0), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g18 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

def g19 : Edges 4 := [(1,0), (2,0), (2,3)]

theorem boundg16 : Universal (edge g16) 2 :=
  LeafCertificates.relabel g16 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg19 : Universal (edge g19) 4 :=
  LeafCertificates.relabel g19 PortBatch.g8 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g18p4 : Rule (edge g18) :=
  labelled_rule g18 g16 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg16) (by exact @boundg19) (by decide) (by decide)

def g20 : Edges 6 := [(1,0), (2,0), (2,3), (4,2), (5,4)]

def g21 : Edges 2 := [(1,0)]

def g22 : Edges 3 := [(1,0)]

theorem boundg21 : Universal (edge g21) 2 :=
  LeafCertificates.relabel g21 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg22 : Universal (edge g22) 3 :=
  LeafCertificates.relabel g22 PortBatch.g117 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g20p2 : Rule (edge g20) :=
  labelled_rule g20 g21 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

def g20p4 : Rule (edge g20) :=
  labelled_rule g20 g2 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg19) (by decide) (by decide)

def g23 : Edges 5 := [(1,0), (2,0), (2,3), (4,2)]

theorem boundg23 : Universal (edge g23) 5 :=
  LeafCertificates.relabel g23 PortBatch.g314 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g20p5 : Rule (edge g20) :=
  labelled_rule g20 g4 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 6 :=
  by_window ([g20p2, g20p4, g20p5] : List (Rule (edge g20))).get 6 0 3 (by decide) (by decide)

def g18p5 : Rule (edge g18) :=
  labelled_rule g18 g4 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg20) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 8 :=
  by_window ([g18p4, g18p5] : List (Rule (edge g18))).get 8 0 4 (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 9 :=
  combine_pieces g17 g18 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg18) (by exact @boundg16) (by decide) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g4 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg17) (by decide) (by decide)

def g24 : Edges 6 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg13 : Universal (edge g13) 4 :=
  LeafCertificates.relabel g13 g9 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg9) (by decide)

theorem boundg24 : Universal (edge g24) 7 :=
  LeafCertificates.relabel g24 PendantCases.g656 ([2, 1, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg656) (by decide)

def g15p5 : Rule (edge g15) :=
  labelled_rule g15 g13 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg13) (by exact @boundg24) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 14 :=
  by_window ([g15p2, g15p5] : List (Rule (edge g15))).get 14 0 7 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  combine_pieces g14 g15 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg15) (by exact @boundg16) (by decide) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g4 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

def g25 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g26 : Edges 8 := [(3,0), (3,4), (5,3), (6,5), (7,5)]

def g27 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg26 : Universal (edge g26) 8 :=
  combine_pieces g26 g27 g16 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg27) (by exact @boundg16) (by decide) (by decide)

def g25p1 : Rule (edge g25) :=
  labelled_rule g25 g4 g26 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg26) (by decide) (by decide)

def g28 : Edges 5 := [(1,0), (1,2), (1,3)]

theorem boundg28 : Universal (edge g28) 6 :=
  LeafCertificates.relabel g28 PortBatch.g446 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g25p4 : Rule (edge g25) :=
  labelled_rule g25 g13 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg28) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 12 :=
  by_window ([g25p1, g25p4] : List (Rule (edge g25))).get 12 0 6 (by decide) (by decide)

def g12p1 : Rule (edge g12) :=
  labelled_rule g12 g9 g25 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @boundg9) (by exact @boundg25) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 22 :=
  ScoreSeed.by_scores ([g12p0, g12p5, g12p1] : List (Rule (edge g12))).get 22 9 11 (by decide) middle1

theorem boundg11 : Universal (edge g11) 22 :=
  combine_pieces g11 g12 g13 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g4 g11 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

theorem proofr62s0 : Universal (edge g0) 30 :=
  ScoreSeed.by_scores ([g0p0, g0p1] : List (Rule (edge g0))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) middle0 (by decide))

theorem fixed62s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g62) 0 1 false) 30 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr62s0) (by decide)

def cell62s0 : ShortWindow.Cell := ⟨62,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g61) 9 true (edge ForkSavingsGroup3.g62) 0
    ForkSavingsGroup3.site062Labels ForkSavingsGroup3.site062Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed62s0)⟩

def g29 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g30 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (9,10), (9,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle2grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g30) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g30) middle2grade 30 9 16 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g30) (edge g2) middle2grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g31 : Edges 16 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (13,11), (13,14), (13,15)]

def g32 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (9,7), (9,10), (9,11)]

def g33 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (5,6), (5,7)]

def g34 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg34 : Universal (edge g34) 7 :=
  LeafCertificates.relabel g34 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg33 : Universal (edge g33) 9 :=
  combine_pieces g33 g34 g13 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg34) (by exact @boundg13) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 13 :=
  combine_pieces g32 g7 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg7) (by exact @boundg33) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 17 :=
  combine_pieces g31 g5 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg5) (by exact @boundg32) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g31 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg31) (by exact @boundg4) (by decide) (by decide)

def g35 : Edges 16 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g36 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g37 : Edges 12 := [(1,0), (4,0), (5,4), (6,4), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g38 : Edges 10 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g39 : Edges 9 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6)]

def g40 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6)]

def g40p2 : Rule (edge g40) :=
  labelled_rule g40 g16 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg16) (by exact @boundg19) (by decide) (by decide)

def g41 : Edges 6 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg41 : Universal (edge g41) 6 :=
  LeafCertificates.relabel g41 PendantCorners61.g89 ([1, 2, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PendantCorners61.boundg89) (by decide)

def g40p5 : Rule (edge g40) :=
  labelled_rule g40 g4 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg41) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 8 :=
  by_window ([g40p2, g40p5] : List (Rule (edge g40))).get 8 0 4 (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 9 :=
  combine_pieces g39 g40 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @boundg40) (by exact @boundg16) (by decide) (by decide)

def g38p7 : Rule (edge g38) :=
  labelled_rule g38 g4 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg39) (by decide) (by decide)

def g38p5 : Rule (edge g38) :=
  labelled_rule g38 g9 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg9) (by exact @boundg41) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 13 :=
  by_window ([g38p7, g38p5] : List (Rule (edge g38))).get 13 0 6 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 13 :=
  combine_pieces g37 g38 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg38) (by exact @boundg16) (by decide) (by decide)

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g4 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg4) (by exact @boundg37) (by decide) (by decide)

def g42 : Edges 9 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5)]

def g43 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5)]

def g44 : Edges 7 := [(1,0), (4,0), (5,4), (6,4)]

def g45 : Edges 5 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg45 : Universal (edge g45) 5 :=
  LeafCertificates.relabel g45 PortBatch.g358 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg44 : Universal (edge g44) 7 :=
  combine_pieces g44 g45 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg45) (by exact @boundg16) (by decide) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g4 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg44) (by decide) (by decide)

def g46 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg46 : Universal (edge g46) 5 :=
  LeafCertificates.relabel g46 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g9 g46 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 5 (by exact @boundg9) (by exact @boundg46) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 11 :=
  by_window ([g43p2, g43p1] : List (Rule (edge g43))).get 11 0 5 (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 11 :=
  combine_pieces g42 g43 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg43) (by exact @boundg2) (by decide) (by decide)

def g36p8 : Rule (edge g36) :=
  labelled_rule g36 g9 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg9) (by exact @boundg42) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 22 :=
  by_window ([g36p2, g36p8] : List (Rule (edge g36))).get 22 0 11 (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 22 :=
  combine_pieces g35 g36 g13 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg36) (by exact @boundg13) (by decide) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g4 g35 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg35) (by decide) (by decide)

def g47 : Edges 13 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

def g48 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

def g49 : Edges 12 := [(0,1), (0,5), (0,9), (2,1), (2,3), (2,4), (5,6), (7,6), (8,6), (9,10), (9,11)]

noncomputable def middle3grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g49) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) middle3grade 21 9 11 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g2) middle3grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 11 := [(0,1), (2,1), (3,1), (5,4), (5,6), (5,7), (9,8), (10,8)]

def g51 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (6,4)]

theorem boundg51 : Universal (edge g51) 8 :=
  LeafCertificates.relabel g51 PortBatch.g652 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg50 : Universal (edge g50) 12 :=
  combine_pieces g50 g5 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg5) (by exact @boundg51) (by decide) (by decide)

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g50 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg50) (by exact @boundg4) (by decide) (by decide)

def g52 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8)]

theorem boundg52 : Universal (edge g52) 12 :=
  combine_pieces g52 g43 g13 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg43) (by exact @boundg13) (by decide) (by decide)

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g4 g52 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg52) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 21 :=
  ScoreSeed.by_scores ([g48p0, g48p1] : List (Rule (edge g48))).get 21 9 11 (by decide) (PortOrder.turn_middle (D:=edge g48) (E:=edge g49) (by decide) middle3 (by decide))

theorem boundg47 : Universal (edge g47) 21 :=
  combine_pieces g47 g48 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    21 1 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

def g29p12 : Rule (edge g29) :=
  labelled_rule g29 g9 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg9) (by exact @boundg47) (by decide) (by decide)

theorem proofr63s1 : Universal (edge g29) 30 :=
  ScoreSeed.by_scores ([g29p0, g29p1, g29p12] : List (Rule (edge g29))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g29) (E:=edge g30) (by decide) middle2 (by decide))

theorem fixed63s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g66) 0 1 true) 30 :=
  SingleCatalog.placed _ g29 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr63s1) (by decide)

def cell63s1 : ShortWindow.Cell := ⟨63,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g65) 9 true (edge ForkSavingsGroup3.g66) 0
    ForkSavingsGroup3.site063Labels ForkSavingsGroup3.site063Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed63s1)⟩

def g53 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (9,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g54 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle4grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g54) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g54) middle4grade 30 8 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,false,0), (11,9,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g54) (edge g2) middle4grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g55 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (8,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg55 : Universal (edge g55) 17 :=
  combine_pieces g55 g7 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg7) (by exact @boundg6) (by decide) (by decide)

def g53p0 : Rule (edge g53) :=
  labelled_rule g53 g55 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg55) (by exact @boundg4) (by decide) (by decide)

def g56 : Edges 16 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (8,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g57 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (6,8), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g58 : Edges 14 := [(0,1), (0,2), (0,6), (0,9), (2,3), (4,3), (5,3), (7,6), (8,6), (9,11), (10,9), (11,12), (11,13)]

noncomputable def middle5grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g58) 24 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g58) middle5grade 24 8 12 {11}
    [(9,11,false,0), (12,11,true,0), (0,9,false,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (8,6,false,0), (4,3,false,0), (5,3,false,0), (10,9,false,0), (13,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g58) (edge g2) middle5grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g59 : Edges 13 := [(2,1), (2,3), (2,4), (5,6), (5,7), (8,9), (10,8), (11,10), (12,10)]

def g60 : Edges 9 := [(1,2), (1,3), (4,5), (6,4), (7,6), (8,6)]

def g61 : Edges 6 := [(1,2), (3,1), (4,3), (5,3)]

theorem boundg61 : Universal (edge g61) 6 :=
  LeafCertificates.relabel g61 PortBatch.g306 ([5, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

theorem boundg60 : Universal (edge g60) 9 :=
  combine_pieces g60 g9 g61 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    4 6 (by exact @boundg9) (by exact @boundg61) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 13 :=
  combine_pieces g59 g7 g60 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @boundg7) (by exact @boundg60) (by decide) (by decide)

def g57p0 : Rule (edge g57) :=
  labelled_rule g57 g59 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg59) (by exact @boundg4) (by decide) (by decide)

def g62 : Edges 13 := [(1,0), (2,0), (3,2), (3,4), (3,5), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g63 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g64 : Edges 10 := [(1,0), (2,0), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g65 : Edges 8 := [(1,0), (2,0), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g66 : Edges 7 := [(2,3), (4,2), (5,4), (6,4)]

theorem boundg66 : Universal (edge g66) 7 :=
  LeafCertificates.relabel g66 PendantCorners06.g63 ([2, 3, 1, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg63) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g66 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg66) (by exact @boundg4) (by decide) (by decide)

def g67 : Edges 4 := [(1,0), (2,0)]

theorem boundg67 : Universal (edge g67) 4 :=
  LeafCertificates.relabel g67 PortBatch.g550 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g65p3 : Rule (edge g65) :=
  labelled_rule g65 g13 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg13) (by exact @boundg67) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 11 :=
  by_window ([g65p0, g65p3] : List (Rule (edge g65))).get 11 4 0 (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 11 :=
  combine_pieces g64 g65 g16 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg65) (by exact @boundg16) (by decide) (by decide)

def g63p3 : Rule (edge g63) :=
  labelled_rule g63 g4 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg64) (by decide) (by decide)

def g63p2 : Rule (edge g63) :=
  labelled_rule g63 g9 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg9) (by exact @boundg18) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 16 :=
  by_window ([g63p3, g63p2] : List (Rule (edge g63))).get 16 0 8 (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 16 :=
  combine_pieces g62 g63 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg63) (by exact @boundg16) (by decide) (by decide)

def g57p6 : Rule (edge g57) :=
  labelled_rule g57 g4 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg62) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 24 :=
  ScoreSeed.by_scores ([g57p0, g57p6] : List (Rule (edge g57))).get 24 11 15 (by decide) (PortOrder.turn_middle (D:=edge g57) (E:=edge g58) (by decide) middle5 (by decide))

theorem boundg56 : Universal (edge g56) 24 :=
  combine_pieces g56 g57 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg57) (by exact @boundg16) (by decide) (by decide)

def g53p2 : Rule (edge g53) :=
  labelled_rule g53 g4 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg56) (by decide) (by decide)

def g53p1 : Rule (edge g53) :=
  labelled_rule g53 g9 g12 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 22 (by exact @boundg9) (by exact @boundg12) (by decide) (by decide)

theorem proofr64s0 : Universal (edge g53) 30 :=
  ScoreSeed.by_scores ([g53p0, g53p2, g53p1] : List (Rule (edge g53))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g53) (E:=edge g54) (by decide) middle4 (by decide))

theorem fixed64s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g73) 0 1 false) 30 :=
  SingleCatalog.placed _ g53 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr64s0) (by decide)

def cell64s0 : ShortWindow.Cell := ⟨64,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g72) 9 true (edge ForkSavingsGroup3.g73) 0
    ForkSavingsGroup3.site064Labels ForkSavingsGroup3.site064Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed64s0)⟩

def g68 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g69 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (9,10), (9,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle6grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g69) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g69) middle6grade 30 9 16 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (14,12,true,0), (3,2,false,0), (15,14,true,0), (16,14,true,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g69) (edge g2) middle6grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g70 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (13,11), (14,13), (15,13)]

def g71 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,8), (9,7), (10,9), (11,9)]

def g72 : Edges 8 := [(1,0), (2,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg72 : Universal (edge g72) 9 :=
  combine_pieces g72 g13 g10 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg13) (by exact @boundg10) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 13 :=
  combine_pieces g71 g7 g72 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg7) (by exact @boundg72) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 17 :=
  combine_pieces g70 g7 g71 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg7) (by exact @boundg71) (by decide) (by decide)

def g68p0 : Rule (edge g68) :=
  labelled_rule g68 g70 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg70) (by exact @boundg4) (by decide) (by decide)

def g73 : Edges 16 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g74 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g75 : Edges 13 := [(1,0), (2,0), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g76 : Edges 11 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g77 : Edges 7 := [(1,0), (2,0), (3,0), (4,3), (5,3)]

theorem boundg77 : Universal (edge g77) 8 :=
  LeafCertificates.relabel g77 PendantCases.g651 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg651) (by decide)

def g76p6 : Rule (edge g76) :=
  labelled_rule g76 g13 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg77) (by decide) (by decide)

def g78 : Edges 10 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g78p2 : Rule (edge g78) :=
  labelled_rule g78 g16 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg16) (by exact @boundg18) (by decide) (by decide)

def g79 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g80 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg80 : Universal (edge g80) 5 :=
  LeafCertificates.relabel g80 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g79p4 : Rule (edge g79) :=
  labelled_rule g79 g13 g80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg13) (by exact @boundg80) (by decide) (by decide)

def g79p1 : Rule (edge g79) :=
  labelled_rule g79 g16 g27 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg16) (by exact @boundg27) (by decide) (by decide)

def g81 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g82 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg82 : Universal (edge g82) 5 :=
  PortSmall.certified g82 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([4, 3, 2, 0, 1]).get, ([0, 2, 1, 3, 4]).get, ([1, 4, 3, 0, 2]).get, ([4, 3, 0, 1, 2]).get, ([2, 0, 3, 1, 4]).get, ([1, 0, 2, 3, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g81p5 : Rule (edge g81) :=
  labelled_rule g81 g16 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg16) (by exact @boundg82) (by decide) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g4 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 10 :=
  by_window ([g81p5, g81p2] : List (Rule (edge g81))).get 10 0 5 (by decide) (by decide)

def g79p2 : Rule (edge g79) :=
  labelled_rule g79 g4 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg81) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 12 :=
  by_window ([g79p4, g79p1, g79p2] : List (Rule (edge g79))).get 12 0 5 (by decide) (by decide)

def g78p1 : Rule (edge g78) :=
  labelled_rule g78 g4 g79 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg79) (by decide) (by decide)

def g78p5 : Rule (edge g78) :=
  labelled_rule g78 g13 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg13) (by exact @boundg41) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 14 :=
  by_window ([g78p2, g78p1, g78p5] : List (Rule (edge g78))).get 14 0 6 (by decide) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g4 g78 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg78) (by decide) (by decide)

def g76p3 : Rule (edge g76) :=
  labelled_rule g76 g16 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 11 (by exact @boundg16) (by exact @boundg65) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 16 :=
  by_window ([g76p6, g76p1, g76p3] : List (Rule (edge g76))).get 16 0 8 (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 16 :=
  combine_pieces g75 g76 g16 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg76) (by exact @boundg16) (by decide) (by decide)

def g74p3 : Rule (edge g74) :=
  labelled_rule g74 g4 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg75) (by decide) (by decide)

def g83 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6)]

def g84 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6)]

def g85 : Edges 8 := [(1,0), (2,0), (5,0), (6,5), (7,5)]

def g86 : Edges 6 := [(1,0), (2,0), (3,0), (4,3), (5,3)]

theorem boundg86 : Universal (edge g86) 8 :=
  LeafCertificates.relabel g86 PortBatch.g810 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg85 : Universal (edge g85) 8 :=
  combine_pieces g85 g86 g16 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg86) (by exact @boundg16) (by decide) (by decide)

def g84p3 : Rule (edge g84) :=
  labelled_rule g84 g4 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg85) (by decide) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g9 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg9) (by exact @boundg45) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 12 :=
  by_window ([g84p3, g84p2] : List (Rule (edge g84))).get 12 0 5 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 12 :=
  combine_pieces g83 g84 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @boundg84) (by exact @boundg2) (by decide) (by decide)

def g74p9 : Rule (edge g74) :=
  labelled_rule g74 g13 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg13) (by exact @boundg83) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 24 :=
  by_window ([g74p3, g74p9] : List (Rule (edge g74))).get 24 0 12 (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 24 :=
  combine_pieces g73 g74 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg74) (by exact @boundg16) (by decide) (by decide)

def g68p2 : Rule (edge g68) :=
  labelled_rule g68 g4 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg73) (by decide) (by decide)

def g87 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

def g88 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9)]

noncomputable def middle7grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g88) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g88) middle7grade 21 9 10 {0}
    [(1,0,false,0), (5,0,false,0), (9,0,false,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (10,9,false,0), (11,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g88) (edge g2) middle7grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g89 : Edges 11 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8)]

theorem boundg89 : Universal (edge g89) 12 :=
  combine_pieces g89 g7 g51 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg7) (by exact @boundg51) (by decide) (by decide)

def g88p0 : Rule (edge g88) :=
  labelled_rule g88 g89 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg89) (by exact @boundg4) (by decide) (by decide)

def g90 : Edges 11 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8)]

theorem boundg90 : Universal (edge g90) 12 :=
  combine_pieces g90 g84 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg84) (by exact @boundg16) (by decide) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g4 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg90) (by decide) (by decide)

def g88p1 : Rule (edge g88) :=
  labelled_rule g88 g9 g43 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @boundg9) (by exact @boundg43) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 21 :=
  ScoreSeed.by_scores ([g88p0, g88p2, g88p1] : List (Rule (edge g88))).get 21 9 10 (by decide) middle7

theorem boundg87 : Universal (edge g87) 21 :=
  combine_pieces g87 g88 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    21 1 (by exact @boundg88) (by exact @boundg2) (by decide) (by decide)

def g68p12 : Rule (edge g68) :=
  labelled_rule g68 g13 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg13) (by exact @boundg87) (by decide) (by decide)

theorem proofr65s0 : Universal (edge g68) 30 :=
  ScoreSeed.by_scores ([g68p0, g68p2, g68p12] : List (Rule (edge g68))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g68) (E:=edge g69) (by decide) middle6 (by decide))

theorem fixed65s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g77) 0 1 false) 30 :=
  SingleCatalog.placed _ g68 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr65s0) (by decide)

def cell65s0 : ShortWindow.Cell := ⟨65,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g76) 9 true (edge ForkSavingsGroup3.g77) 0
    ForkSavingsGroup3.site065Labels ForkSavingsGroup3.site065Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed65s0)⟩

def g91 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (11,9), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g92 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (9,10), (9,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle8grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g92) 30 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g92) middle8grade 30 9 16 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (14,12,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g92) (edge g2) middle8grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (10,8), (11,12), (13,11), (13,14), (13,15)]

theorem boundg93 : Universal (edge g93) 17 :=
  combine_pieces g93 g7 g32 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg7) (by exact @boundg32) (by decide) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g93 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg93) (by exact @boundg4) (by decide) (by decide)

def g94 : Edges 16 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (10,8), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g95 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,0), (9,10), (11,9), (11,12), (11,13)]

def g96 : Edges 13 := [(1,0), (2,0), (5,0), (6,5), (7,5), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g97 : Edges 11 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g97p6 : Rule (edge g97) :=
  labelled_rule g97 g9 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg9) (by exact @boundg77) (by decide) (by decide)

def g98 : Edges 10 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,0), (6,7)]

def g99 : Edges 8 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,0), (6,7)]

def g100 : Edges 8 := [(0,1), (0,2), (0,3), (0,6), (3,4), (3,5), (7,6)]

noncomputable def middle9grade : Fin 8 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g100) 12 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g100) middle9grade 12 4 6 {3}
    [(0,3,false,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (7,6,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g100) (edge g2) middle9grade {3} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g101 : Edges 7 := [(3,2), (4,2), (5,6)]

def g102 : Edges 4 := [(2,3)]

theorem boundg102 : Universal (edge g102) 4 :=
  LeafCertificates.relabel g102 PortPilot.g63 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

theorem boundg101 : Universal (edge g101) 7 :=
  combine_pieces g101 g13 g102 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2, .inr 3]).get
    4 4 (by exact @boundg13) (by exact @boundg102) (by decide) (by decide)

def g99p0 : Rule (edge g99) :=
  labelled_rule g99 g101 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg101) (by exact @boundg4) (by decide) (by decide)

def g99p1 : Rule (edge g99) :=
  labelled_rule g99 g4 g40 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg40) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 12 :=
  ScoreSeed.by_scores ([g99p0, g99p1] : List (Rule (edge g99))).get 12 5 7 (by decide) (PortOrder.turn_middle (D:=edge g99) (E:=edge g100) (by decide) middle9 (by decide))

theorem boundg98 : Universal (edge g98) 12 :=
  combine_pieces g98 g99 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg99) (by exact @boundg16) (by decide) (by decide)

def g97p8 : Rule (edge g97) :=
  labelled_rule g97 g4 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg98) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 16 :=
  by_window ([g97p6, g97p8] : List (Rule (edge g97))).get 16 0 8 (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 16 :=
  combine_pieces g96 g97 g16 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg97) (by exact @boundg16) (by decide) (by decide)

def g95p3 : Rule (edge g95) :=
  labelled_rule g95 g4 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg96) (by decide) (by decide)

def g95p9 : Rule (edge g95) :=
  labelled_rule g95 g9 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg9) (by exact @boundg83) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 24 :=
  by_window ([g95p3, g95p9] : List (Rule (edge g95))).get 24 0 12 (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 24 :=
  combine_pieces g94 g95 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg95) (by exact @boundg16) (by decide) (by decide)

def g91p2 : Rule (edge g91) :=
  labelled_rule g91 g4 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg94) (by decide) (by decide)

def g91p12 : Rule (edge g91) :=
  labelled_rule g91 g9 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inl 0, .inl 1, .inl 2]).get
    4 21 (by exact @boundg9) (by exact @boundg87) (by decide) (by decide)

theorem proofr65s1 : Universal (edge g91) 30 :=
  ScoreSeed.by_scores ([g91p0, g91p2, g91p12] : List (Rule (edge g91))).get 30 13 20 (by decide) (PortOrder.turn_middle (D:=edge g91) (E:=edge g92) (by decide) middle8 (by decide))

theorem fixed65s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g77) 0 1 true) 30 :=
  SingleCatalog.placed _ g91 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr65s1) (by decide)

def cell65s1 : ShortWindow.Cell := ⟨65,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g76) 9 true (edge ForkSavingsGroup3.g77) 0
    ForkSavingsGroup3.site065Labels ForkSavingsGroup3.site065Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed65s1)⟩

def g103 : Edges 17 := [(0,1), (0,8), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (15,14), (16,14)]

def targetg103at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg103at30mid : PortOrder.Middle (edge g103) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g103) targetg103at30grade 30 12 15 {12}
    [(7,12,true,0), (14,12,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,false,0), (9,8,false,0), (4,3,false,0), (10,9,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (11,10,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g103) (edge g2) targetg103at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g104 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (8,7), (8,9), (10,9), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g105 : Edges 12 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g106 : Edges 4 := [(1,0), (1,2), (3,2)]

def g107 : Edges 11 := [(1,0), (2,1), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g108 : Edges 9 := [(1,0), (2,1), (3,0), (4,3), (4,5), (6,4), (7,6), (8,6)]

def g109 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (4,5)]

def g110 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg110 : Universal (edge g110) 4 :=
  LeafCertificates.relabel g110 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g109p1 : Rule (edge g109) :=
  labelled_rule g109 g2 g110 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg110) (by decide) (by decide)

def g111 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg111 : Universal (edge g111) 5 :=
  PortSmall.certified g111 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g109p2 : Rule (edge g109) :=
  labelled_rule g109 g4 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg111) (by decide) (by decide)

def g112 : Edges 2 := [(0,1)]

def g113 : Edges 3 := [(1,0), (2,1)]

theorem boundg112 : Universal (edge g112) 2 :=
  LeafCertificates.relabel g112 g21 ([1, 0]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg113 : Universal (edge g113) 3 :=
  LeafCertificates.relabel g113 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g109p3 : Rule (edge g109) :=
  labelled_rule g109 g112 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg112) (by exact @boundg113) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 6 :=
  by_window ([g109p1, g109p2, g109p3] : List (Rule (edge g109))).get 6 0 3 (by decide) (by decide)

def g108p6 : Rule (edge g108) :=
  labelled_rule g108 g16 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg16) (by exact @boundg109) (by decide) (by decide)

def g114 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g114p4 : Rule (edge g114) :=
  labelled_rule g114 g16 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg16) (by exact @boundg110) (by decide) (by decide)

def g115 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

def g115p2 : Rule (edge g115) :=
  labelled_rule g115 g21 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

def g115p4 : Rule (edge g115) :=
  labelled_rule g115 g2 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg110) (by decide) (by decide)

def g116 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg116 : Universal (edge g116) 5 :=
  LeafCertificates.relabel g116 PortPilot.g20 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g115p5 : Rule (edge g115) :=
  labelled_rule g115 g4 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 6 :=
  by_window ([g115p2, g115p4, g115p5] : List (Rule (edge g115))).get 6 0 3 (by decide) (by decide)

def g114p5 : Rule (edge g114) :=
  labelled_rule g114 g4 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg115) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 8 :=
  by_window ([g114p4, g114p5] : List (Rule (edge g114))).get 8 0 4 (by decide) (by decide)

def g108p1 : Rule (edge g108) :=
  labelled_rule g108 g2 g114 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg2) (by exact @boundg114) (by decide) (by decide)

def g117 : Edges 5 := [(1,0), (2,1), (3,0)]

theorem boundg117 : Universal (edge g117) 5 :=
  LeafCertificates.relabel g117 PortBatch.g518 ([1, 0, 3, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g108p4 : Rule (edge g108) :=
  labelled_rule g108 g13 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg13) (by exact @boundg117) (by decide) (by decide)

def g118 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (4,5), (6,4), (7,6)]

def g119 : Edges 4 := [(0,1), (2,0), (3,2)]

theorem boundg119 : Universal (edge g119) 4 :=
  LeafCertificates.relabel g119 PortPilot.g12 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g118p3 : Rule (edge g118) :=
  labelled_rule g118 g119 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg119) (by exact @boundg113) (by decide) (by decide)

def g118p4 : Rule (edge g118) :=
  labelled_rule g118 g21 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg21) (by exact @boundg117) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 9 :=
  by_window ([g118p3, g118p4] : List (Rule (edge g118))).get 9 2 3 (by decide) (by decide)

def g108p7 : Rule (edge g108) :=
  labelled_rule g108 g4 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg4) (by exact @boundg118) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 10 :=
  by_window ([g108p6, g108p1, g108p4, g108p7] : List (Rule (edge g108))).get 10 0 5 (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 11 :=
  combine_pieces g107 g108 g16 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 2 (by exact @boundg108) (by exact @boundg16) (by decide) (by decide)

def g105p3 : Rule (edge g105) :=
  labelled_rule g105 g4 g107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg107) (by decide) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g7 g114 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @boundg7) (by exact @boundg114) (by decide) (by decide)

def g120 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g120p5 : Rule (edge g120) :=
  labelled_rule g120 g16 g111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg16) (by exact @boundg111) (by decide) (by decide)

def g120p1 : Rule (edge g120) :=
  labelled_rule g120 g4 g114 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg114) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 10 :=
  by_window ([g120p5, g120p1] : List (Rule (edge g120))).get 10 0 5 (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g9 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg9) (by exact @boundg120) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 16 :=
  by_window ([g105p3, g105p1, g105p2] : List (Rule (edge g105))).get 16 0 8 (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 4 :=
  LeafCertificates.relabel g106 g19 ([3, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg19) (by decide)

theorem boundg104 : Universal (edge g104) 16 :=
  combine_pieces g104 g105 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg105) (by exact @boundg106) (by decide) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g4 g104 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg4) (by exact @boundg104) (by decide) (by decide)

def g121 : Edges 16 := [(0,7), (2,1), (3,2), (3,4), (3,5), (8,7), (8,9), (10,9), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g122 : Edges 5 := [(0,1), (2,1), (2,3), (4,3)]

def g123 : Edges 11 := [(1,0), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg122 : Universal (edge g122) 8 :=
  LeafCertificates.relabel g122 PortBatch.g603 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg603) (by decide)

def g124 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg124 : Universal (edge g124) 7 :=
  LeafCertificates.relabel g124 g34 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg34) (by decide)

theorem boundg123 : Universal (edge g123) 13 :=
  combine_pieces g123 g124 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 8 (by exact @boundg124) (by exact @boundg27) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 18 :=
  combine_pieces g121 g122 g123 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg122) (by exact @boundg123) (by decide) (by decide)

def g103p1 : Rule (edge g103) :=
  labelled_rule g103 g121 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg121) (by exact @boundg4) (by decide) (by decide)

theorem targetg103at30 : Universal (edge g103) 30 :=
  ScoreSeed.by_scores ([g103p0, g103p1] : List (Rule (edge g103))).get 30 12 15 (by decide) targetg103at30mid

theorem fixed68s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g96) 7 1 false) 30 :=
  SingleCatalog.placed _ g103 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg103at30) (by decide)

def cell68s0 : ShortWindow.Cell := ⟨68,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g95) 8 true (edge ForkSavingsGroup3.g96) 7
    ForkSavingsGroup3.site068Labels ForkSavingsGroup3.site068Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed68s0)⟩

def g125 : Edges 17 := [(0,1), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def targetg125at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg125at30mid : PortOrder.Middle (edge g125) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g125) targetg125at30grade 30 12 15 {12}
    [(7,12,true,0), (14,12,false,0), (1,7,true,0), (15,14,false,0), (0,1,false,0), (2,1,false,0), (8,0,false,0), (3,2,true,0), (9,8,true,0), (4,3,true,0), (10,9,false,0), (11,10,true,0), (5,4,false,0), (6,4,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g125) (edge g2) targetg125at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g126 : Edges 16 := [(1,2), (2,3), (4,3), (5,3), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

theorem boundg126 : Universal (edge g126) 18 :=
  LeafCertificates.relabel g126 g121 ([0, 1, 2, 3, 4, 5, 14, 7, 8, 9, 10, 13, 15, 11, 6, 12]).get true (by decide) (by decide) (by exact @boundg121) (by decide)

def g125p1 : Rule (edge g125) :=
  labelled_rule g125 g126 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg126) (by exact @boundg4) (by decide) (by decide)

def g127 : Edges 16 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g128 : Edges 12 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6), (7,2), (7,8), (9,7), (10,9), (11,9)]

def g129 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg129 : Universal (edge g129) 4 :=
  LeafCertificates.relabel g129 g106 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg106) (by decide)

def g128p0 : Rule (edge g128) :=
  labelled_rule g128 g129 g114 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg129) (by exact @boundg114) (by decide) (by decide)

def g130 : Edges 11 := [(0,1), (2,1), (4,3), (4,5), (6,2), (6,7), (8,6), (9,8), (10,8)]

def g131 : Edges 8 := [(0,1), (2,1), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g132 : Edges 3 := [(1,0), (1,2)]

theorem boundg131 : Universal (edge g131) 10 :=
  LeafCertificates.relabel g131 g120 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg120) (by decide)

theorem boundg132 : Universal (edge g132) 4 :=
  LeafCertificates.relabel g132 g13 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg13) (by decide)

theorem boundg130 : Universal (edge g130) 12 :=
  combine_pieces g130 g131 g132 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg131) (by exact @boundg132) (by decide) (by decide)

def g128p3 : Rule (edge g128) :=
  labelled_rule g128 g4 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg130) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 16 :=
  by_window ([g128p0, g128p3] : List (Rule (edge g128))).get 16 0 8 (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 18 :=
  combine_pieces g127 g128 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg128) (by exact @boundg5) (by decide) (by decide)

def g125p2 : Rule (edge g125) :=
  labelled_rule g125 g4 g127 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg127) (by decide) (by decide)

def g133 : Edges 12 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g134 : Edges 11 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg134 : Universal (edge g134) 12 :=
  combine_pieces g134 g5 g114 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg5) (by exact @boundg114) (by decide) (by decide)

def g133p1 : Rule (edge g133) :=
  labelled_rule g133 g4 g134 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg134) (by decide) (by decide)

def g135 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,3)]

def g136 : Edges 5 := [(1,0), (1,2), (2,3), (4,3)]

theorem boundg136 : Universal (edge g136) 5 :=
  LeafCertificates.relabel g136 g111 ([4, 3, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg111) (by decide)

def g135p4 : Rule (edge g135) :=
  labelled_rule g135 g4 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg136) (by decide) (by decide)

def g135p2 : Rule (edge g135) :=
  labelled_rule g135 g21 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg21) (by exact @boundg13) (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 8 :=
  by_window ([g135p4, g135p2] : List (Rule (edge g135))).get 8 0 4 (by decide) (by decide)

def g133p6 : Rule (edge g133) :=
  labelled_rule g133 g10 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 8 (by exact @boundg10) (by exact @boundg135) (by decide) (by decide)

def g137 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g138 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g139 : Edges 6 := [(1,2), (3,2), (4,2), (5,0)]

theorem boundg139 : Universal (edge g139) 6 :=
  LeafCertificates.relabel g139 PortPilot.g39 ([5, 2, 1, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g138p1 : Rule (edge g138) :=
  labelled_rule g138 g4 g139 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg139) (by decide) (by decide)

def g138p2 : Rule (edge g138) :=
  labelled_rule g138 g13 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2]).get
    4 4 (by exact @boundg13) (by exact @boundg13) (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 10 :=
  by_window ([g138p1, g138p2] : List (Rule (edge g138))).get 10 0 4 (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 10 :=
  combine_pieces g137 g138 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg138) (by exact @boundg2) (by decide) (by decide)

def g133p7 : Rule (edge g133) :=
  labelled_rule g133 g13 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg13) (by exact @boundg137) (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 16 :=
  by_window ([g133p1, g133p6, g133p7] : List (Rule (edge g133))).get 16 0 8 (by decide) (by decide)

def g125p0 : Rule (edge g125) :=
  labelled_rule g125 g129 g133 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 16 (by exact @boundg129) (by exact @boundg133) (by decide) (by decide)

theorem targetg125at30 : Universal (edge g125) 30 :=
  ScoreSeed.by_scores ([g125p1, g125p2, g125p0] : List (Rule (edge g125))).get 30 12 15 (by decide) targetg125at30mid

theorem fixed69s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g100) 7 1 false) 30 :=
  SingleCatalog.placed _ g125 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg125at30) (by decide)

def cell69s0 : ShortWindow.Cell := ⟨69,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g99) 8 true (edge ForkSavingsGroup3.g100) 7
    ForkSavingsGroup3.site069Labels ForkSavingsGroup3.site069Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed69s0)⟩

def g140 : Edges 17 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def g141 : Edges 17 := [(0,8), (1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (7,12), (9,8), (9,10), (11,10), (12,14), (13,12), (14,15), (14,16)]

def targetg140at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg140at30mid : PortOrder.Middle (edge g141) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g141) targetg140at30grade 30 12 16 {14}
    [(12,14,false,0), (7,12,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (8,0,true,0), (3,2,false,0), (9,8,false,0), (4,3,true,0), (10,9,true,0), (5,4,false,0), (6,4,false,0), (11,10,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g141) (edge g2) targetg140at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g142 : Edges 16 := [(0,1), (2,1), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g143 : Edges 13 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7), (8,3), (8,9), (10,8), (11,10), (12,10)]

def g144 : Edges 12 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,3), (7,8), (9,7), (10,9), (11,9)]

def g145 : Edges 9 := [(0,1), (2,1), (3,1), (4,3), (4,5), (6,4), (7,6), (8,6)]

def g146 : Edges 8 := [(3,2), (3,4), (5,3), (6,5), (7,5)]

theorem boundg146 : Universal (edge g146) 8 :=
  LeafCertificates.relabel g146 g26 ([1, 2, 0, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg26) (by decide)

def g145p1 : Rule (edge g145) :=
  labelled_rule g145 g146 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg146) (by exact @boundg4) (by decide) (by decide)

def g147 : Edges 3 := [(0,1), (2,1)]

theorem boundg147 : Universal (edge g147) 4 :=
  LeafCertificates.relabel g147 g132 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg132) (by decide)

def g145p3 : Rule (edge g145) :=
  labelled_rule g145 g10 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg10) (by exact @boundg147) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 12 :=
  by_window ([g145p1, g145p3] : List (Rule (edge g145))).get 12 6 0 (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 13 :=
  combine_pieces g144 g145 g132 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg145) (by exact @boundg132) (by decide) (by decide)

def g143p4 : Rule (edge g143) :=
  labelled_rule g143 g4 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg4) (by exact @boundg144) (by decide) (by decide)

def g143p0 : Rule (edge g143) :=
  labelled_rule g143 g129 g120 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg129) (by exact @boundg120) (by decide) (by decide)

def g148 : Edges 7 := [(0,1), (2,1), (3,0), (3,4), (5,4), (5,6)]

def g148p0 : Rule (edge g148) :=
  labelled_rule g148 g129 g21 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg129) (by exact @boundg21) (by decide) (by decide)

def g149 : Edges 6 := [(0,1), (2,1), (3,0), (4,5)]

theorem boundg149 : Universal (edge g149) 6 :=
  LeafCertificates.relabel g149 PortPilot.g82 ([0, 1, 2, 3, 5, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g148p4 : Rule (edge g148) :=
  labelled_rule g148 g149 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg149) (by exact @boundg4) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 8 :=
  by_window ([g148p0, g148p4] : List (Rule (edge g148))).get 8 4 0 (by decide) (by decide)

def g143p3 : Rule (edge g143) :=
  labelled_rule g143 g10 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 8 (by exact @boundg10) (by exact @boundg148) (by decide) (by decide)

def g150 : Edges 10 := [(0,1), (2,1), (3,1), (4,0), (4,5), (6,5), (6,7), (8,3), (8,9)]

def g150p0 : Rule (edge g150) :=
  labelled_rule g150 g129 g111 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg129) (by exact @boundg111) (by decide) (by decide)

def g150p3 : Rule (edge g150) :=
  labelled_rule g150 g112 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg112) (by exact @boundg148) (by decide) (by decide)

def g151 : Edges 9 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,3), (7,8)]

def g152 : Edges 6 := [(0,1), (2,1), (3,1), (4,3), (4,5)]

theorem boundg152 : Universal (edge g152) 8 :=
  LeafCertificates.relabel g152 g135 ([4, 3, 5, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg135) (by decide)

theorem boundg151 : Universal (edge g151) 10 :=
  combine_pieces g151 g152 g132 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    8 4 (by exact @boundg152) (by exact @boundg132) (by decide) (by decide)

def g150p4 : Rule (edge g150) :=
  labelled_rule g150 g4 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg151) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 12 :=
  by_window ([g150p0, g150p3, g150p4] : List (Rule (edge g150))).get 12 0 5 (by decide) (by decide)

def g143p10 : Rule (edge g143) :=
  labelled_rule g143 g16 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg16) (by exact @boundg150) (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 16 :=
  by_window ([g143p4, g143p0, g143p3, g143p10] : List (Rule (edge g143))).get 16 0 8 (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 17 :=
  combine_pieces g142 g143 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 4 (by exact @boundg143) (by exact @boundg9) (by decide) (by decide)

def g140p3 : Rule (edge g140) :=
  labelled_rule g140 g142 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg142) (by exact @boundg4) (by decide) (by decide)

def g153 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

theorem boundg153 : Universal (edge g153) 18 :=
  combine_pieces g153 g128 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg128) (by exact @boundg7) (by decide) (by decide)

def g140p2 : Rule (edge g140) :=
  labelled_rule g140 g4 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg153) (by decide) (by decide)

theorem targetg140at30 : Universal (edge g140) 30 :=
  ScoreSeed.by_scores ([g140p3, g140p2] : List (Rule (edge g140))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g140) (E:=edge g141) (by decide) targetg140at30mid (by decide))

theorem fixed70s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g108) 7 1 false) 30 :=
  SingleCatalog.placed _ g140 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg140at30) (by decide)

def cell70s0 : ShortWindow.Cell := ⟨70,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g107) 8 true (edge ForkSavingsGroup3.g108) 7
    ForkSavingsGroup3.site070Labels ForkSavingsGroup3.site070Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed70s0)⟩

def g154 : Edges 17 := [(0,1), (2,1), (3,2), (3,4), (5,4), (6,4), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def targetg154at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg154at30mid : PortOrder.Middle (edge g154) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g154) targetg154at30grade 30 12 15 {12}
    [(7,12,true,0), (14,12,false,0), (1,7,true,0), (15,14,false,0), (0,1,false,0), (2,1,false,0), (8,0,false,0), (3,2,false,0), (9,8,true,0), (4,3,true,0), (10,9,false,0), (11,10,true,0), (5,4,false,0), (6,4,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g154) (edge g2) targetg154at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g155 : Edges 16 := [(0,1), (2,1), (4,3), (5,3), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

theorem boundg155 : Universal (edge g155) 17 :=
  combine_pieces g155 g143 g13 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 4 (by exact @boundg143) (by exact @boundg13) (by decide) (by decide)

def g154p3 : Rule (edge g154) :=
  labelled_rule g154 g4 g155 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg4) (by exact @boundg155) (by decide) (by decide)

def g156 : Edges 16 := [(2,1), (2,3), (4,3), (5,3), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g157 : Edges 5 := [(1,0), (1,2), (3,2), (3,4)]

def g158 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg157 : Universal (edge g157) 8 :=
  LeafCertificates.relabel g157 g122 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg122) (by decide)

def g159 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

theorem boundg159 : Universal (edge g159) 8 :=
  LeafCertificates.relabel g159 PortBatch.g33 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg158 : Universal (edge g158) 13 :=
  combine_pieces g158 g159 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg159) (by exact @boundg27) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 18 :=
  combine_pieces g156 g157 g158 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg157) (by exact @boundg158) (by decide) (by decide)

def g154p1 : Rule (edge g154) :=
  labelled_rule g154 g156 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg156) (by exact @boundg4) (by decide) (by decide)

def g154p2 : Rule (edge g154) :=
  labelled_rule g154 g5 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    6 16 (by exact @boundg5) (by exact @boundg128) (by decide) (by decide)

theorem targetg154at30 : Universal (edge g154) 30 :=
  ScoreSeed.by_scores ([g154p3, g154p1, g154p2] : List (Rule (edge g154))).get 30 12 15 (by decide) targetg154at30mid

theorem fixed71s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g111) 7 1 false) 30 :=
  SingleCatalog.placed _ g154 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg154at30) (by decide)

def cell71s0 : ShortWindow.Cell := ⟨71,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g110) 8 true (edge ForkSavingsGroup3.g111) 7
    ForkSavingsGroup3.site071Labels ForkSavingsGroup3.site071Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed71s0)⟩

def g160 : Edges 17 := [(0,1), (2,1), (3,2), (4,3), (4,5), (4,6), (7,1), (8,0), (8,9), (10,9), (10,11), (12,7), (12,13), (14,12), (15,14), (16,14)]

def targetg160at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg160at30mid : PortOrder.Middle (edge g160) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g160) targetg160at30grade 30 12 15 {12}
    [(7,12,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (8,0,false,0), (3,2,false,0), (9,8,true,0), (4,3,false,0), (10,9,false,0), (5,4,true,0), (6,4,true,0), (11,10,true,0), (14,12,false,0), (15,14,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g160) (edge g2) targetg160at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g161 : Edges 16 := [(2,1), (3,2), (3,4), (3,5), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

theorem boundg161 : Universal (edge g161) 18 :=
  combine_pieces g161 g157 g123 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg157) (by exact @boundg123) (by decide) (by decide)

def g160p1 : Rule (edge g160) :=
  labelled_rule g160 g161 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg161) (by exact @boundg4) (by decide) (by decide)

def g160p0 : Rule (edge g160) :=
  labelled_rule g160 g129 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 16 (by exact @boundg129) (by exact @boundg105) (by decide) (by decide)

def g162 : Edges 16 := [(0,1), (2,1), (3,2), (6,1), (7,0), (7,8), (9,8), (9,10), (11,6), (11,12), (13,11), (14,13), (15,13)]

def g163 : Edges 14 := [(0,1), (2,1), (3,2), (4,1), (5,0), (5,6), (7,6), (7,8), (9,4), (9,10), (11,9), (12,11), (13,11)]

def g163p0 : Rule (edge g163) :=
  labelled_rule g163 g129 g108 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 10 (by exact @boundg129) (by exact @boundg108) (by decide) (by decide)

def g163p3 : Rule (edge g163) :=
  labelled_rule g163 g4 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg143) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 20 :=
  by_window ([g163p0, g163p3] : List (Rule (edge g163))).get 20 0 10 (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 20 :=
  combine_pieces g162 g163 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 2 (by exact @boundg163) (by exact @boundg16) (by decide) (by decide)

def g160p4 : Rule (edge g160) :=
  labelled_rule g160 g4 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg162) (by decide) (by decide)

theorem targetg160at30 : Universal (edge g160) 30 :=
  ScoreSeed.by_scores ([g160p1, g160p0, g160p4] : List (Rule (edge g160))).get 30 12 15 (by decide) targetg160at30mid

theorem fixed72s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g1) 7 1 false) 30 :=
  SingleCatalog.placed _ g160 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg160at30) (by decide)

def cell72s0 : ShortWindow.Cell := ⟨72,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g0) 8 true (edge ForkSavingsGroup4.g1) 7
    ForkSavingsGroup4.site072Labels ForkSavingsGroup4.site072Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed72s0)⟩

def g164 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (3,4), (5,4), (6,4), (7,1), (9,8), (9,10), (11,10), (12,7), (12,13), (14,12), (15,14), (16,14)]

def targetg164at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg164at30mid : PortOrder.Middle (edge g164) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g164) targetg164at30grade 30 12 15 {12}
    [(7,12,true,0), (14,12,false,0), (1,7,true,0), (15,14,false,0), (0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,true,0), (9,8,false,0), (4,3,true,0), (10,9,true,0), (5,4,false,0), (6,4,false,0), (11,10,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g164) (edge g2) targetg164at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g165 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (8,7), (8,9), (10,9), (11,6), (11,12), (13,11), (14,13), (15,13)]

theorem boundg165 : Universal (edge g165) 16 :=
  combine_pieces g165 g133 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg133) (by exact @boundg106) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g4 g165 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg4) (by exact @boundg165) (by decide) (by decide)

def g166 : Edges 16 := [(0,7), (1,2), (2,3), (4,3), (5,3), (8,7), (8,9), (10,9), (11,6), (11,12), (13,11), (14,13), (15,13)]

theorem boundg166 : Universal (edge g166) 18 :=
  LeafCertificates.relabel g166 g161 ([0, 1, 2, 3, 4, 5, 14, 7, 8, 9, 10, 13, 15, 11, 6, 12]).get true (by decide) (by decide) (by exact @boundg161) (by decide)

def g164p1 : Rule (edge g164) :=
  labelled_rule g164 g166 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg166) (by exact @boundg4) (by decide) (by decide)

theorem targetg164at30 : Universal (edge g164) 30 :=
  ScoreSeed.by_scores ([g164p0, g164p1] : List (Rule (edge g164))).get 30 12 15 (by decide) targetg164at30mid

theorem fixed73s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g25) 7 1 false) 30 :=
  SingleCatalog.placed _ g164 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg164at30) (by decide)

def cell73s1 : ShortWindow.Cell := ⟨73,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g24) 8 false (edge ForkSavingsGroup4.g25) 7
    ForkSavingsGroup4.site073Labels ForkSavingsGroup4.site073Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed73s0)⟩

def g167 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g168 : Edges 17 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (11,12), (12,14), (13,12), (14,15), (14,16)]

def targetg167at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg167at30mid : PortOrder.Middle (edge g168) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g168) targetg167at30grade 30 12 16 {14}
    [(12,14,false,0), (11,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g168) (edge g2) targetg167at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g169 : Edges 16 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g170 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g171 : Edges 11 := [(0,5), (2,1), (2,3), (2,4), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg170 : Universal (edge g170) 8 :=
  LeafCertificates.relabel g170 PortBatch.g84 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g172 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg172 : Universal (edge g172) 8 :=
  LeafCertificates.relabel g172 g18 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg18) (by decide)

theorem boundg171 : Universal (edge g171) 12 :=
  combine_pieces g171 g7 g172 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg7) (by exact @boundg172) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 17 :=
  combine_pieces g169 g170 g171 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg170) (by exact @boundg171) (by decide) (by decide)

def g167p1 : Rule (edge g167) :=
  labelled_rule g167 g169 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg169) (by exact @boundg4) (by decide) (by decide)

def g173 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g174 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9)]

def g175 : Edges 9 := [(1,0), (5,0), (6,5), (6,7), (6,8)]

def g176 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g177 : Edges 3 := []

theorem boundg176 : Universal (edge g176) 8 :=
  LeafCertificates.relabel g176 g152 ([4, 5, 3, 1, 0, 2]).get true (by decide) (by decide) (by exact @boundg152) (by decide)

theorem boundg177 : Universal (edge g177) 3 :=
  LeafCertificates.relabel g177 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg175 : Universal (edge g175) 9 :=
  combine_pieces g175 g176 g177 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg176) (by exact @boundg177) (by decide) (by decide)

def g174p2 : Rule (edge g174) :=
  labelled_rule g174 g175 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg175) (by exact @boundg4) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 18 :=
  by_window ([g174p2] : List (Rule (edge g174))).get 18 9 0 (by decide) (by decide)

theorem boundg173 : Universal (edge g173) 18 :=
  combine_pieces g173 g174 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg174) (by exact @boundg27) (by decide) (by decide)

def g167p0 : Rule (edge g167) :=
  labelled_rule g167 g4 g173 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg173) (by decide) (by decide)

theorem targetg167at30 : Universal (edge g167) 30 :=
  ScoreSeed.by_scores ([g167p1, g167p0] : List (Rule (edge g167))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g167) (E:=edge g168) (by decide) targetg167at30mid (by decide))

theorem fixed74s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g31) 11 1 false) 30 :=
  SingleCatalog.placed _ g167 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg167at30) (by decide)

def cell74s0 : ShortWindow.Cell := ⟨74,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g30) 12 true (edge ForkSavingsGroup4.g31) 11
    ForkSavingsGroup4.site074Labels ForkSavingsGroup4.site074Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed74s0)⟩

def g178 : Edges 17 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g179 : Edges 17 := [(1,0), (1,2), (1,7), (2,3), (4,3), (5,3), (6,3), (7,8), (9,8), (10,8), (11,0), (11,12), (12,14), (13,12), (14,15), (14,16)]

def targetg178at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg178at30mid : PortOrder.Middle (edge g179) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g179) targetg178at30grade 30 12 16 {14}
    [(12,14,false,0), (11,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,false,0), (10,8,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g179) (edge g2) targetg178at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g180 : Edges 16 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g181 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg181 : Universal (edge g181) 8 :=
  LeafCertificates.relabel g181 g170 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg170) (by decide)

theorem boundg180 : Universal (edge g180) 17 :=
  combine_pieces g180 g181 g171 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg181) (by exact @boundg171) (by decide) (by decide)

def g178p1 : Rule (edge g178) :=
  labelled_rule g178 g180 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg180) (by exact @boundg4) (by decide) (by decide)

def g182 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g183 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9)]

def g183p2 : Rule (edge g183) :=
  labelled_rule g183 g4 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg175) (by decide) (by decide)

def g184 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg184 : Universal (edge g184) 6 :=
  LeafCertificates.relabel g184 g7 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

def g183p1 : Rule (edge g183) :=
  labelled_rule g183 g184 g124 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 7 (by exact @boundg184) (by exact @boundg124) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 15 :=
  by_window ([g183p2, g183p1] : List (Rule (edge g183))).get 15 0 7 (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 18 :=
  combine_pieces g182 g183 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    15 8 (by exact @boundg183) (by exact @boundg27) (by decide) (by decide)

def g178p0 : Rule (edge g178) :=
  labelled_rule g178 g4 g182 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg182) (by decide) (by decide)

theorem targetg178at30 : Universal (edge g178) 30 :=
  ScoreSeed.by_scores ([g178p1, g178p0] : List (Rule (edge g178))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g178) (E:=edge g179) (by decide) targetg178at30mid (by decide))

theorem fixed75s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g39) 11 1 false) 30 :=
  SingleCatalog.placed _ g178 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg178at30) (by decide)

def cell75s0 : ShortWindow.Cell := ⟨75,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g38) 12 true (edge ForkSavingsGroup4.g39) 11
    ForkSavingsGroup4.site075Labels ForkSavingsGroup4.site075Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed75s0)⟩

def g185 : Edges 17 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg185at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg185at30mid : PortOrder.Middle (edge g185) 30 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g185) targetg185at30grade 30 13 15 {12}
    [(11,12,true,0), (14,12,false,0), (0,11,false,0), (15,14,false,0), (16,14,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g185) (edge g2) targetg185at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g186 : Edges 16 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g187 : Edges 11 := [(0,5), (2,1), (3,2), (4,2), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg187 : Universal (edge g187) 12 :=
  combine_pieces g187 g172 g46 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 5 (by exact @boundg172) (by exact @boundg46) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 17 :=
  combine_pieces g186 g181 g187 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg181) (by exact @boundg187) (by decide) (by decide)

def g185p1 : Rule (edge g185) :=
  labelled_rule g185 g186 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg186) (by exact @boundg4) (by decide) (by decide)

def g188 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g189 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

def g190 : Edges 9 := [(1,0), (5,0), (6,5), (7,6), (8,6)]

def g191 : Edges 6 := [(1,0), (2,0), (3,2), (4,3), (5,3)]

def g192 : Edges 5 := [(1,0), (2,0), (3,2), (4,3)]

theorem boundg192 : Universal (edge g192) 5 :=
  PortSmall.certified g192 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 4, 3, 2]).get, ([4, 0, 3, 2, 1]).get, ([0, 4, 3, 2, 1]).get, ([3, 2, 0, 4, 1]).get] (by decide) (by decide) (by decide)

def g191p4 : Rule (edge g191) :=
  labelled_rule g191 g4 g192 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg192) (by decide) (by decide)

def g191p3 : Rule (edge g191) :=
  labelled_rule g191 g16 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg16) (by exact @boundg13) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 8 :=
  by_window ([g191p4, g191p3] : List (Rule (edge g191))).get 8 0 4 (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 9 :=
  combine_pieces g190 g191 g177 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg191) (by exact @boundg177) (by decide) (by decide)

def g189p2 : Rule (edge g189) :=
  labelled_rule g189 g4 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg190) (by decide) (by decide)

def g193 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg193 : Universal (edge g193) 6 :=
  LeafCertificates.relabel g193 g10 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

def g189p1 : Rule (edge g189) :=
  labelled_rule g189 g184 g193 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 6 (by exact @boundg184) (by exact @boundg193) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 15 :=
  by_window ([g189p2, g189p1] : List (Rule (edge g189))).get 15 0 6 (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 18 :=
  combine_pieces g188 g189 g27 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    15 8 (by exact @boundg189) (by exact @boundg27) (by decide) (by decide)

def g185p0 : Rule (edge g185) :=
  labelled_rule g185 g4 g188 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg188) (by decide) (by decide)

def g194 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,3), (5,3), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g195 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg195 : Universal (edge g195) 12 :=
  combine_pieces g195 g27 g193 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg27) (by exact @boundg193) (by decide) (by decide)

def g194p0 : Rule (edge g194) :=
  labelled_rule g194 g4 g195 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg195) (by decide) (by decide)

def g196 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,3), (5,3)]

def g197 : Edges 7 := [(0,1), (0,6), (2,1), (3,2), (4,3), (5,3)]

def g198 : Edges 6 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg198 : Universal (edge g198) 6 :=
  LeafCertificates.relabel g198 g61 ([2, 1, 3, 4, 5, 0]).get false (by decide) (by decide) (by exact @boundg61) (by decide)

def g197p0 : Rule (edge g197) :=
  labelled_rule g197 g4 g198 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg198) (by decide) (by decide)

def g199 : Edges 4 := [(0,1), (0,3), (2,1)]

theorem boundg199 : Universal (edge g199) 4 :=
  LeafCertificates.relabel g199 g129 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg129) (by decide)

def g197p3 : Rule (edge g197) :=
  labelled_rule g197 g16 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg16) (by exact @boundg199) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 8 :=
  by_window ([g197p0, g197p3] : List (Rule (edge g197))).get 8 0 4 (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 8 :=
  combine_pieces g196 g197 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @boundg197) (by exact @boundg2) (by decide) (by decide)

def g194p7 : Rule (edge g194) :=
  labelled_rule g194 g13 g196 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg196) (by decide) (by decide)

theorem boundg194 : Universal (edge g194) 16 :=
  by_window ([g194p0, g194p7] : List (Rule (edge g194))).get 16 0 8 (by decide) (by decide)

def g185p2 : Rule (edge g185) :=
  labelled_rule g185 g184 g194 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    6 16 (by exact @boundg184) (by exact @boundg194) (by decide) (by decide)

theorem targetg185at30 : Universal (edge g185) 30 :=
  ScoreSeed.by_scores ([g185p1, g185p0, g185p2] : List (Rule (edge g185))).get 30 13 15 (by decide) targetg185at30mid

theorem fixed76s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g47) 11 1 false) 30 :=
  SingleCatalog.placed _ g185 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg185at30) (by decide)

def cell76s0 : ShortWindow.Cell := ⟨76,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g46) 12 true (edge ForkSavingsGroup4.g47) 11
    ForkSavingsGroup4.site076Labels ForkSavingsGroup4.site076Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed76s0)⟩

def g200 : Edges 17 := [(0,1), (0,11), (2,1), (3,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8), (12,11), (12,13), (14,12), (14,15), (14,16)]

def targetg200at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg200at30mid : PortOrder.Middle (edge g200) 30 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g200) targetg200at30grade 30 13 15 {12}
    [(11,12,true,0), (14,12,false,0), (0,11,false,0), (15,14,true,0), (16,14,true,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g200) (edge g2) targetg200at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g201 : Edges 16 := [(0,10), (2,1), (2,3), (2,4), (2,5), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g202 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g203 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (6,5), (7,6), (8,6)]

def g204 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg204 : Universal (edge g204) 6 :=
  LeafCertificates.relabel g204 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g202p4 : Rule (edge g202) :=
  labelled_rule g202 g4 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg204) (by decide) (by decide)

def g205 : Edges 3 := [(0,1)]

theorem boundg205 : Universal (edge g205) 3 :=
  LeafCertificates.relabel g205 g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

def g202p2 : Rule (edge g202) :=
  labelled_rule g202 g9 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg9) (by exact @boundg205) (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 10 :=
  by_window ([g202p4, g202p2] : List (Rule (edge g202))).get 10 0 3 (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 10 :=
  LeafCertificates.relabel g203 PortBatch.g865 ([5, 4, 6, 7, 8, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg865) (by decide)

theorem boundg201 : Universal (edge g201) 17 :=
  combine_pieces g201 g202 g203 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg202) (by exact @boundg203) (by decide) (by decide)

def g200p1 : Rule (edge g200) :=
  labelled_rule g200 g201 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg201) (by exact @boundg4) (by decide) (by decide)

def g206 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g207 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg207 : Universal (edge g207) 8 :=
  LeafCertificates.relabel g207 g86 ([4, 3, 5, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg86) (by decide)

theorem boundg206 : Universal (edge g206) 18 :=
  combine_pieces g206 g189 g207 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    15 8 (by exact @boundg189) (by exact @boundg207) (by decide) (by decide)

def g200p0 : Rule (edge g200) :=
  labelled_rule g200 g4 g206 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg206) (by decide) (by decide)

def g208 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,3), (5,3), (7,6), (7,8), (9,7), (9,10), (9,11)]

def g209 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

theorem boundg209 : Universal (edge g209) 12 :=
  combine_pieces g209 g207 g193 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg207) (by exact @boundg193) (by decide) (by decide)

def g208p0 : Rule (edge g208) :=
  labelled_rule g208 g4 g209 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg209) (by decide) (by decide)

def g208p7 : Rule (edge g208) :=
  labelled_rule g208 g9 g196 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg9) (by exact @boundg196) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 16 :=
  by_window ([g208p0, g208p7] : List (Rule (edge g208))).get 16 0 8 (by decide) (by decide)

def g200p2 : Rule (edge g200) :=
  labelled_rule g200 g184 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    6 16 (by exact @boundg184) (by exact @boundg208) (by decide) (by decide)

theorem targetg200at30 : Universal (edge g200) 30 :=
  ScoreSeed.by_scores ([g200p1, g200p0, g200p2] : List (Rule (edge g200))).get 30 13 15 (by decide) targetg200at30mid

theorem fixed76s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g47) 11 1 true) 30 :=
  SingleCatalog.placed _ g200 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg200at30) (by decide)

def cell76s1 : ShortWindow.Cell := ⟨76,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g46) 12 true (edge ForkSavingsGroup4.g47) 11
    ForkSavingsGroup4.site076Labels ForkSavingsGroup4.site076Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed76s1)⟩

def g210 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g211 : Edges 4 := []

def g212 : Edges 12 := [(0,1), (0,4), (0,5), (0,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg211 : Universal (edge g211) 4 :=
  LeafCertificates.relabel g211 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g213 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g213p0 : Rule (edge g213) :=
  labelled_rule g213 g10 g211 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg10) (by exact @boundg211) (by decide) (by decide)

def g214 : Edges 6 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg214 : Universal (edge g214) 8 :=
  LeafCertificates.relabel g214 PortBatch.g618 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

def g213p5 : Rule (edge g213) :=
  labelled_rule g213 g13 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg13) (by exact @boundg214) (by decide) (by decide)

def g215 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,6)]

theorem boundg215 : Universal (edge g215) 10 :=
  LeafCertificates.relabel g215 PendantCorners09.g54 ([2, 3, 4, 5, 6, 0, 1]).get true (by decide) (by decide) (by exact @PendantCorners09.boundg54) (by decide)

def g213p7 : Rule (edge g213) :=
  labelled_rule g213 g16 g215 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg16) (by exact @boundg215) (by decide) (by decide)

theorem boundg213 : Universal (edge g213) 14 :=
  by_window ([g213p0, g213p5, g213p7] : List (Rule (edge g213))).get 14 2 4 (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 14 :=
  combine_pieces g212 g213 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg213) (by exact @boundg16) (by decide) (by decide)

def g210p2 : Rule (edge g210) :=
  labelled_rule g210 g211 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 14 (by exact @boundg211) (by exact @boundg212) (by decide) (by decide)

def g216 : Edges 14 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13)]

def g217 : Edges 9 := [(0,1), (0,4), (0,5), (0,6), (7,0), (7,8)]

theorem boundg217 : Universal (edge g217) 10 :=
  combine_pieces g217 g215 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg215) (by exact @boundg16) (by decide) (by decide)

def g216p2 : Rule (edge g216) :=
  labelled_rule g216 g211 g217 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 10 (by exact @boundg211) (by exact @boundg217) (by decide) (by decide)

def g218 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2)]

def g219 : Edges 12 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2)]

def g220 : Edges 7 := [(0,1), (0,4), (0,5), (0,6)]

theorem boundg220 : Universal (edge g220) 8 :=
  LeafCertificates.relabel g220 PortBatch.g802 ([0, 1, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

def g219p2 : Rule (edge g219) :=
  labelled_rule g219 g211 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg211) (by exact @boundg220) (by decide) (by decide)

def g221 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,1)]

def g222 : Edges 8 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,1)]

theorem boundg222 : Universal (edge g222) 13 :=
  LeafCertificates.relabel g222 PendantCases.g770 ([0, 1, 6, 7, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg770) (by decide)

theorem boundg221 : Universal (edge g221) 13 :=
  combine_pieces g221 g222 g177 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg222) (by exact @boundg177) (by decide) (by decide)

def g219p0 : Rule (edge g219) :=
  labelled_rule g219 g4 g221 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg221) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 17 :=
  by_window ([g219p2, g219p0] : List (Rule (edge g219))).get 17 0 8 (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 17 :=
  combine_pieces g218 g219 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    17 1 (by exact @boundg219) (by exact @boundg2) (by decide) (by decide)

def g216p12 : Rule (edge g216) :=
  labelled_rule g216 g4 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 17 (by exact @boundg4) (by exact @boundg218) (by decide) (by decide)

def g216p0 : Rule (edge g216) :=
  labelled_rule g216 g112 g221 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg112) (by exact @boundg221) (by decide) (by decide)

theorem boundg216 : Universal (edge g216) 20 :=
  by_window ([g216p2, g216p12, g216p0] : List (Rule (edge g216))).get 20 0 10 (by decide) (by decide)

def g210p14 : Rule (edge g210) :=
  labelled_rule g210 g16 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg16) (by exact @boundg216) (by decide) (by decide)

def g210p0 : Rule (edge g210) :=
  labelled_rule g210 g10 g221 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg10) (by exact @boundg221) (by decide) (by decide)

theorem targetg210at30 : Universal (edge g210) 30 :=
  by_window ([g210p2, g210p14, g210p0] : List (Rule (edge g210))).get 30 2 13 (by decide) (by decide)

theorem fixed77s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g56) 0 1 false) 30 :=
  SingleCatalog.placed _ g210 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg210at30) (by decide)

def cell77s0 : ShortWindow.Cell := ⟨77,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g55) 9 true (edge ForkSavingsGroup4.g56) 0
    ForkSavingsGroup4.site077Labels ForkSavingsGroup4.site077Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed77s0)⟩

def g223 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g224 : Edges 12 := [(0,1), (0,4), (0,5), (0,6), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g225 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g225p0 : Rule (edge g225) :=
  labelled_rule g225 g34 g211 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg34) (by exact @boundg211) (by decide) (by decide)

def g225p5 : Rule (edge g225) :=
  labelled_rule g225 g9 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg9) (by exact @boundg214) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 15 :=
  by_window ([g225p0, g225p5] : List (Rule (edge g225))).get 15 4 4 (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 15 :=
  combine_pieces g224 g225 g16 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 2 (by exact @boundg225) (by exact @boundg16) (by decide) (by decide)

def g223p2 : Rule (edge g223) :=
  labelled_rule g223 g211 g224 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 15 (by exact @boundg211) (by exact @boundg224) (by decide) (by decide)

def g226 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13)]

theorem boundg226 : Universal (edge g226) 20 :=
  combine_pieces g226 g216 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg216) (by exact @boundg16) (by decide) (by decide)

def g223p14 : Rule (edge g223) :=
  labelled_rule g223 g4 g226 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg226) (by decide) (by decide)

theorem targetg223at30 : Universal (edge g223) 30 :=
  by_window ([g223p2, g223p14] : List (Rule (edge g223))).get 30 0 15 (by decide) (by decide)

theorem fixed77s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g56) 0 1 true) 30 :=
  SingleCatalog.placed _ g223 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg223at30) (by decide)

def cell77s1 : ShortWindow.Cell := ⟨77,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g55) 9 true (edge ForkSavingsGroup4.g56) 0
    ForkSavingsGroup4.site077Labels ForkSavingsGroup4.site077Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed77s1)⟩

def g227 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g228 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g229 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg229 : Universal (edge g229) 13 :=
  LeafCertificates.relabel g229 PendantCases.g761 ([0, 1, 7, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg761) (by decide)

theorem boundg228 : Universal (edge g228) 13 :=
  combine_pieces g228 g229 g177 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg229) (by exact @boundg177) (by decide) (by decide)

def g227p0 : Rule (edge g227) :=
  labelled_rule g227 g10 g228 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg10) (by exact @boundg228) (by decide) (by decide)

def g230 : Edges 14 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13)]

def g230p0 : Rule (edge g230) :=
  labelled_rule g230 g112 g228 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg112) (by exact @boundg228) (by decide) (by decide)

def g231 : Edges 5 := []

def g232 : Edges 8 := [(0,1), (0,3), (0,4), (0,5), (6,0), (6,7)]

theorem boundg231 : Universal (edge g231) 5 :=
  LeafCertificates.relabel g231 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

theorem boundg232 : Universal (edge g232) 10 :=
  combine_pieces g232 g215 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg215) (by exact @boundg2) (by decide) (by decide)

def g230p2 : Rule (edge g230) :=
  labelled_rule g230 g231 g232 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 10 (by exact @boundg231) (by exact @boundg232) (by decide) (by decide)

def g233 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g234 : Edges 12 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g234p0 : Rule (edge g234) :=
  labelled_rule g234 g4 g228 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg228) (by decide) (by decide)

def g235 : Edges 6 := [(0,1), (0,3), (0,4), (0,5)]

theorem boundg235 : Universal (edge g235) 8 :=
  LeafCertificates.relabel g235 g214 ([0, 1, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg214) (by decide)

def g234p2 : Rule (edge g234) :=
  labelled_rule g234 g231 g235 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @boundg231) (by exact @boundg235) (by decide) (by decide)

theorem boundg234 : Universal (edge g234) 18 :=
  by_window ([g234p0, g234p2] : List (Rule (edge g234))).get 18 0 8 (by decide) (by decide)

theorem boundg233 : Universal (edge g233) 18 :=
  combine_pieces g233 g234 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @boundg234) (by exact @boundg2) (by decide) (by decide)

def g230p12 : Rule (edge g230) :=
  labelled_rule g230 g4 g233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg233) (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 20 :=
  by_window ([g230p0, g230p2, g230p12] : List (Rule (edge g230))).get 20 0 10 (by decide) (by decide)

def g227p14 : Rule (edge g227) :=
  labelled_rule g227 g16 g230 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg16) (by exact @boundg230) (by decide) (by decide)

theorem targetg227at30 : Universal (edge g227) 30 :=
  by_window ([g227p0, g227p14] : List (Rule (edge g227))).get 30 2 13 (by decide) (by decide)

theorem fixed78s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g65) 0 1 false) 30 :=
  SingleCatalog.placed _ g227 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg227at30) (by decide)

def cell78s0 : ShortWindow.Cell := ⟨78,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g64) 9 true (edge ForkSavingsGroup4.g65) 0
    ForkSavingsGroup4.site078Labels ForkSavingsGroup4.site078Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed78s0)⟩

def g236 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g236p0 : Rule (edge g236) :=
  labelled_rule g236 g34 g228 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg34) (by exact @boundg228) (by decide) (by decide)

def g237 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13)]

theorem boundg237 : Universal (edge g237) 20 :=
  combine_pieces g237 g230 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg230) (by exact @boundg16) (by decide) (by decide)

def g236p14 : Rule (edge g236) :=
  labelled_rule g236 g4 g237 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg237) (by decide) (by decide)

theorem targetg236at30 : Universal (edge g236) 30 :=
  by_window ([g236p0, g236p14] : List (Rule (edge g236))).get 30 0 13 (by decide) (by decide)

theorem fixed78s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g65) 0 1 true) 30 :=
  SingleCatalog.placed _ g236 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg236at30) (by decide)

def cell78s1 : ShortWindow.Cell := ⟨78,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g64) 9 true (edge ForkSavingsGroup4.g65) 0
    ForkSavingsGroup4.site078Labels ForkSavingsGroup4.site078Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed78s1)⟩

def g238 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g239 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g240 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

theorem boundg240 : Universal (edge g240) 13 :=
  LeafCertificates.relabel g240 PendantCases.g663 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg663) (by decide)

theorem boundg239 : Universal (edge g239) 13 :=
  combine_pieces g239 g240 g177 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @boundg240) (by exact @boundg177) (by decide) (by decide)

def g238p0 : Rule (edge g238) :=
  labelled_rule g238 g10 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 13 (by exact @boundg10) (by exact @boundg239) (by decide) (by decide)

def g241 : Edges 14 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13)]

def g241p0 : Rule (edge g241) :=
  labelled_rule g241 g112 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @boundg112) (by exact @boundg239) (by decide) (by decide)

def g242 : Edges 6 := []

theorem boundg242 : Universal (edge g242) 6 :=
  LeafCertificates.relabel g242 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

def g241p2 : Rule (edge g241) :=
  labelled_rule g241 g242 g215 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @boundg242) (by exact @boundg215) (by decide) (by decide)

def g243 : Edges 13 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g244 : Edges 12 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2)]

def g244p0 : Rule (edge g244) :=
  labelled_rule g244 g4 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg239) (by decide) (by decide)

def g245 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg245 : Universal (edge g245) 8 :=
  LeafCertificates.relabel g245 g181 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg181) (by decide)

def g244p2 : Rule (edge g244) :=
  labelled_rule g244 g242 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 8 (by exact @boundg242) (by exact @boundg245) (by decide) (by decide)

theorem boundg244 : Universal (edge g244) 19 :=
  by_window ([g244p0, g244p2] : List (Rule (edge g244))).get 19 0 8 (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 19 :=
  combine_pieces g243 g244 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    19 1 (by exact @boundg244) (by exact @boundg2) (by decide) (by decide)

def g241p12 : Rule (edge g241) :=
  labelled_rule g241 g4 g243 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 19 (by exact @boundg4) (by exact @boundg243) (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 21 :=
  by_window ([g241p0, g241p2, g241p12] : List (Rule (edge g241))).get 21 0 10 (by decide) (by decide)

def g238p14 : Rule (edge g238) :=
  labelled_rule g238 g16 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 21 (by exact @boundg16) (by exact @boundg241) (by decide) (by decide)

theorem targetg238at30 : Universal (edge g238) 30 :=
  by_window ([g238p0, g238p14] : List (Rule (edge g238))).get 30 2 13 (by decide) (by decide)

theorem fixed79s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g74) 0 1 false) 30 :=
  SingleCatalog.placed _ g238 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg238at30) (by decide)

def cell79s0 : ShortWindow.Cell := ⟨79,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g73) 9 true (edge ForkSavingsGroup4.g74) 0
    ForkSavingsGroup4.site079Labels ForkSavingsGroup4.site079Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed79s0)⟩

def g246 : Edges 17 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g246p0 : Rule (edge g246) :=
  labelled_rule g246 g34 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @boundg34) (by exact @boundg239) (by decide) (by decide)

def g247 : Edges 16 := [(0,1), (0,9), (0,10), (0,11), (2,1), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (12,0), (12,13)]

theorem boundg247 : Universal (edge g247) 21 :=
  combine_pieces g247 g241 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    21 2 (by exact @boundg241) (by exact @boundg16) (by decide) (by decide)

def g246p14 : Rule (edge g246) :=
  labelled_rule g246 g4 g247 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 21 (by exact @boundg4) (by exact @boundg247) (by decide) (by decide)

theorem targetg246at30 : Universal (edge g246) 30 :=
  by_window ([g246p0, g246p14] : List (Rule (edge g246))).get 30 0 13 (by decide) (by decide)

theorem fixed79s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup4.g74) 0 1 true) 30 :=
  SingleCatalog.placed _ g246 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg246at30) (by decide)

def cell79s1 : ShortWindow.Cell := ⟨79,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup4.g73) 9 true (edge ForkSavingsGroup4.g74) 0
    ForkSavingsGroup4.site079Labels ForkSavingsGroup4.site079Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed79s1)⟩

def cells : List ShortWindow.Cell := [cell62s0, cell63s1, cell64s0, cell65s0, cell65s1, cell68s0, cell69s0, cell70s0, cell71s0, cell72s0, cell73s1, cell74s0, cell75s0, cell76s0, cell76s1, cell77s0, cell77s1, cell78s0, cell78s1, cell79s0, cell79s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group3
