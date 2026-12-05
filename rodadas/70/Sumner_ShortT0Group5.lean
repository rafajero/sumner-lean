import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group5
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (13,12), (14,13), (15,13)]

def g1 : Edges 16 := [(1,0), (1,2), (1,12), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (8,9), (8,10), (8,11), (12,13), (13,14), (13,15)]

def targetg0at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg0at28mid : PortOrder.Middle (edge g1) 28 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) targetg0at28grade 28 11 15 {8}
    [(7,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (12,1,true,0), (3,2,false,0), (13,12,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (14,13,true,0), (15,13,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) targetg0at28grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 15 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (12,11), (13,12), (14,12)]

def g4 : Edges 0 := []

def g5 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g6 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g84 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g7 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g8 : Edges 4 := [(1,0), (2,1), (3,1)]

def g9 : Edges 3 := []

def g10 : Edges 2 := [(0,1)]

theorem boundg9 : Universal (edge g9) 3 :=
  LeafCertificates.relabel g9 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg10 : Universal (edge g10) 2 :=
  LeafCertificates.relabel g10 PortPilot.g5 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g9 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 5 := [(0,1), (2,1), (3,2), (4,2)]

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg11 : Universal (edge g11) 5 :=
  LeafCertificates.relabel g11 PortBatch.g358 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g7p3 : Rule (edge g7) :=
  labelled_rule g7 g4 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 8 :=
  by_window ([g7p2, g7p3] : List (Rule (edge g7))).get 8 0 2 (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 5 :=
  LeafCertificates.relabel g8 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg6 : Universal (edge g6) 11 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 5 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  combine_pieces g3 g5 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g12 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,0), (12,11), (13,12), (14,12)]

def g13 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,7), (9,7)]

def g14 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

def g15 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (7,8), (7,9)]

noncomputable def middle0grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 8, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g15) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g15) middle0grade 17 7 8 {7}
    [(6,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g15) (edge g2) middle0grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g16 : Edges 9 := [(1,0), (5,0), (6,5), (7,6), (8,6)]

def g17 : Edges 6 := [(1,0), (2,0), (3,2), (4,3), (5,3)]

def g18 : Edges 5 := [(1,0), (2,0), (3,2), (4,3)]

theorem boundg18 : Universal (edge g18) 5 :=
  PortSmall.certified g18 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 4, 3, 2]).get, ([4, 0, 3, 2, 1]).get, ([0, 4, 3, 2, 1]).get, ([3, 2, 0, 4, 1]).get] (by decide) (by decide) (by decide)

def g17p4 : Rule (edge g17) :=
  labelled_rule g17 g4 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 2 := []

def g20 : Edges 3 := [(1,0), (2,0)]

theorem boundg19 : Universal (edge g19) 2 :=
  LeafCertificates.relabel g19 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg20 : Universal (edge g20) 4 :=
  LeafCertificates.relabel g20 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g17p3 : Rule (edge g17) :=
  labelled_rule g17 g19 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg19) (by exact @boundg20) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 8 :=
  by_window ([g17p4, g17p3] : List (Rule (edge g17))).get 8 0 4 (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 9 :=
  combine_pieces g16 g17 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg17) (by exact @boundg9) (by decide) (by decide)

def g13p2 : Rule (edge g13) :=
  labelled_rule g13 g16 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg16) (by exact @boundg4) (by decide) (by decide)

def g21 : Edges 9 := [(2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

def g22 : Edges 4 := [(1,0), (2,0), (3,0)]

def g23 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 PortPilot.g40 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg23 : Universal (edge g23) 6 :=
  LeafCertificates.relabel g23 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  combine_pieces g21 g22 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g4 g21 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 17 :=
  ScoreSeed.by_scores ([g13p2, g13p1] : List (Rule (edge g13))).get 17 8 9 (by decide) (PortOrder.turn_middle (D:=edge g13) (E:=edge g15) (by decide) middle0 (by decide))

theorem boundg14 : Universal (edge g14) 7 :=
  LeafCertificates.relabel g14 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg12 : Universal (edge g12) 17 :=
  combine_pieces g12 g13 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 7 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g4 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg12) (by decide) (by decide)

theorem targetg0at28 : Universal (edge g0) 28 :=
  ScoreSeed.by_scores ([g0p1, g0p0] : List (Rule (edge g0))).get 28 12 16 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) targetg0at28mid (by decide))

theorem fixed100s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g49) 1 0 false) 28 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg0at28) (by decide)

def cell100s0 : ShortWindow.Cell := ⟨100,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 7 true (edge ForkSavingsGroup5.g49) 1
    ForkSavingsGroup5.site100Labels ForkSavingsGroup5.site100Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed100s0)⟩

def g24 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (13,12), (14,13), (15,13)]

def g25 : Edges 16 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (12,13), (13,14), (13,15)]

def targetg24at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg24at28mid : PortOrder.Middle (edge g25) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g25) targetg24at28grade 28 12 16 {7}
    [(1,7,false,0), (8,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g25) (edge g2) targetg24at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g26 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (12,11), (13,12), (14,12)]

def g27 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6)]

def g28 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9)]

noncomputable def middle1grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g28) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g28) middle1grade 16 6 8 {6}
    [(0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g28) (edge g2) middle1grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g29 : Edges 9 := [(1,0), (5,0), (6,5), (7,5), (8,5)]

def g30 : Edges 6 := [(1,0), (2,0), (3,2), (4,2), (5,2)]

theorem boundg30 : Universal (edge g30) 8 :=
  LeafCertificates.relabel g30 g7 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg29 : Universal (edge g29) 9 :=
  combine_pieces g29 g30 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg30) (by exact @boundg9) (by decide) (by decide)

def g27p2 : Rule (edge g27) :=
  labelled_rule g27 g29 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg29) (by exact @boundg4) (by decide) (by decide)

def g31 : Edges 9 := [(2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg31 : Universal (edge g31) 11 :=
  combine_pieces g31 g14 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg14) (by exact @boundg22) (by decide) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g4 g31 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg31) (by decide) (by decide)

def g32 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg32 : Universal (edge g32) 10 :=
  LeafCertificates.relabel g32 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

def g27p6 : Rule (edge g27) :=
  labelled_rule g27 g9 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @boundg9) (by exact @boundg32) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 16 :=
  ScoreSeed.by_scores ([g27p2, g27p1, g27p6] : List (Rule (edge g27))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g27) (E:=edge g28) (by decide) middle1 (by decide))

theorem boundg26 : Universal (edge g26) 16 :=
  combine_pieces g26 g27 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @boundg27) (by exact @boundg23) (by decide) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g4 g26 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg4) (by exact @boundg26) (by decide) (by decide)

def g33 : Edges 15 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (12,11), (13,12), (14,12)]

def g34 : Edges 10 := [(0,5), (2,1), (3,1), (4,1), (6,5), (7,6), (8,7), (9,7)]

def g35 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

theorem boundg35 : Universal (edge g35) 8 :=
  LeafCertificates.relabel g35 g17 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg34 : Universal (edge g34) 12 :=
  combine_pieces g34 g35 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg35) (by exact @boundg22) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 17 :=
  combine_pieces g33 g5 g34 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg5) (by exact @boundg34) (by decide) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g33 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg33) (by exact @boundg4) (by decide) (by decide)

theorem targetg24at28 : Universal (edge g24) 28 :=
  ScoreSeed.by_scores ([g24p0, g24p1] : List (Rule (edge g24))).get 28 11 15 (by decide) (PortOrder.turn_middle (D:=edge g24) (E:=edge g25) (by decide) targetg24at28mid (by decide))

theorem fixed101s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g51) 11 0 false) 28 :=
  SingleCatalog.placed _ g24 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg24at28) (by decide)

def cell101s0 : ShortWindow.Cell := ⟨101,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 12 true (edge ForkSavingsGroup5.g51) 11
    ForkSavingsGroup5.site101Labels ForkSavingsGroup5.site101Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed101s0)⟩

def g36 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (13,12), (14,13), (15,13)]

def g37 : Edges 16 := [(1,0), (1,12), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,0), (9,8), (9,10), (9,11), (12,13), (13,14), (13,15)]

def targetg36at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0]).get

theorem targetg36at28mid : PortOrder.Middle (edge g37) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g37) targetg36at28grade 28 12 16 {13}
    [(12,13,false,0), (1,12,false,0), (0,1,true,0), (3,0,false,0), (8,0,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,true,0), (11,9,true,0), (2,1,false,0), (14,13,true,0), (15,13,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g37) (edge g2) targetg36at28grade {13} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g38 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (12,11), (13,12), (14,12)]

def g39 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g40 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,7)]

theorem boundg39 : Universal (edge g39) 8 :=
  LeafCertificates.relabel g39 g5 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

def g41 : Edges 4 := [(0,1), (2,1), (3,1)]

def g42 : Edges 6 := [(0,1), (2,0), (3,2), (4,3), (5,3)]

theorem boundg41 : Universal (edge g41) 6 :=
  LeafCertificates.relabel g41 g22 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg22) (by decide)

theorem boundg42 : Universal (edge g42) 7 :=
  LeafCertificates.relabel g42 PortBatch.g584 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

theorem boundg40 : Universal (edge g40) 11 :=
  combine_pieces g40 g41 g42 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 7 (by exact @boundg41) (by exact @boundg42) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 16 :=
  combine_pieces g38 g39 g40 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g4 g38 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg4) (by exact @boundg38) (by decide) (by decide)

def g43 : Edges 15 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (12,11), (13,12), (14,12)]

def g44 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (8,7), (9,8), (10,8)]

def g45 : Edges 4 := [(0,1), (0,2), (0,3)]

noncomputable def middle2grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g44) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g44) middle2grade 17 8 8 {1}
    [(0,1,false,0), (7,1,false,0), (3,0,true,0), (8,7,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (10,8,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g44) (edge g2) middle2grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g46 : Edges 10 := [(0,1), (0,3), (1,2), (6,1), (7,6), (8,7), (9,7)]

def g47 : Edges 8 := [(0,1), (0,3), (1,2), (4,1), (5,4), (6,5), (7,5)]

def g48 : Edges 7 := [(0,1), (3,0), (4,3), (5,4), (6,4)]

theorem boundg48 : Universal (edge g48) 7 :=
  combine_pieces g48 g42 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g47p0 : Rule (edge g47) :=
  labelled_rule g47 g4 g48 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg48) (by decide) (by decide)

def g49 : Edges 5 := [(0,1), (0,3), (1,2), (4,1)]

theorem boundg49 : Universal (edge g49) 5 :=
  LeafCertificates.relabel g49 PortBatch.g314 ([1, 0, 4, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g47p5 : Rule (edge g47) :=
  labelled_rule g47 g19 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg19) (by exact @boundg49) (by decide) (by decide)

def g50 : Edges 4 := [(0,1), (0,3), (1,2)]

theorem boundg50 : Universal (edge g50) 4 :=
  LeafCertificates.relabel g50 PortPilot.g29 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g47p4 : Rule (edge g47) :=
  labelled_rule g47 g20 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg20) (by exact @boundg50) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 9 :=
  by_window ([g47p0, g47p5, g47p4] : List (Rule (edge g47))).get 9 0 4 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 10 :=
  combine_pieces g46 g47 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 2 (by exact @boundg47) (by exact @boundg19) (by decide) (by decide)

def g44p4 : Rule (edge g44) :=
  labelled_rule g44 g46 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg46) (by exact @boundg4) (by decide) (by decide)

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g4 g40 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg40) (by decide) (by decide)

def g51 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

def g52 : Edges 6 := [(0,1), (2,3), (4,3), (5,3)]

theorem boundg52 : Universal (edge g52) 6 :=
  LeafCertificates.relabel g52 PortPilot.g39 ([0, 5, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g4 g52 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg52) (by decide) (by decide)

def g53 : Edges 3 := [(0,1), (1,2)]

theorem boundg53 : Universal (edge g53) 3 :=
  LeafCertificates.relabel g53 PortPilot.g22 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g51p3 : Rule (edge g51) :=
  labelled_rule g51 g53 g20 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    3 4 (by exact @boundg53) (by exact @boundg20) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 9 :=
  by_window ([g51p0, g51p3] : List (Rule (edge g51))).get 9 0 4 (by decide) (by decide)

def g44p7 : Rule (edge g44) :=
  labelled_rule g44 g20 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg20) (by exact @boundg51) (by decide) (by decide)

def g54 : Edges 7 := [(0,1), (1,2), (3,1), (4,3), (5,4), (6,4)]

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g20 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg20) (by exact @boundg53) (by decide) (by decide)

def g55 : Edges 4 := [(0,1), (1,2), (3,1)]

theorem boundg55 : Universal (edge g55) 5 :=
  LeafCertificates.relabel g55 g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

def g54p4 : Rule (edge g54) :=
  labelled_rule g54 g19 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg19) (by exact @boundg55) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 9 :=
  by_window ([g54p3, g54p4] : List (Rule (edge g54))).get 9 2 3 (by decide) (by decide)

def g44p3 : Rule (edge g44) :=
  labelled_rule g44 g54 g20 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg54) (by exact @boundg20) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 17 :=
  ScoreSeed.by_scores ([g44p4, g44p0, g44p7, g44p3] : List (Rule (edge g44))).get 17 8 8 (by decide) middle2

theorem boundg45 : Universal (edge g45) 6 :=
  LeafCertificates.relabel g45 g41 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg41) (by decide)

theorem boundg43 : Universal (edge g43) 17 :=
  combine_pieces g43 g44 g45 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @boundg44) (by exact @boundg45) (by decide) (by decide)

def g36p3 : Rule (edge g36) :=
  labelled_rule g36 g43 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg43) (by exact @boundg4) (by decide) (by decide)

theorem targetg36at28 : Universal (edge g36) 28 :=
  ScoreSeed.by_scores ([g36p0, g36p3] : List (Rule (edge g36))).get 28 11 15 (by decide) (PortOrder.turn_middle (D:=edge g36) (E:=edge g37) (by decide) targetg36at28mid (by decide))

theorem fixed104s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g69) 1 0 false) 28 :=
  SingleCatalog.placed _ g36 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg36at28) (by decide)

def cell104s1 : ShortWindow.Cell := ⟨104,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g68) 2 false (edge ForkSavingsGroup5.g69) 1
    ForkSavingsGroup5.site104Labels ForkSavingsGroup5.site104Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed104s0)⟩

def g56 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (13,12), (14,13), (15,13)]

def targetg56at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg56at28mid : PortOrder.Middle (edge g56) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g56) targetg56at28grade 28 12 15 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (3,0,true,0), (12,1,false,0), (4,3,false,0), (13,12,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (14,13,false,0), (15,13,false,0), (2,1,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g56) (edge g2) targetg56at28grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g57 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (12,11), (13,12), (14,12)]

def g58 : Edges 10 := [(0,1), (2,3), (2,4), (2,5), (6,0), (7,6), (8,7), (9,7)]

theorem boundg58 : Universal (edge g58) 11 :=
  combine_pieces g58 g45 g42 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 7 (by exact @boundg45) (by exact @boundg42) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 16 :=
  combine_pieces g57 g39 g58 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg39) (by exact @boundg58) (by decide) (by decide)

def g56p0 : Rule (edge g56) :=
  labelled_rule g56 g4 g57 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg4) (by exact @boundg57) (by decide) (by decide)

def g59 : Edges 14 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (11,10), (12,11), (13,11)]

theorem boundg28 : Universal (edge g28) 16 :=
  LeafCertificates.relabel g28 g27 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg27) (by decide)

theorem boundg59 : Universal (edge g59) 16 :=
  combine_pieces g59 g28 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 5 (by exact @boundg28) (by exact @boundg8) (by decide) (by decide)

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g59 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg59) (by exact @boundg2) (by decide) (by decide)

def g60 : Edges 15 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,1), (12,11), (13,12), (14,12)]

def g61 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1), (8,7), (9,8), (10,8)]

noncomputable def middle3grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g61) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g61) middle3grade 17 8 8 {3}
    [(0,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,0,true,0), (7,1,false,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g61) (edge g2) middle3grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g4 g58 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg58) (by decide) (by decide)

def g62 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (6,5), (7,6), (8,6)]

theorem boundg62 : Universal (edge g62) 10 :=
  LeafCertificates.relabel g62 PortBatch.g361 ([6, 2, 3, 4, 5, 1, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g62 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg62) (by exact @boundg2) (by decide) (by decide)

def g63 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6)]

theorem boundg63 : Universal (edge g63) 9 :=
  LeafCertificates.relabel g63 PortBatch.g287 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

def g61p7 : Rule (edge g61) :=
  labelled_rule g61 g20 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg20) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 10 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,1), (7,6), (8,7), (9,7)]

def g65 : Edges 9 := [(1,2), (1,3), (1,4), (5,0), (6,5), (7,6), (8,6)]

theorem boundg65 : Universal (edge g65) 10 :=
  LeafCertificates.relabel g65 PortBatch.g341 ([2, 3, 4, 5, 6, 1, 0, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

def g64p0 : Rule (edge g64) :=
  labelled_rule g64 g4 g65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg65) (by decide) (by decide)

def g66 : Edges 6 := [(0,1), (0,2), (2,3), (2,4), (2,5)]

theorem boundg66 : Universal (edge g66) 8 :=
  LeafCertificates.relabel g66 g30 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg30) (by decide)

def g64p6 : Rule (edge g64) :=
  labelled_rule g64 g20 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg20) (by exact @boundg66) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 16 :=
  by_window ([g64p0, g64p6] : List (Rule (edge g64))).get 16 0 8 (by decide) (by decide)

def g61p2 : Rule (edge g61) :=
  labelled_rule g61 g64 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 0 (by exact @boundg64) (by exact @boundg4) (by decide) (by decide)

def g61p3 : Rule (edge g61) :=
  labelled_rule g61 g54 g9 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg54) (by exact @boundg9) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 17 :=
  ScoreSeed.by_scores ([g61p0, g61p1, g61p7, g61p2, g61p3] : List (Rule (edge g61))).get 17 8 8 (by decide) middle3

theorem boundg60 : Universal (edge g60) 17 :=
  combine_pieces g60 g61 g45 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @boundg61) (by exact @boundg45) (by decide) (by decide)

def g56p3 : Rule (edge g56) :=
  labelled_rule g56 g60 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg60) (by exact @boundg4) (by decide) (by decide)

theorem targetg56at28 : Universal (edge g56) 28 :=
  ScoreSeed.by_scores ([g56p0, g56p1, g56p3] : List (Rule (edge g56))).get 28 12 15 (by decide) targetg56at28mid

theorem fixed106s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g82) 1 0 false) 28 :=
  SingleCatalog.placed _ g56 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg56at28) (by decide)

def cell106s1 : ShortWindow.Cell := ⟨106,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 2 false (edge ForkSavingsGroup5.g82) 1
    ForkSavingsGroup5.site106Labels ForkSavingsGroup5.site106Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed106s0)⟩

def g67 : Edges 16 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (13,12), (13,14), (13,15)]

def targetg67at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg67at28mid : PortOrder.Middle (edge g67) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g67) targetg67at28grade 28 12 16 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (3,0,true,0), (12,1,false,0), (4,3,false,0), (13,12,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (14,13,true,0), (15,13,true,0), (10,8,true,0), (2,1,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g67) (edge g2) targetg67at28grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g68 : Edges 15 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (12,11), (12,13), (12,14)]

def g69 : Edges 10 := [(0,1), (2,3), (2,4), (2,5), (6,0), (7,6), (7,8), (7,9)]

def g70 : Edges 6 := [(0,1), (2,0), (3,2), (3,4), (3,5)]

def g71 : Edges 5 := [(0,1), (2,0), (3,2), (3,4)]

theorem boundg71 : Universal (edge g71) 5 :=
  LeafCertificates.relabel g71 g18 ([3, 4, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg18) (by decide)

def g70p4 : Rule (edge g70) :=
  labelled_rule g70 g71 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg71) (by exact @boundg4) (by decide) (by decide)

def g72 : Edges 3 := [(0,1), (0,2)]

theorem boundg72 : Universal (edge g72) 4 :=
  LeafCertificates.relabel g72 g20 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

def g70p2 : Rule (edge g70) :=
  labelled_rule g70 g72 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg72) (by exact @boundg10) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 8 :=
  by_window ([g70p4, g70p2] : List (Rule (edge g70))).get 8 4 0 (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 12 :=
  combine_pieces g69 g70 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg70) (by exact @boundg45) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 17 :=
  combine_pieces g68 g39 g69 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg39) (by exact @boundg69) (by decide) (by decide)

def g67p0 : Rule (edge g67) :=
  labelled_rule g67 g4 g68 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg68) (by decide) (by decide)

def g73 : Edges 14 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (11,10), (11,12), (11,13)]

def g74 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg74 : Universal (edge g74) 6 :=
  LeafCertificates.relabel g74 g45 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg45) (by decide)

theorem boundg73 : Universal (edge g73) 16 :=
  combine_pieces g73 g28 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 6 (by exact @boundg28) (by exact @boundg74) (by decide) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g73 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg73) (by exact @boundg2) (by decide) (by decide)

def g75 : Edges 15 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,1), (12,11), (12,13), (12,14)]

def g76 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1), (8,7), (8,9), (8,10)]

noncomputable def middle4grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g76) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g76) middle4grade 17 8 8 {3}
    [(0,3,false,0), (4,3,true,0), (5,3,true,0), (1,0,true,0), (7,1,false,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (6,3,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g76) (edge g2) middle4grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g77 : Edges 10 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1)]

def g78 : Edges 8 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1)]

theorem boundg78 : Universal (edge g78) 10 :=
  LeafCertificates.relabel g78 PortBatch.g375 ([1, 0, 7, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

theorem boundg77 : Universal (edge g77) 10 :=
  combine_pieces g77 g78 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg78) (by exact @boundg19) (by decide) (by decide)

def g76p8 : Rule (edge g76) :=
  labelled_rule g76 g4 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg4) (by exact @boundg77) (by decide) (by decide)

def g79 : Edges 9 := [(0,1), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8)]

theorem boundg79 : Universal (edge g79) 11 :=
  LeafCertificates.relabel g79 g31 ([0, 5, 6, 7, 8, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

def g76p1 : Rule (edge g76) :=
  labelled_rule g76 g79 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @boundg79) (by exact @boundg2) (by decide) (by decide)

def g80 : Edges 7 := [(0,1), (1,2), (3,1), (4,3), (4,5), (4,6)]

def g81 : Edges 5 := [(2,1), (2,3), (2,4)]

theorem boundg81 : Universal (edge g81) 6 :=
  LeafCertificates.relabel g81 PortBatch.g446 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

def g80p1 : Rule (edge g80) :=
  labelled_rule g80 g81 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 1 (by exact @boundg81) (by exact @boundg2) (by decide) (by decide)

def g80p3 : Rule (edge g80) :=
  labelled_rule g80 g72 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg72) (by exact @boundg53) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 9 :=
  by_window ([g80p1, g80p3] : List (Rule (edge g80))).get 9 4 1 (by decide) (by decide)

def g76p3 : Rule (edge g76) :=
  labelled_rule g76 g80 g9 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg80) (by exact @boundg9) (by decide) (by decide)

def g82 : Edges 10 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,1), (7,6), (7,8), (7,9)]

def g83 : Edges 9 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,1)]

def g84 : Edges 7 := [(0,1), (0,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg84 : Universal (edge g84) 10 :=
  LeafCertificates.relabel g84 PendantCases.g35 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

theorem boundg83 : Universal (edge g83) 10 :=
  combine_pieces g83 g84 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg84) (by exact @boundg19) (by decide) (by decide)

def g82p7 : Rule (edge g82) :=
  labelled_rule g82 g4 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg83) (by decide) (by decide)

def g82p6 : Rule (edge g82) :=
  labelled_rule g82 g72 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg72) (by exact @boundg66) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 16 :=
  by_window ([g82p7, g82p6] : List (Rule (edge g82))).get 16 0 8 (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g82 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 0 (by exact @boundg82) (by exact @boundg4) (by decide) (by decide)

def g76p7 : Rule (edge g76) :=
  labelled_rule g76 g72 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg72) (by exact @boundg63) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 17 :=
  ScoreSeed.by_scores ([g76p8, g76p1, g76p3, g76p2, g76p7] : List (Rule (edge g76))).get 17 8 8 (by decide) middle4

theorem boundg75 : Universal (edge g75) 17 :=
  combine_pieces g75 g76 g45 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @boundg76) (by exact @boundg45) (by decide) (by decide)

def g67p3 : Rule (edge g67) :=
  labelled_rule g67 g75 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg75) (by exact @boundg4) (by decide) (by decide)

theorem targetg67at28 : Universal (edge g67) 28 :=
  ScoreSeed.by_scores ([g67p0, g67p1, g67p3] : List (Rule (edge g67))).get 28 12 16 (by decide) targetg67at28mid

theorem fixed106s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g82) 1 0 true) 28 :=
  SingleCatalog.placed _ g67 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg67at28) (by decide)

def cell106s0 : ShortWindow.Cell := ⟨106,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 2 false (edge ForkSavingsGroup5.g82) 1
    ForkSavingsGroup5.site106Labels ForkSavingsGroup5.site106Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed106s1)⟩

def g85 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def targetg85at28grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg85at28mid : PortOrder.Middle (edge g85) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g85) targetg85at28grade 28 12 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g85) (edge g2) targetg85at28grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g86 : Edges 15 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (12,11), (13,12), (14,12)]

def g87 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (7,6), (8,7), (9,7)]

def g88 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg88 : Universal (edge g88) 8 :=
  LeafCertificates.relabel g88 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg87 : Universal (edge g87) 11 :=
  combine_pieces g87 g88 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 5 (by exact @boundg88) (by exact @boundg8) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 16 :=
  combine_pieces g86 g5 g87 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg5) (by exact @boundg87) (by decide) (by decide)

def g85p0 : Rule (edge g85) :=
  labelled_rule g85 g86 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg86) (by exact @boundg4) (by decide) (by decide)

def g89 : Edges 15 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (12,11), (13,12), (14,12)]

def g90 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (8,7), (9,8), (10,8)]

def g90p0 : Rule (edge g90) :=
  labelled_rule g90 g87 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg87) (by exact @boundg4) (by decide) (by decide)

def g91 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,4)]

def g92 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg92 : Universal (edge g92) 4 :=
  LeafCertificates.relabel g92 g50 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg50) (by decide)

def g91p4 : Rule (edge g91) :=
  labelled_rule g91 g19 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg19) (by exact @boundg92) (by decide) (by decide)

def g93 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (5,4)]

def g94 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg94 : Universal (edge g94) 4 :=
  LeafCertificates.relabel g94 PortPilot.g12 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g93p1 : Rule (edge g93) :=
  labelled_rule g93 g2 g94 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg94) (by decide) (by decide)

def g93p2 : Rule (edge g93) :=
  labelled_rule g93 g4 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

def g95 : Edges 2 := [(1,0)]

def g96 : Edges 3 := [(1,0), (2,1)]

theorem boundg95 : Universal (edge g95) 2 :=
  LeafCertificates.relabel g95 g10 ([1, 0]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg96 : Universal (edge g96) 3 :=
  LeafCertificates.relabel g96 g53 ([2, 1, 0]).get false (by decide) (by decide) (by exact @boundg53) (by decide)

def g93p3 : Rule (edge g93) :=
  labelled_rule g93 g95 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg95) (by exact @boundg96) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 6 :=
  by_window ([g93p1, g93p2, g93p3] : List (Rule (edge g93))).get 6 0 3 (by decide) (by decide)

def g91p5 : Rule (edge g91) :=
  labelled_rule g91 g4 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg93) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 8 :=
  by_window ([g91p4, g91p5] : List (Rule (edge g91))).get 8 0 4 (by decide) (by decide)

def g90p2 : Rule (edge g90) :=
  labelled_rule g90 g91 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg91) (by exact @boundg9) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 16 :=
  by_window ([g90p0, g90p2] : List (Rule (edge g90))).get 16 8 0 (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 17 :=
  combine_pieces g89 g90 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @boundg90) (by exact @boundg22) (by decide) (by decide)

def g85p7 : Rule (edge g85) :=
  labelled_rule g85 g4 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg89) (by decide) (by decide)

theorem targetg85at28 : Universal (edge g85) 28 :=
  ScoreSeed.by_scores ([g85p0, g85p7] : List (Rule (edge g85))).get 28 12 16 (by decide) targetg85at28mid

theorem fixed107s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g86) 0 0 false) 28 :=
  SingleCatalog.placed _ g85 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg85at28) (by decide)

def cell107s0 : ShortWindow.Cell := ⟨107,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 12 true (edge ForkSavingsGroup5.g86) 0
    ForkSavingsGroup5.site107Labels ForkSavingsGroup5.site107Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed107s0)⟩

def g97 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def targetg97at28grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg97at28mid : PortOrder.Middle (edge g97) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g97) targetg97at28grade 28 11 16 {2}
    [(1,2,false,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (3,2,true,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g97) (edge g2) targetg97at28grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g98 : Edges 15 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14)]

def g99 : Edges 10 := [(0,1), (1,2), (1,3), (1,4), (5,0), (7,6), (7,8), (7,9)]

theorem boundg99 : Universal (edge g99) 12 :=
  combine_pieces g99 g88 g74 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @boundg88) (by exact @boundg74) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 17 :=
  combine_pieces g98 g5 g99 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg5) (by exact @boundg99) (by decide) (by decide)

def g97p0 : Rule (edge g97) :=
  labelled_rule g97 g98 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg98) (by exact @boundg4) (by decide) (by decide)

def g100 : Edges 15 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (12,11), (12,13), (12,14)]

def g101 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (8,7), (8,9), (8,10)]

noncomputable def middle5grade : Fin 11 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g101) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g101) middle5grade 17 8 8 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (5,2,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g101) (edge g2) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g102 : Edges 10 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0)]

def g103 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0)]

theorem boundg103 : Universal (edge g103) 10 :=
  LeafCertificates.relabel g103 PendantCorners06.g121 ([2, 1, 0, 5, 6, 7, 4, 3]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg121) (by decide)

theorem boundg102 : Universal (edge g102) 10 :=
  combine_pieces g102 g103 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg103) (by exact @boundg19) (by decide) (by decide)

def g101p8 : Rule (edge g101) :=
  labelled_rule g101 g4 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg4) (by exact @boundg102) (by decide) (by decide)

def g101p0 : Rule (edge g101) :=
  labelled_rule g101 g99 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg99) (by exact @boundg4) (by decide) (by decide)

def g104 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (4,5), (4,6)]

theorem boundg104 : Universal (edge g104) 9 :=
  LeafCertificates.relabel g104 g51 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg51) (by decide)

def g101p2 : Rule (edge g101) :=
  labelled_rule g101 g104 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg104) (by exact @boundg9) (by decide) (by decide)

def g105 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg105 : Universal (edge g105) 9 :=
  LeafCertificates.relabel g105 PendantCorners07.g48 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

def g101p7 : Rule (edge g101) :=
  labelled_rule g101 g72 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg72) (by exact @boundg105) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 17 :=
  ScoreSeed.by_scores ([g101p8, g101p0, g101p2, g101p7] : List (Rule (edge g101))).get 17 8 8 (by decide) middle5

theorem boundg100 : Universal (edge g100) 17 :=
  combine_pieces g100 g101 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @boundg101) (by exact @boundg22) (by decide) (by decide)

def g97p7 : Rule (edge g97) :=
  labelled_rule g97 g4 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg100) (by decide) (by decide)

theorem targetg97at28 : Universal (edge g97) 28 :=
  ScoreSeed.by_scores ([g97p0, g97p7] : List (Rule (edge g97))).get 28 11 16 (by decide) targetg97at28mid

theorem fixed107s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g86) 0 0 true) 28 :=
  SingleCatalog.placed _ g97 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg97at28) (by decide)

def cell107s1 : ShortWindow.Cell := ⟨107,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 12 true (edge ForkSavingsGroup5.g86) 0
    ForkSavingsGroup5.site107Labels ForkSavingsGroup5.site107Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed107s1)⟩

def g106 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def g107 : Edges 16 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (8,10), (8,11), (12,13), (14,13), (15,13)]

noncomputable def middle6grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g107) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g107) middle6grade 28 8 15 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (13,12,true,0), (7,6,false,0), (14,13,false,0), (15,13,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g107) (edge g2) middle6grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g108 : Edges 15 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14)]

def g109 : Edges 11 := [(1,0), (1,2), (4,3), (5,3), (6,3), (8,7), (8,9), (8,10)]

def g110 : Edges 7 := [(1,0), (1,2), (4,3), (4,5), (4,6)]

theorem boundg110 : Universal (edge g110) 8 :=
  LeafCertificates.relabel g110 PortBatch.g655 ([5, 4, 6, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg109 : Universal (edge g109) 12 :=
  combine_pieces g109 g22 g110 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg22) (by exact @boundg110) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 16 :=
  combine_pieces g108 g41 g109 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg41) (by exact @boundg109) (by decide) (by decide)

def g106p0 : Rule (edge g106) :=
  labelled_rule g106 g108 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg108) (by exact @boundg4) (by decide) (by decide)

def g111 : Edges 15 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (12,11), (12,13), (12,14)]

def g112 : Edges 12 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (9,10), (9,11)]

def g113 : Edges 11 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4), (8,0)]

def g114 : Edges 9 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4), (8,0)]

def g115 : Edges 5 := [(1,0), (2,1), (2,3), (4,0)]

theorem boundg115 : Universal (edge g115) 5 :=
  PortSmall.certified g115 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 2, 3, 4]).get, ([2, 0, 3, 4, 1]).get, ([3, 2, 1, 4, 0]).get, ([0, 2, 1, 4, 3]).get, ([1, 3, 0, 2, 4]).get, ([1, 4, 2, 3, 0]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g114p4 : Rule (edge g114) :=
  labelled_rule g114 g9 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @boundg9) (by exact @boundg115) (by decide) (by decide)

def g116 : Edges 8 := [(1,0), (3,0), (4,3), (5,3), (6,3), (7,0)]

theorem boundg116 : Universal (edge g116) 10 :=
  LeafCertificates.relabel g116 PendantCases.g647 ([0, 6, 5, 1, 2, 3, 4, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg647) (by decide)

def g114p2 : Rule (edge g114) :=
  labelled_rule g114 g4 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

def g117 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

theorem boundg117 : Universal (edge g117) 8 :=
  LeafCertificates.relabel g117 g66 ([0, 2, 3, 4, 5, 1]).get true (by decide) (by decide) (by exact @boundg66) (by decide)

def g114p1 : Rule (edge g114) :=
  labelled_rule g114 g10 g117 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg10) (by exact @boundg117) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 12 :=
  by_window ([g114p4, g114p2, g114p1] : List (Rule (edge g114))).get 12 0 5 (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 12 :=
  combine_pieces g113 g114 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg114) (by exact @boundg19) (by decide) (by decide)

def g112p9 : Rule (edge g112) :=
  labelled_rule g112 g4 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg113) (by decide) (by decide)

def g118 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4)]

def g119 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg119 : Universal (edge g119) 4 :=
  LeafCertificates.relabel g119 g92 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg92) (by decide)

def g118p4 : Rule (edge g118) :=
  labelled_rule g118 g9 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg9) (by exact @boundg119) (by decide) (by decide)

def g120 : Edges 7 := [(1,0), (3,0), (4,3), (5,3), (6,3)]

theorem boundg120 : Universal (edge g120) 8 :=
  combine_pieces g120 g30 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg30) (by exact @boundg2) (by decide) (by decide)

def g118p2 : Rule (edge g118) :=
  labelled_rule g118 g4 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg120) (by decide) (by decide)

def g118p1 : Rule (edge g118) :=
  labelled_rule g118 g10 g14 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 7 (by exact @boundg10) (by exact @boundg14) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 10 :=
  by_window ([g118p4, g118p2, g118p1] : List (Rule (edge g118))).get 10 0 4 (by decide) (by decide)

def g112p8 : Rule (edge g112) :=
  labelled_rule g112 g72 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg72) (by exact @boundg118) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 20 :=
  by_window ([g112p9, g112p8] : List (Rule (edge g112))).get 20 0 10 (by decide) (by decide)

theorem boundg111 : Universal (edge g111) 20 :=
  combine_pieces g111 g112 g20 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @boundg112) (by exact @boundg20) (by decide) (by decide)

def g106p1 : Rule (edge g106) :=
  labelled_rule g106 g4 g111 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg111) (by decide) (by decide)

theorem proofr113s1 : Universal (edge g106) 28 :=
  ScoreSeed.by_scores ([g106p0, g106p1] : List (Rule (edge g106))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g106) (E:=edge g107) (by decide) middle6 (by decide))

theorem fixed113s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 0 true) 28 :=
  SingleCatalog.placed _ g106 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr113s1) (by decide)

def cell113s1 : ShortWindow.Cell := ⟨113,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 8 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site113Labels ForkSavingsGroup6.site113Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed113s1)⟩

theorem fixed114s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 0 true) 28 :=
  SingleCatalog.placed _ g106 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr113s1) (by decide)

def cell114s1 : ShortWindow.Cell := ⟨114,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 12 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site114Labels ForkSavingsGroup6.site114Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed114s1)⟩

def g121 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def g122 : Edges 16 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (6,5), (6,7), (8,9), (8,10), (8,11), (12,13), (14,13), (15,13)]

noncomputable def middle7grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g122) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g122) middle7grade 28 8 15 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (13,12,true,0), (7,6,true,0), (3,2,false,0), (4,2,false,0), (14,13,false,0), (15,13,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g122) (edge g2) middle7grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g123 : Edges 15 := [(1,0), (1,2), (1,3), (4,5), (6,5), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14)]

theorem boundg123 : Universal (edge g123) 16 :=
  LeafCertificates.relabel g123 g108 ([0, 1, 2, 3, 4, 5, 6, 12, 11, 13, 14, 8, 7, 9, 10]).get true (by decide) (by decide) (by exact @boundg108) (by decide)

def g121p0 : Rule (edge g121) :=
  labelled_rule g121 g123 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg123) (by exact @boundg4) (by decide) (by decide)

def g124 : Edges 15 := [(1,0), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7), (11,0), (12,11), (12,13), (12,14)]

def g125 : Edges 13 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (10,11), (10,12)]

def g126 : Edges 13 := [(0,1), (0,2), (0,5), (0,9), (3,2), (3,4), (5,6), (5,7), (5,8), (9,10), (11,10), (12,10)]

noncomputable def middle8grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g126) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g126) middle8grade 22 8 11 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (10,9,true,0), (4,3,true,0), (11,10,false,0), (12,10,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g126) (edge g2) middle8grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g127 : Edges 12 := [(1,2), (3,2), (5,4), (6,4), (7,4), (9,8), (9,10), (9,11)]

def g128 : Edges 8 := [(1,2), (3,2), (5,4), (5,6), (5,7)]

def g129 : Edges 4 := [(1,2), (3,2)]

theorem boundg129 : Universal (edge g129) 4 :=
  LeafCertificates.relabel g129 PortBatch.g550 ([0, 2, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg128 : Universal (edge g128) 8 :=
  combine_pieces g128 g74 g129 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg74) (by exact @boundg129) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 12 :=
  combine_pieces g127 g22 g128 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 8 (by exact @boundg22) (by exact @boundg128) (by decide) (by decide)

def g125p0 : Rule (edge g125) :=
  labelled_rule g125 g127 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg127) (by exact @boundg4) (by decide) (by decide)

def g130 : Edges 12 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (9,10), (9,11)]

def g131 : Edges 10 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (7,9)]

def g132 : Edges 9 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0)]

def g133 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0)]

theorem boundg133 : Universal (edge g133) 10 :=
  LeafCertificates.relabel g133 PendantCases.g648 ([0, 5, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg132 : Universal (edge g132) 10 :=
  combine_pieces g132 g133 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg133) (by exact @boundg19) (by decide) (by decide)

def g131p7 : Rule (edge g131) :=
  labelled_rule g131 g4 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg132) (by decide) (by decide)

def g134 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (3,5)]

def g135 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg135 : Universal (edge g135) 5 :=
  LeafCertificates.relabel g135 g115 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg115) (by decide)

def g134p4 : Rule (edge g134) :=
  labelled_rule g134 g135 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg135) (by exact @boundg4) (by decide) (by decide)

def g134p2 : Rule (edge g134) :=
  labelled_rule g134 g72 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg72) (by exact @boundg95) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 8 :=
  by_window ([g134p4, g134p2] : List (Rule (edge g134))).get 8 4 0 (by decide) (by decide)

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g9 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg9) (by exact @boundg134) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 16 :=
  by_window ([g131p7, g131p2] : List (Rule (edge g131))).get 16 0 8 (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 16 :=
  combine_pieces g130 g131 g95 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @boundg131) (by exact @boundg95) (by decide) (by decide)

def g125p2 : Rule (edge g125) :=
  labelled_rule g125 g4 g130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg130) (by decide) (by decide)

def g136 : Edges 9 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5)]

def g137 : Edges 9 := [(0,1), (0,2), (0,5), (3,2), (3,4), (5,6), (5,7), (5,8)]

noncomputable def middle9grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g137) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g137) middle9grade 14 6 7 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g137) (edge g2) middle9grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g138 : Edges 8 := [(1,2), (3,2), (5,4), (6,4), (7,4)]

theorem boundg138 : Universal (edge g138) 8 :=
  combine_pieces g138 g22 g129 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg22) (by exact @boundg129) (by decide) (by decide)

def g136p0 : Rule (edge g136) :=
  labelled_rule g136 g138 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg138) (by exact @boundg4) (by decide) (by decide)

def g139 : Edges 8 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4)]

theorem boundg139 : Universal (edge g139) 8 :=
  combine_pieces g139 g30 g95 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg30) (by exact @boundg95) (by decide) (by decide)

def g136p2 : Rule (edge g136) :=
  labelled_rule g136 g4 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg139) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 14 :=
  ScoreSeed.by_scores ([g136p0, g136p2] : List (Rule (edge g136))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g136) (E:=edge g137) (by decide) middle9 (by decide))

def g125p9 : Rule (edge g125) :=
  labelled_rule g125 g72 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg72) (by exact @boundg136) (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 22 :=
  ScoreSeed.by_scores ([g125p0, g125p2, g125p9] : List (Rule (edge g125))).get 22 10 13 (by decide) (PortOrder.turn_middle (D:=edge g125) (E:=edge g126) (by decide) middle8 (by decide))

theorem boundg124 : Universal (edge g124) 22 :=
  combine_pieces g124 g125 g19 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg125) (by exact @boundg19) (by decide) (by decide)

def g121p2 : Rule (edge g121) :=
  labelled_rule g121 g4 g124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg4) (by exact @boundg124) (by decide) (by decide)

def g140 : Edges 12 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (9,10), (9,11)]

def g141 : Edges 11 := [(2,1), (3,0), (4,3), (5,3), (6,3), (7,0), (8,7), (8,9), (8,10)]

def g142 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (6,7), (6,8)]

def g143 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

theorem boundg143 : Universal (edge g143) 8 :=
  combine_pieces g143 g117 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg117) (by exact @boundg19) (by decide) (by decide)

def g142p6 : Rule (edge g142) :=
  labelled_rule g142 g4 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg143) (by decide) (by decide)

def g144 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg144 : Universal (edge g144) 7 :=
  LeafCertificates.relabel g144 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g142p1 : Rule (edge g142) :=
  labelled_rule g142 g9 g144 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg9) (by exact @boundg144) (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 14 :=
  by_window ([g142p6, g142p1] : List (Rule (edge g142))).get 14 0 7 (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 14 :=
  combine_pieces g141 g142 g95 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg142) (by exact @boundg95) (by decide) (by decide)

def g140p1 : Rule (edge g140) :=
  labelled_rule g140 g4 g141 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg141) (by decide) (by decide)

def g145 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4)]

def g146 : Edges 7 := [(2,1), (3,0), (4,3), (5,3), (6,3)]

theorem boundg146 : Universal (edge g146) 7 :=
  LeafCertificates.relabel g146 PortPilot.g9 ([5, 6, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g145p1 : Rule (edge g145) :=
  labelled_rule g145 g4 g146 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg146) (by decide) (by decide)

def g147 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg147 : Universal (edge g147) 4 :=
  LeafCertificates.relabel g147 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g145p4 : Rule (edge g145) :=
  labelled_rule g145 g9 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg9) (by exact @boundg147) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 10 :=
  by_window ([g145p1, g145p4] : List (Rule (edge g145))).get 10 0 4 (by decide) (by decide)

def g140p8 : Rule (edge g140) :=
  labelled_rule g140 g72 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg72) (by exact @boundg145) (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 20 :=
  by_window ([g140p1, g140p8] : List (Rule (edge g140))).get 20 0 10 (by decide) (by decide)

def g121p1 : Rule (edge g121) :=
  labelled_rule g121 g72 g140 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @boundg72) (by exact @boundg140) (by decide) (by decide)

theorem proofr116s1 : Universal (edge g121) 28 :=
  ScoreSeed.by_scores ([g121p0, g121p2, g121p1] : List (Rule (edge g121))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g121) (E:=edge g122) (by decide) middle7 (by decide))

theorem fixed116s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 0 true) 28 :=
  SingleCatalog.placed _ g121 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr116s1) (by decide)

def cell116s1 : ShortWindow.Cell := ⟨116,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 8 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site116Labels ForkSavingsGroup6.site116Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed116s1)⟩

theorem fixed117s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 0 true) 28 :=
  SingleCatalog.placed _ g121 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr116s1) (by decide)

def cell117s1 : ShortWindow.Cell := ⟨117,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 12 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site117Labels ForkSavingsGroup6.site117Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed117s1)⟩

def g148 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (14,13), (15,13)]

def g149 : Edges 16 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,9), (8,10), (8,11), (12,13), (13,14), (13,15)]

noncomputable def middle10grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g149) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g149) middle10grade 28 8 15 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g149) (edge g2) middle10grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g150 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (12,11), (13,12), (14,12)]

def g151 : Edges 11 := [(1,0), (1,2), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8)]

def g152 : Edges 7 := [(1,0), (1,2), (4,3), (5,4), (6,4)]

theorem boundg152 : Universal (edge g152) 8 :=
  LeafCertificates.relabel g152 PortBatch.g391 ([5, 0, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem boundg151 : Universal (edge g151) 12 :=
  combine_pieces g151 g22 g152 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg22) (by exact @boundg152) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 16 :=
  combine_pieces g150 g74 g151 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg74) (by exact @boundg151) (by decide) (by decide)

def g148p0 : Rule (edge g148) :=
  labelled_rule g148 g150 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg150) (by exact @boundg4) (by decide) (by decide)

def g153 : Edges 15 := [(1,0), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (12,11), (13,12), (14,12)]

def g154 : Edges 13 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,10), (12,10)]

def g155 : Edges 13 := [(0,1), (0,2), (0,5), (0,9), (2,3), (4,3), (5,6), (5,7), (5,8), (9,10), (10,11), (10,12)]

noncomputable def middle11grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g155) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g155) middle11grade 22 10 11 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,true,0), (10,9,true,0), (4,3,false,0), (11,10,true,0), (12,10,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g155) (edge g2) middle11grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g156 : Edges 12 := [(2,1), (2,3), (5,4), (6,4), (7,4), (9,8), (10,9), (11,9)]

def g157 : Edges 8 := [(2,1), (2,3), (5,4), (6,5), (7,5)]

def g158 : Edges 3 := [(1,0), (1,2)]

def g159 : Edges 5 := [(2,1), (3,2), (4,2)]

theorem boundg158 : Universal (edge g158) 4 :=
  LeafCertificates.relabel g158 g72 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg72) (by decide)

theorem boundg159 : Universal (edge g159) 5 :=
  LeafCertificates.relabel g159 PortBatch.g350 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem boundg157 : Universal (edge g157) 8 :=
  combine_pieces g157 g158 g159 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg158) (by exact @boundg159) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 12 :=
  combine_pieces g156 g22 g157 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 8 (by exact @boundg22) (by exact @boundg157) (by decide) (by decide)

def g154p0 : Rule (edge g154) :=
  labelled_rule g154 g156 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg156) (by exact @boundg4) (by decide) (by decide)

def g160 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,6), (8,6)]

def g160p5 : Rule (edge g160) :=
  labelled_rule g160 g20 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg20) (by exact @boundg135) (by decide) (by decide)

def g161 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,5), (7,5)]

def g161p5 : Rule (edge g161) :=
  labelled_rule g161 g19 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg19) (by exact @boundg115) (by decide) (by decide)

def g162 : Edges 7 := [(1,0), (3,0), (4,3), (5,4), (6,4)]

theorem boundg162 : Universal (edge g162) 8 :=
  combine_pieces g162 g17 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg17) (by exact @boundg2) (by decide) (by decide)

def g161p2 : Rule (edge g161) :=
  labelled_rule g161 g4 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg162) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 10 :=
  by_window ([g161p5, g161p2] : List (Rule (edge g161))).get 10 0 5 (by decide) (by decide)

def g160p1 : Rule (edge g160) :=
  labelled_rule g160 g4 g161 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg161) (by decide) (by decide)

def g160p2 : Rule (edge g160) :=
  labelled_rule g160 g10 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg10) (by exact @boundg17) (by decide) (by decide)

theorem boundg160 : Universal (edge g160) 12 :=
  by_window ([g160p5, g160p1, g160p2] : List (Rule (edge g160))).get 12 0 5 (by decide) (by decide)

def g154p5 : Rule (edge g154) :=
  labelled_rule g154 g9 g160 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg9) (by exact @boundg160) (by decide) (by decide)

def g163 : Edges 12 := [(1,0), (2,0), (4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,9), (11,9)]

def g164 : Edges 11 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,3), (7,0), (8,7), (9,8), (10,8)]

def g165 : Edges 11 := [(0,1), (0,2), (0,3), (0,7), (3,4), (3,5), (3,6), (7,8), (8,9), (8,10)]

noncomputable def middle12grade : Fin 11 → ℕ := ([0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g165) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g165) middle12grade 18 8 9 {3}
    [(0,3,false,0), (4,3,true,0), (5,3,true,0), (1,0,true,0), (2,0,true,0), (7,0,true,0), (8,7,true,0), (9,8,true,0), (10,8,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g165) (edge g2) middle12grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g166 : Edges 10 := [(3,2), (4,2), (5,2), (7,6), (8,7), (9,7)]

def g167 : Edges 6 := [(3,2), (4,3), (5,3)]

theorem boundg167 : Universal (edge g167) 6 :=
  LeafCertificates.relabel g167 PortBatch.g389 ([2, 3, 1, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

theorem boundg166 : Universal (edge g166) 10 :=
  combine_pieces g166 g22 g167 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg22) (by exact @boundg167) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g166 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg166) (by exact @boundg4) (by decide) (by decide)

def g168 : Edges 7 := [(1,0), (2,0), (3,0), (4,3), (5,4), (6,4)]

def g168p0 : Rule (edge g168) :=
  labelled_rule g168 g167 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg167) (by exact @boundg4) (by decide) (by decide)

def g168p3 : Rule (edge g168) :=
  labelled_rule g168 g20 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg20) (by exact @boundg20) (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 10 :=
  by_window ([g168p0, g168p3] : List (Rule (edge g168))).get 10 4 0 (by decide) (by decide)

def g164p3 : Rule (edge g164) :=
  labelled_rule g164 g9 g168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg9) (by exact @boundg168) (by decide) (by decide)

def g169 : Edges 10 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (7,6), (8,7), (9,7)]

def g169p2 : Rule (edge g169) :=
  labelled_rule g169 g9 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg9) (by exact @boundg17) (by decide) (by decide)

def g170 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

def g170p1 : Rule (edge g170) :=
  labelled_rule g170 g9 g23 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @boundg9) (by exact @boundg23) (by decide) (by decide)

def g171 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5), (7,5)]

def g172 : Edges 5 := [(1,0), (2,1), (3,1), (4,0)]

theorem boundg172 : Universal (edge g172) 5 :=
  LeafCertificates.relabel g172 g11 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @boundg11) (by decide)

def g171p5 : Rule (edge g171) :=
  labelled_rule g171 g19 g172 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg19) (by exact @boundg172) (by decide) (by decide)

def g171p2 : Rule (edge g171) :=
  labelled_rule g171 g4 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg91) (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 10 :=
  by_window ([g171p5, g171p2] : List (Rule (edge g171))).get 10 0 5 (by decide) (by decide)

def g170p2 : Rule (edge g170) :=
  labelled_rule g170 g4 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg171) (by decide) (by decide)

def g170p6 : Rule (edge g170) :=
  labelled_rule g170 g19 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg19) (by exact @boundg117) (by decide) (by decide)

theorem boundg170 : Universal (edge g170) 12 :=
  by_window ([g170p1, g170p2, g170p6] : List (Rule (edge g170))).get 12 0 6 (by decide) (by decide)

def g169p1 : Rule (edge g169) :=
  labelled_rule g169 g4 g170 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg170) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 16 :=
  by_window ([g169p2, g169p1] : List (Rule (edge g169))).get 16 0 8 (by decide) (by decide)

def g164p1 : Rule (edge g164) :=
  labelled_rule g164 g4 g169 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg4) (by exact @boundg169) (by decide) (by decide)

def g173 : Edges 8 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,3), (7,0)]

theorem boundg173 : Universal (edge g173) 13 :=
  LeafCertificates.relabel g173 PendantCases.g734 ([0, 5, 6, 1, 2, 3, 4, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg734) (by decide)

def g164p8 : Rule (edge g164) :=
  labelled_rule g164 g19 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 13 (by exact @boundg19) (by exact @boundg173) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 18 :=
  ScoreSeed.by_scores ([g164p0, g164p3, g164p1, g164p8] : List (Rule (edge g164))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g164) (E:=edge g165) (by decide) middle12 (by decide))

theorem boundg163 : Universal (edge g163) 18 :=
  combine_pieces g163 g164 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 1 (by exact @boundg164) (by exact @boundg2) (by decide) (by decide)

def g154p3 : Rule (edge g154) :=
  labelled_rule g154 g4 g163 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg4) (by exact @boundg163) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 22 :=
  ScoreSeed.by_scores ([g154p0, g154p5, g154p3] : List (Rule (edge g154))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge g154) (E:=edge g155) (by decide) middle11 (by decide))

theorem boundg153 : Universal (edge g153) 22 :=
  combine_pieces g153 g154 g19 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg154) (by exact @boundg19) (by decide) (by decide)

def g148p2 : Rule (edge g148) :=
  labelled_rule g148 g4 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg4) (by exact @boundg153) (by decide) (by decide)

def g174 : Edges 12 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,9), (11,9)]

def g174p4 : Rule (edge g174) :=
  labelled_rule g174 g9 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg9) (by exact @boundg161) (by decide) (by decide)

def g175 : Edges 11 := [(1,0), (3,0), (4,3), (5,3), (6,3), (7,0), (8,7), (9,8), (10,8)]

theorem boundg175 : Universal (edge g175) 16 :=
  combine_pieces g175 g169 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @boundg169) (by exact @boundg2) (by decide) (by decide)

def g174p2 : Rule (edge g174) :=
  labelled_rule g174 g4 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg175) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 20 :=
  by_window ([g174p4, g174p2] : List (Rule (edge g174))).get 20 0 10 (by decide) (by decide)

def g148p1 : Rule (edge g148) :=
  labelled_rule g148 g72 g174 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @boundg72) (by exact @boundg174) (by decide) (by decide)

theorem proofr119s0 : Universal (edge g148) 28 :=
  ScoreSeed.by_scores ([g148p0, g148p2, g148p1] : List (Rule (edge g148))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g148) (E:=edge g149) (by decide) middle10 (by decide))

theorem fixed119s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 0 false) 28 :=
  SingleCatalog.placed _ g148 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr119s0) (by decide)

def cell119s0 : ShortWindow.Cell := ⟨119,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 8 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site119Labels ForkSavingsGroup6.site119Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed119s0)⟩

theorem fixed120s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 0 false) 28 :=
  SingleCatalog.placed _ g148 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr119s0) (by decide)

def cell120s0 : ShortWindow.Cell := ⟨120,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 12 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site120Labels ForkSavingsGroup6.site120Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed120s0)⟩

def g176 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (13,12), (13,14), (13,15)]

def g177 : Edges 16 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,9), (8,10), (8,11), (12,13), (14,13), (15,13)]

noncomputable def middle13grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g177) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g177) middle13grade 28 8 15 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (13,12,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (14,13,false,0), (15,13,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g177) (edge g2) middle13grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g178 : Edges 15 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14)]

theorem boundg178 : Universal (edge g178) 16 :=
  combine_pieces g178 g74 g109 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg74) (by exact @boundg109) (by decide) (by decide)

def g176p0 : Rule (edge g176) :=
  labelled_rule g176 g178 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg178) (by exact @boundg4) (by decide) (by decide)

def g179 : Edges 15 := [(1,0), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (12,11), (12,13), (12,14)]

def g180 : Edges 13 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (10,11), (10,12)]

def g181 : Edges 13 := [(0,1), (0,2), (0,5), (0,9), (2,3), (4,3), (5,6), (5,7), (5,8), (9,10), (11,10), (12,10)]

noncomputable def middle14grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g181) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g181) middle14grade 22 10 11 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,true,0), (10,9,true,0), (4,3,false,0), (11,10,false,0), (12,10,false,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g181) (edge g2) middle14grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g182 : Edges 12 := [(2,1), (2,3), (5,4), (6,4), (7,4), (9,8), (9,10), (9,11)]

theorem boundg182 : Universal (edge g182) 12 :=
  LeafCertificates.relabel g182 g127 ([0, 1, 2, 3, 9, 8, 10, 11, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @boundg127) (by decide)

def g180p0 : Rule (edge g180) :=
  labelled_rule g180 g182 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg182) (by exact @boundg4) (by decide) (by decide)

def g183 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (6,7), (6,8)]

def g184 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,0)]

def g185 : Edges 6 := [(1,0), (2,0), (3,2), (3,4), (5,0)]

theorem boundg185 : Universal (edge g185) 8 :=
  LeafCertificates.relabel g185 g134 ([3, 4, 2, 0, 1, 5]).get true (by decide) (by decide) (by exact @boundg134) (by decide)

theorem boundg184 : Universal (edge g184) 8 :=
  combine_pieces g184 g185 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg185) (by exact @boundg19) (by decide) (by decide)

def g183p6 : Rule (edge g183) :=
  labelled_rule g183 g4 g184 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg184) (by decide) (by decide)

def g183p5 : Rule (edge g183) :=
  labelled_rule g183 g72 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg72) (by exact @boundg135) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 12 :=
  by_window ([g183p6, g183p5] : List (Rule (edge g183))).get 12 0 5 (by decide) (by decide)

def g180p5 : Rule (edge g180) :=
  labelled_rule g180 g9 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg9) (by exact @boundg183) (by decide) (by decide)

def g186 : Edges 12 := [(1,0), (2,0), (4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (9,10), (9,11)]

def g187 : Edges 11 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,3), (7,0), (8,7), (8,9), (8,10)]

def g188 : Edges 11 := [(0,1), (0,2), (0,3), (0,7), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8)]

noncomputable def middle15grade : Fin 11 → ℕ := ([0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g188) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g188) middle15grade 18 8 9 {3}
    [(0,3,false,0), (4,3,true,0), (1,0,true,0), (2,0,true,0), (7,0,true,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g188) (edge g2) middle15grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g189 : Edges 10 := [(3,2), (4,2), (5,2), (7,6), (7,8), (7,9)]

def g190 : Edges 6 := [(3,2), (3,4), (3,5)]

theorem boundg190 : Universal (edge g190) 6 :=
  LeafCertificates.relabel g190 PendantCases.g171 ([4, 5, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg171) (by decide)

theorem boundg189 : Universal (edge g189) 10 :=
  combine_pieces g189 g22 g190 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg22) (by exact @boundg190) (by decide) (by decide)

def g187p0 : Rule (edge g187) :=
  labelled_rule g187 g189 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg189) (by exact @boundg4) (by decide) (by decide)

def g191 : Edges 7 := [(1,0), (2,0), (3,0), (4,3), (4,5), (4,6)]

def g192 : Edges 6 := [(1,0), (2,0), (3,0)]

theorem boundg192 : Universal (edge g192) 6 :=
  LeafCertificates.relabel g192 g190 ([3, 2, 4, 5, 0, 1]).get true (by decide) (by decide) (by exact @boundg190) (by decide)

def g191p4 : Rule (edge g191) :=
  labelled_rule g191 g4 g192 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg192) (by decide) (by decide)

def g191p3 : Rule (edge g191) :=
  labelled_rule g191 g72 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg72) (by exact @boundg20) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 10 :=
  by_window ([g191p4, g191p3] : List (Rule (edge g191))).get 10 0 4 (by decide) (by decide)

def g187p3 : Rule (edge g187) :=
  labelled_rule g187 g9 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg9) (by exact @boundg191) (by decide) (by decide)

def g193 : Edges 10 := [(1,0), (2,0), (3,0), (4,3), (5,3), (6,3), (7,0)]

theorem boundg193 : Universal (edge g193) 13 :=
  LeafCertificates.relabel g193 PendantCases.g733 ([0, 7, 8, 1, 2, 3, 4, 9, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg733) (by decide)

def g187p8 : Rule (edge g187) :=
  labelled_rule g187 g4 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg193) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 18 :=
  ScoreSeed.by_scores ([g187p0, g187p3, g187p8] : List (Rule (edge g187))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge g187) (E:=edge g188) (by decide) middle15 (by decide))

theorem boundg186 : Universal (edge g186) 18 :=
  combine_pieces g186 g187 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 1 (by exact @boundg187) (by exact @boundg2) (by decide) (by decide)

def g180p3 : Rule (edge g180) :=
  labelled_rule g180 g4 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg4) (by exact @boundg186) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 22 :=
  ScoreSeed.by_scores ([g180p0, g180p5, g180p3] : List (Rule (edge g180))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge g180) (E:=edge g181) (by decide) middle14 (by decide))

theorem boundg179 : Universal (edge g179) 22 :=
  combine_pieces g179 g180 g19 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg180) (by exact @boundg19) (by decide) (by decide)

def g176p2 : Rule (edge g176) :=
  labelled_rule g176 g4 g179 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg4) (by exact @boundg179) (by decide) (by decide)

def g176p1 : Rule (edge g176) :=
  labelled_rule g176 g72 g112 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @boundg72) (by exact @boundg112) (by decide) (by decide)

theorem proofr119s1 : Universal (edge g176) 28 :=
  ScoreSeed.by_scores ([g176p0, g176p2, g176p1] : List (Rule (edge g176))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g176) (E:=edge g177) (by decide) middle13 (by decide))

theorem fixed119s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 0 true) 28 :=
  SingleCatalog.placed _ g176 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr119s1) (by decide)

def cell119s1 : ShortWindow.Cell := ⟨119,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 8 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site119Labels ForkSavingsGroup6.site119Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed119s1)⟩

theorem fixed120s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 0 true) 28 :=
  SingleCatalog.placed _ g176 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr119s1) (by decide)

def cell120s1 : ShortWindow.Cell := ⟨120,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 12 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site120Labels ForkSavingsGroup6.site120Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed120s1)⟩

def cells : List ShortWindow.Cell := [cell100s0, cell101s0, cell104s1, cell106s1, cell106s0, cell107s0, cell107s1, cell113s1, cell114s1, cell116s1, cell117s1, cell119s0, cell120s0, cell119s1, cell120s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group5
