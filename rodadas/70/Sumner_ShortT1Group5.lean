import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group5
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g1 : Edges 17 := [(1,0), (1,2), (1,12), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (8,9), (8,10), (8,11), (12,14), (13,12), (14,15), (14,16)]

def targetg0at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg0at30mid : PortOrder.Middle (edge g1) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) targetg0at30grade 30 12 16 {8}
    [(7,8,false,0), (9,8,true,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (12,1,true,0), (3,2,false,0), (14,12,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (15,14,true,0), (16,14,true,0), (13,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) targetg0at30grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 16 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,12), (13,11), (14,13), (15,13)]

def g4 : Edges 0 := []

def g5 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g6 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (8,6), (9,8), (10,8)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g84 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g7 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g8 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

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

theorem boundg8 : Universal (edge g8) 6 :=
  LeafCertificates.relabel g8 PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg6 : Universal (edge g6) 12 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 17 :=
  combine_pieces g3 g5 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g12 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g13 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g14 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g13) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g13) middle0grade 18 8 9 {6}
    [(0,6,true,0), (8,6,false,0), (1,0,false,0), (9,8,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (10,8,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g13) (edge g2) middle0grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g15 : Edges 10 := [(1,0), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g16 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

def g17 : Edges 2 := []

def g18 : Edges 4 := [(1,0), (2,0), (2,3)]

theorem boundg17 : Universal (edge g17) 2 :=
  LeafCertificates.relabel g17 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg18 : Universal (edge g18) 4 :=
  LeafCertificates.relabel g18 PortBatch.g8 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g16p4 : Rule (edge g16) :=
  labelled_rule g16 g17 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 6 := [(1,0), (2,0), (2,3), (4,2), (5,4)]

def g20 : Edges 2 := [(1,0)]

def g21 : Edges 3 := [(1,0)]

theorem boundg20 : Universal (edge g20) 2 :=
  LeafCertificates.relabel g20 g10 ([1, 0]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

theorem boundg21 : Universal (edge g21) 3 :=
  LeafCertificates.relabel g21 PortBatch.g117 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g20 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

def g19p4 : Rule (edge g19) :=
  labelled_rule g19 g2 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg18) (by decide) (by decide)

def g22 : Edges 5 := [(1,0), (2,0), (2,3), (4,2)]

theorem boundg22 : Universal (edge g22) 5 :=
  LeafCertificates.relabel g22 PortBatch.g314 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g19p5 : Rule (edge g19) :=
  labelled_rule g19 g4 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg22) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 6 :=
  by_window ([g19p2, g19p4, g19p5] : List (Rule (edge g19))).get 6 0 3 (by decide) (by decide)

def g16p5 : Rule (edge g16) :=
  labelled_rule g16 g4 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg19) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 8 :=
  by_window ([g16p4, g16p5] : List (Rule (edge g16))).get 8 0 4 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 10 :=
  combine_pieces g15 g16 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg16) (by exact @boundg9) (by decide) (by decide)

def g13p2 : Rule (edge g13) :=
  labelled_rule g13 g15 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg15) (by exact @boundg4) (by decide) (by decide)

def g23 : Edges 10 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g24 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

def g25 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg24 : Universal (edge g24) 8 :=
  LeafCertificates.relabel g24 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg25 : Universal (edge g25) 6 :=
  LeafCertificates.relabel g25 PortPilot.g40 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg23 : Universal (edge g23) 12 :=
  combine_pieces g23 g24 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g4 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg23) (by decide) (by decide)

def g26 : Edges 3 := [(1,0), (2,0)]

def g27 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg26 : Universal (edge g26) 4 :=
  LeafCertificates.relabel g26 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g28 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg28 : Universal (edge g28) 10 :=
  LeafCertificates.relabel g28 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg27 : Universal (edge g27) 10 :=
  combine_pieces g27 g28 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    10 1 (by exact @boundg28) (by exact @boundg2) (by decide) (by decide)

def g13p6 : Rule (edge g13) :=
  labelled_rule g13 g26 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 18 :=
  ScoreSeed.by_scores ([g13p2, g13p1, g13p6] : List (Rule (edge g13))).get 18 8 9 (by decide) middle0

theorem boundg14 : Universal (edge g14) 7 :=
  LeafCertificates.relabel g14 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg12 : Universal (edge g12) 18 :=
  combine_pieces g12 g13 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 7 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g4 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg12) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  ScoreSeed.by_scores ([g0p1, g0p0] : List (Rule (edge g0))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) targetg0at30mid (by decide))

theorem fixed100s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g49) 1 1 false) 30 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def cell100s0 : ShortWindow.Cell := ⟨100,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 7 true (edge ForkSavingsGroup5.g49) 1
    ForkSavingsGroup5.site100Labels ForkSavingsGroup5.site100Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed100s0)⟩

def g29 : Edges 17 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (12,13), (14,12), (14,15), (14,16)]

def g30 : Edges 17 := [(1,0), (1,2), (1,12), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (8,9), (8,10), (8,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle1grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g30) 30 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g30) middle1grade 30 11 17 {8}
    [(7,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (12,1,true,0), (3,2,false,0), (14,12,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g30) (edge g2) middle1grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g31 : Edges 16 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g32 : Edges 11 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (8,6), (8,9), (8,10)]

def g33 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg33 : Universal (edge g33) 7 :=
  LeafCertificates.relabel g33 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg32 : Universal (edge g32) 13 :=
  combine_pieces g32 g7 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg7) (by exact @boundg33) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 18 :=
  combine_pieces g31 g5 g32 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg5) (by exact @boundg32) (by decide) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g31 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg31) (by exact @boundg4) (by decide) (by decide)

def g34 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g35 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (8,9), (8,10)]

noncomputable def middle2grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g35) 19 9 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g35) middle2grade 19 9 9 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (6,0,false,0), (8,6,false,0), (9,8,true,0), (10,8,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g35) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g36 : Edges 10 := [(1,0), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g37 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (4,5), (4,6)]

def g38 : Edges 6 := [(1,0), (2,0), (2,3)]

theorem boundg38 : Universal (edge g38) 6 :=
  LeafCertificates.relabel g38 PortBatch.g15 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g37p4 : Rule (edge g37) :=
  labelled_rule g37 g4 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 3 := [(0,1), (0,2)]

theorem boundg39 : Universal (edge g39) 4 :=
  LeafCertificates.relabel g39 g26 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg26) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g39 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg39) (by exact @boundg21) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 10 :=
  by_window ([g37p4, g37p2] : List (Rule (edge g37))).get 10 0 3 (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 10 :=
  combine_pieces g36 g37 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg37) (by exact @boundg9) (by decide) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g36 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg36) (by exact @boundg4) (by decide) (by decide)

def g40 : Edges 10 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g41 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg41 : Universal (edge g41) 8 :=
  LeafCertificates.relabel g41 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg40 : Universal (edge g40) 12 :=
  combine_pieces g40 g41 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg41) (by exact @boundg25) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g4 g40 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg40) (by decide) (by decide)

def g35p6 : Rule (edge g35) :=
  labelled_rule g35 g39 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg39) (by exact @boundg27) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 19 :=
  ScoreSeed.by_scores ([g35p2, g35p1, g35p6] : List (Rule (edge g35))).get 19 9 9 (by decide) middle2

theorem boundg34 : Universal (edge g34) 19 :=
  combine_pieces g34 g35 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 7 (by exact @boundg35) (by exact @boundg14) (by decide) (by decide)

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g4 g34 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

theorem proofr100s1 : Universal (edge g29) 30 :=
  ScoreSeed.by_scores ([g29p1, g29p0] : List (Rule (edge g29))).get 30 12 18 (by decide) (PortOrder.turn_middle (D:=edge g29) (E:=edge g30) (by decide) middle1 (by decide))

theorem fixed100s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g49) 1 1 true) 30 :=
  SingleCatalog.placed _ g29 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr100s1) (by decide)

def cell100s1 : ShortWindow.Cell := ⟨100,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 7 true (edge ForkSavingsGroup5.g49) 1
    ForkSavingsGroup5.site100Labels ForkSavingsGroup5.site100Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed100s1)⟩

def g42 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g43 : Edges 17 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (12,14), (13,12), (14,15), (14,16)]

def targetg42at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg42at30mid : PortOrder.Middle (edge g43) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g43) targetg42at30grade 30 12 16 {7}
    [(1,7,false,0), (8,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (13,12,false,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g43) (edge g2) targetg42at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g44 : Edges 16 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g45 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g46 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg46 : Universal (edge g46) 8 :=
  LeafCertificates.relabel g46 g16 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg16) (by decide)

theorem boundg45 : Universal (edge g45) 12 :=
  combine_pieces g45 g25 g46 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg25) (by exact @boundg46) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 17 :=
  combine_pieces g44 g5 g45 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg5) (by exact @boundg45) (by decide) (by decide)

def g42p1 : Rule (edge g42) :=
  labelled_rule g42 g44 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg44) (by exact @boundg4) (by decide) (by decide)

def g47 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g48 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6)]

def g49 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9)]

noncomputable def middle3grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g49) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) middle3grade 16 6 8 {6}
    [(0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g2) middle3grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 9 := [(1,0), (5,0), (6,5), (7,5), (8,5)]

def g51 : Edges 6 := [(1,0), (2,0), (3,2), (4,2), (5,2)]

theorem boundg51 : Universal (edge g51) 8 :=
  LeafCertificates.relabel g51 g7 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg50 : Universal (edge g50) 9 :=
  combine_pieces g50 g51 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg51) (by exact @boundg9) (by decide) (by decide)

def g48p2 : Rule (edge g48) :=
  labelled_rule g48 g50 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg50) (by exact @boundg4) (by decide) (by decide)

def g52 : Edges 9 := [(2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg52 : Universal (edge g52) 11 :=
  combine_pieces g52 g14 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg14) (by exact @boundg25) (by decide) (by decide)

def g48p1 : Rule (edge g48) :=
  labelled_rule g48 g4 g52 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg52) (by decide) (by decide)

def g48p6 : Rule (edge g48) :=
  labelled_rule g48 g9 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @boundg9) (by exact @boundg28) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 16 :=
  ScoreSeed.by_scores ([g48p2, g48p1, g48p6] : List (Rule (edge g48))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g48) (E:=edge g49) (by decide) middle3 (by decide))

theorem boundg47 : Universal (edge g47) 18 :=
  combine_pieces g47 g48 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg48) (by exact @boundg24) (by decide) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g4 g47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg47) (by decide) (by decide)

theorem targetg42at30 : Universal (edge g42) 30 :=
  ScoreSeed.by_scores ([g42p1, g42p0] : List (Rule (edge g42))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g42) (E:=edge g43) (by decide) targetg42at30mid (by decide))

theorem fixed101s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g51) 11 1 false) 30 :=
  SingleCatalog.placed _ g42 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg42at30) (by decide)

def cell101s0 : ShortWindow.Cell := ⟨101,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 12 true (edge ForkSavingsGroup5.g51) 11
    ForkSavingsGroup5.site101Labels ForkSavingsGroup5.site101Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed101s0)⟩

def g53 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g54 : Edges 17 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (12,14), (13,12), (15,14), (16,14)]

def targetg53at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg53at30mid : PortOrder.Middle (edge g54) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g54) targetg53at30grade 30 12 17 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g54) (edge g2) targetg53at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g55 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg55 : Universal (edge g55) 18 :=
  combine_pieces g55 g48 g41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg48) (by exact @boundg41) (by decide) (by decide)

def g53p0 : Rule (edge g53) :=
  labelled_rule g53 g4 g55 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 16 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g57 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g58 : Edges 9 := [(0,1), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5)]

theorem boundg57 : Universal (edge g57) 10 :=
  LeafCertificates.relabel g57 g37 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg37) (by decide)

theorem boundg58 : Universal (edge g58) 11 :=
  LeafCertificates.relabel g58 PendantCorners07.g32 ([5, 4, 6, 7, 8, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PendantCorners07.boundg32) (by decide)

theorem boundg56 : Universal (edge g56) 18 :=
  combine_pieces g56 g57 g58 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg57) (by exact @boundg58) (by decide) (by decide)

def g53p1 : Rule (edge g53) :=
  labelled_rule g53 g56 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg56) (by exact @boundg4) (by decide) (by decide)

theorem targetg53at30 : Universal (edge g53) 30 :=
  ScoreSeed.by_scores ([g53p0, g53p1] : List (Rule (edge g53))).get 30 12 17 (by decide) (PortOrder.turn_middle (D:=edge g53) (E:=edge g54) (by decide) targetg53at30mid (by decide))

theorem fixed101s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g51) 11 1 true) 30 :=
  SingleCatalog.placed _ g53 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg53at30) (by decide)

def cell101s1 : ShortWindow.Cell := ⟨101,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 12 true (edge ForkSavingsGroup5.g51) 11
    ForkSavingsGroup5.site101Labels ForkSavingsGroup5.site101Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed101s1)⟩

def g59 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (7,10), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g60 : Edges 17 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7), (11,0), (11,12), (12,14), (13,12), (14,15), (14,16)]

def targetg59at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg59at30mid : PortOrder.Middle (edge g60) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g60) targetg59at30grade 30 12 16 {14}
    [(12,14,false,0), (11,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g60) (edge g2) targetg59at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g61 : Edges 16 := [(0,10), (1,2), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g62 : Edges 11 := [(0,5), (1,2), (1,3), (1,4), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g63 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg63 : Universal (edge g63) 6 :=
  LeafCertificates.relabel g63 g25 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg25) (by decide)

theorem boundg62 : Universal (edge g62) 12 :=
  combine_pieces g62 g63 g46 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg63) (by exact @boundg46) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 17 :=
  combine_pieces g61 g5 g62 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg5) (by exact @boundg62) (by decide) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g61 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg61) (by exact @boundg4) (by decide) (by decide)

def g64 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (6,9), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g65 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (6,9)]

def g66 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg66 : Universal (edge g66) 8 :=
  LeafCertificates.relabel g66 g5 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

noncomputable def a0roles : Fin 10 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 5)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g65) :=
  PortOrder.labelled g65 (PortOrder.four 0 5 3 0) (PortOrder.four 0 8 3 0) (PortOrder.four 0 8 8 0)
    (PortOrder.forests g4 g66 g9 g4) (PortOrder.four_bounds g4 g66 g9 g4 (by exact @boundg4) (by exact @boundg66) (by exact @boundg9) (by exact @boundg4))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g65.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g66 g9 g4) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge g65))).get ([a0] : List (PortOrder.Rule (edge g65))).get 18 9 (by decide) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 18 :=
  combine_pieces g64 g65 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg65) (by exact @boundg24) (by decide) (by decide)

def g59p0 : Rule (edge g59) :=
  labelled_rule g59 g4 g64 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg64) (by decide) (by decide)

theorem targetg59at30 : Universal (edge g59) 30 :=
  ScoreSeed.by_scores ([g59p1, g59p0] : List (Rule (edge g59))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g59) (E:=edge g60) (by decide) targetg59at30mid (by decide))

theorem fixed102s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g61) 11 1 false) 30 :=
  SingleCatalog.placed _ g59 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg59at30) (by decide)

def cell102s1 : ShortWindow.Cell := ⟨102,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g60) 12 false (edge ForkSavingsGroup5.g61) 11
    ForkSavingsGroup5.site102Labels ForkSavingsGroup5.site102Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed102s0)⟩

def g67 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g68 : Edges 17 := [(1,0), (1,12), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,0), (8,9), (10,9), (11,9), (12,14), (13,12), (14,15), (14,16)]

def targetg67at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg67at30mid : PortOrder.Middle (edge g68) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g68) targetg67at30grade 30 13 17 {14}
    [(12,14,false,0), (1,12,false,0), (0,1,true,0), (3,0,false,0), (8,0,false,0), (4,3,true,0), (9,8,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (2,1,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g68) (edge g2) targetg67at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g69 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g70 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g71 : Edges 4 := [(1,0), (1,2), (1,3)]

def g72 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg71 : Universal (edge g71) 6 :=
  LeafCertificates.relabel g71 g63 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg63) (by decide)

def g73 : Edges 4 := [(0,1), (2,0), (2,3)]

theorem boundg73 : Universal (edge g73) 4 :=
  LeafCertificates.relabel g73 PortPilot.g29 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g72p4 : Rule (edge g72) :=
  labelled_rule g72 g17 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg17) (by exact @boundg73) (by decide) (by decide)

def g74 : Edges 6 := [(0,1), (2,0), (2,3), (4,2), (5,4)]

def g75 : Edges 3 := [(0,1)]

theorem boundg75 : Universal (edge g75) 3 :=
  LeafCertificates.relabel g75 g21 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g20 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg20) (by exact @boundg75) (by decide) (by decide)

def g74p4 : Rule (edge g74) :=
  labelled_rule g74 g2 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg73) (by decide) (by decide)

def g76 : Edges 5 := [(0,1), (2,0), (2,3), (4,2)]

theorem boundg76 : Universal (edge g76) 5 :=
  LeafCertificates.relabel g76 PortPilot.g20 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g74p5 : Rule (edge g74) :=
  labelled_rule g74 g4 g76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg76) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 6 :=
  by_window ([g74p2, g74p4, g74p5] : List (Rule (edge g74))).get 6 0 3 (by decide) (by decide)

def g72p5 : Rule (edge g72) :=
  labelled_rule g72 g4 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg74) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 8 :=
  by_window ([g72p4, g72p5] : List (Rule (edge g72))).get 8 0 4 (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 12 :=
  combine_pieces g70 g71 g72 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg71) (by exact @boundg72) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 17 :=
  combine_pieces g69 g66 g70 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg66) (by exact @boundg70) (by decide) (by decide)

def g67p0 : Rule (edge g67) :=
  labelled_rule g67 g4 g69 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg4) (by exact @boundg69) (by decide) (by decide)

def g77 : Edges 15 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,11), (12,10), (13,12), (14,12)]

def g78 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9)]

def g79 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg79 : Universal (edge g79) 8 :=
  LeafCertificates.relabel g79 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

noncomputable def a1roles : Fin 10 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 5 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 5)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g78) :=
  PortOrder.labelled g78 (PortOrder.four 0 3 5 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 8 8 0)
    (PortOrder.forests g4 g9 g79 g4) (PortOrder.four_bounds g4 g9 g79 g4 (by exact @boundg4) (by exact @boundg9) (by exact @boundg79) (by exact @boundg4))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g9 g79 g4) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge g78))).get ([a1] : List (PortOrder.Rule (edge g78))).get 18 9 (by decide) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 18 :=
  combine_pieces g77 g78 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 6 (by exact @boundg78) (by exact @boundg8) (by decide) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g77 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 1 (by exact @boundg77) (by exact @boundg2) (by decide) (by decide)

def g80 : Edges 16 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g81 : Edges 12 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,1), (7,8), (9,7), (10,9), (11,9)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g81) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g81) middle4grade 20 9 10 {1}
    [(0,1,false,0), (7,1,false,0), (3,0,true,0), (8,7,true,0), (9,7,false,0), (4,3,false,0), (10,9,false,0), (5,4,true,0), (6,4,true,0), (11,9,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g81) (edge g2) middle4grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g4 g70 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg70) (by decide) (by decide)

def g82 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,6), (7,5), (8,7), (9,7)]

theorem boundg82 : Universal (edge g82) 11 :=
  LeafCertificates.relabel g82 PortBatch.g562 ([0, 1, 2, 3, 4, 6, 5, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg562) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g82 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg82) (by exact @boundg2) (by decide) (by decide)

def g83 : Edges 11 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,1), (6,7), (8,6), (9,8), (10,8)]

noncomputable def middle5grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g83) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g83) middle5grade 18 7 9 {6}
    [(1,6,true,0), (8,6,false,0), (0,1,false,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (10,8,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g83) (edge g2) middle5grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83p1 : Rule (edge g83) :=
  labelled_rule g83 g82 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg82) (by exact @boundg4) (by decide) (by decide)

def g84 : Edges 10 := [(0,1), (0,2), (5,1), (5,6), (7,5), (8,7), (9,7)]

def g85 : Edges 8 := [(0,1), (0,2), (3,1), (3,4), (5,3), (6,5), (7,5)]

def g86 : Edges 7 := [(0,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg86 : Universal (edge g86) 7 :=
  LeafCertificates.relabel g86 PortBatch.g257 ([5, 6, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g86 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg86) (by exact @boundg4) (by decide) (by decide)

def g87 : Edges 4 := [(0,1), (0,2)]

theorem boundg87 : Universal (edge g87) 4 :=
  LeafCertificates.relabel g87 PortBatch.g550 ([1, 2, 3, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g85p3 : Rule (edge g85) :=
  labelled_rule g85 g26 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg26) (by exact @boundg87) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 11 :=
  by_window ([g85p1, g85p3] : List (Rule (edge g85))).get 11 4 0 (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 11 :=
  combine_pieces g84 g85 g17 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg85) (by exact @boundg17) (by decide) (by decide)

def g83p3 : Rule (edge g83) :=
  labelled_rule g83 g4 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg84) (by decide) (by decide)

def g88 : Edges 7 := [(0,1), (0,2), (3,2), (3,4), (3,5)]

def g89 : Edges 6 := [(0,1), (0,2), (3,2), (3,4), (3,5)]

def g90 : Edges 5 := [(0,1), (0,2)]

theorem boundg90 : Universal (edge g90) 5 :=
  LeafCertificates.relabel g90 PendantCases.g701 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PendantCases.boundg701) (by decide)

def g89p3 : Rule (edge g89) :=
  labelled_rule g89 g4 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg90) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 10 :=
  by_window ([g89p3] : List (Rule (edge g89))).get 10 0 5 (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 10 :=
  combine_pieces g88 g89 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    10 1 (by exact @boundg89) (by exact @boundg2) (by decide) (by decide)

def g83p6 : Rule (edge g83) :=
  labelled_rule g83 g26 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg26) (by exact @boundg88) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 18 :=
  ScoreSeed.by_scores ([g83p1, g83p3, g83p6] : List (Rule (edge g83))).get 18 7 9 (by decide) middle5

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g83 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 0 (by exact @boundg83) (by exact @boundg4) (by decide) (by decide)

def g91 : Edges 8 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6)]

def g92 : Edges 7 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6)]

noncomputable def middle6grade : Fin 7 → ℕ := ([0, 0, 0, 0, 5, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g92) 11 5 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g92) middle6grade 11 5 5 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g92) (edge g2) middle6grade {4} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93 : Edges 6 := [(0,1), (3,2), (3,4), (3,5)]

theorem boundg93 : Universal (edge g93) 6 :=
  LeafCertificates.relabel g93 PortPilot.g39 ([5, 0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g92p0 : Rule (edge g92) :=
  labelled_rule g92 g4 g93 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg93) (by decide) (by decide)

def g94 : Edges 6 := [(0,1), (1,2), (3,4), (3,5)]

theorem boundg94 : Universal (edge g94) 6 :=
  LeafCertificates.relabel g94 PortBatch.g105 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

def g92p3 : Rule (edge g92) :=
  labelled_rule g92 g94 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg94) (by exact @boundg4) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 11 :=
  ScoreSeed.by_scores ([g92p0, g92p3] : List (Rule (edge g92))).get 11 5 5 (by decide) middle6

theorem boundg91 : Universal (edge g91) 11 :=
  combine_pieces g91 g92 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    11 1 (by exact @boundg92) (by exact @boundg2) (by decide) (by decide)

def g81p7 : Rule (edge g81) :=
  labelled_rule g81 g26 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg26) (by exact @boundg91) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 20 :=
  ScoreSeed.by_scores ([g81p0, g81p1, g81p2, g81p7] : List (Rule (edge g81))).get 20 9 10 (by decide) middle4

theorem boundg80 : Universal (edge g80) 20 :=
  combine_pieces g80 g81 g63 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @boundg81) (by exact @boundg63) (by decide) (by decide)

def g67p3 : Rule (edge g67) :=
  labelled_rule g67 g80 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg80) (by exact @boundg4) (by decide) (by decide)

theorem targetg67at30 : Universal (edge g67) 30 :=
  ScoreSeed.by_scores ([g67p0, g67p1, g67p3] : List (Rule (edge g67))).get 30 12 16 (by decide) (PortOrder.turn_middle (D:=edge g67) (E:=edge g68) (by decide) targetg67at30mid (by decide))

theorem fixed103s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g66) 1 1 false) 30 :=
  SingleCatalog.placed _ g67 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg67at30) (by decide)

def cell103s1 : ShortWindow.Cell := ⟨103,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g65) 2 false (edge ForkSavingsGroup5.g66) 1
    ForkSavingsGroup5.site103Labels ForkSavingsGroup5.site103Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed103s0)⟩

def g95 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g96 : Edges 17 := [(1,0), (1,12), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,0), (9,8), (9,10), (9,11), (12,14), (13,12), (14,15), (14,16)]

def targetg95at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg95at30mid : PortOrder.Middle (edge g96) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g96) targetg95at30grade 30 13 17 {14}
    [(12,14,false,0), (1,12,false,0), (13,12,false,0), (0,1,true,0), (3,0,false,0), (8,0,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,true,0), (11,9,true,0), (2,1,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g96) (edge g2) targetg95at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g97 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g98 : Edges 11 := [(0,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g99 : Edges 4 := [(0,1), (2,1), (3,1)]

theorem boundg99 : Universal (edge g99) 6 :=
  LeafCertificates.relabel g99 g71 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg71) (by decide)

theorem boundg98 : Universal (edge g98) 12 :=
  combine_pieces g98 g99 g72 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg99) (by exact @boundg72) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 17 :=
  combine_pieces g97 g66 g98 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg66) (by exact @boundg98) (by decide) (by decide)

def g95p0 : Rule (edge g95) :=
  labelled_rule g95 g4 g97 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg4) (by exact @boundg97) (by decide) (by decide)

def g100 : Edges 16 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g101 : Edges 12 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g101p0 : Rule (edge g101) :=
  labelled_rule g101 g4 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg98) (by decide) (by decide)

def g102 : Edges 8 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

def g103 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

def g104 : Edges 6 := [(0,1), (2,3), (4,3), (5,3)]

theorem boundg104 : Universal (edge g104) 6 :=
  LeafCertificates.relabel g104 g93 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg93) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g4 g104 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg104) (by decide) (by decide)

def g105 : Edges 3 := [(0,1), (1,2)]

theorem boundg105 : Universal (edge g105) 3 :=
  LeafCertificates.relabel g105 PortPilot.g22 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g103p3 : Rule (edge g103) :=
  labelled_rule g103 g105 g26 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    3 4 (by exact @boundg105) (by exact @boundg26) (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 9 :=
  by_window ([g103p0, g103p3] : List (Rule (edge g103))).get 9 0 4 (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 9 :=
  combine_pieces g102 g103 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg103) (by exact @boundg2) (by decide) (by decide)

def g101p7 : Rule (edge g101) :=
  labelled_rule g101 g26 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg26) (by exact @boundg102) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 18 :=
  by_window ([g101p0, g101p7] : List (Rule (edge g101))).get 18 0 9 (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 18 :=
  combine_pieces g100 g101 g63 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg101) (by exact @boundg63) (by decide) (by decide)

def g95p3 : Rule (edge g95) :=
  labelled_rule g95 g100 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg100) (by exact @boundg4) (by decide) (by decide)

theorem targetg95at30 : Universal (edge g95) 30 :=
  ScoreSeed.by_scores ([g95p0, g95p3] : List (Rule (edge g95))).get 30 12 16 (by decide) (PortOrder.turn_middle (D:=edge g95) (E:=edge g96) (by decide) targetg95at30mid (by decide))

theorem fixed104s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g69) 1 1 false) 30 :=
  SingleCatalog.placed _ g95 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg95at30) (by decide)

def cell104s1 : ShortWindow.Cell := ⟨104,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g68) 2 false (edge ForkSavingsGroup5.g69) 1
    ForkSavingsGroup5.site104Labels ForkSavingsGroup5.site104Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed104s0)⟩

def g106 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (12,13), (14,12), (15,14), (16,14)]

def g107 : Edges 17 := [(1,0), (1,12), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (8,11), (12,14), (13,12), (14,15), (14,16)]

def targetg106at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg106at30mid : PortOrder.Middle (edge g107) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g107) targetg106at30grade 30 13 17 {14}
    [(12,14,false,0), (1,12,false,0), (13,12,false,0), (0,1,true,0), (3,0,false,0), (8,0,false,0), (4,3,true,0), (9,8,true,0), (10,8,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (11,8,true,0), (2,1,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g107) (edge g2) targetg106at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g108 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

theorem boundg108 : Universal (edge g108) 17 :=
  LeafCertificates.relabel g108 g97 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @boundg97) (by decide)

def g106p0 : Rule (edge g106) :=
  labelled_rule g106 g4 g108 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg4) (by exact @boundg108) (by decide) (by decide)

def g109 : Edges 15 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6), (10,11), (12,10), (13,12), (14,12)]

def g110 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6)]

theorem boundg110 : Universal (edge g110) 18 :=
  LeafCertificates.relabel g110 g65 ([1, 0, 6, 7, 8, 9, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg65) (by decide)

theorem boundg109 : Universal (edge g109) 18 :=
  combine_pieces g109 g110 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 6 (by exact @boundg110) (by exact @boundg8) (by decide) (by decide)

def g106p1 : Rule (edge g106) :=
  labelled_rule g106 g109 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 1 (by exact @boundg109) (by exact @boundg2) (by decide) (by decide)

def g111 : Edges 16 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g112 : Edges 12 := [(0,1), (0,3), (1,2), (4,3), (5,3), (6,3), (7,1), (7,8), (9,7), (10,9), (11,9)]

noncomputable def middle7grade : Fin 12 → ℕ := ([0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g112) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g112) middle7grade 20 9 10 {3}
    [(0,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,0,true,0), (7,1,false,0), (8,7,true,0), (9,7,false,0), (10,9,false,0), (11,9,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g112) (edge g2) middle7grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113 : Edges 11 := [(0,1), (1,2), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g114 : Edges 8 := [(0,1), (1,2), (3,1), (3,4), (5,3), (6,5), (7,5)]

def g115 : Edges 5 := [(0,1), (1,2), (3,1), (3,4)]

theorem boundg115 : Universal (edge g115) 5 :=
  LeafCertificates.relabel g115 g22 ([3, 2, 4, 0, 1]).get true (by decide) (by decide) (by exact @boundg22) (by decide)

def g114p5 : Rule (edge g114) :=
  labelled_rule g114 g17 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg17) (by exact @boundg115) (by decide) (by decide)

def g114p0 : Rule (edge g114) :=
  labelled_rule g114 g4 g72 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg72) (by decide) (by decide)

theorem boundg114 : Universal (edge g114) 10 :=
  by_window ([g114p5, g114p0] : List (Rule (edge g114))).get 10 0 5 (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 11 :=
  combine_pieces g113 g114 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg114) (by exact @boundg9) (by decide) (by decide)

def g112p3 : Rule (edge g112) :=
  labelled_rule g112 g113 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg113) (by exact @boundg4) (by decide) (by decide)

def g116 : Edges 11 := [(0,1), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (9,8), (10,8)]

theorem boundg116 : Universal (edge g116) 12 :=
  LeafCertificates.relabel g116 g98 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg98) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g4 g116 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

def g117 : Edges 8 := [(0,1), (0,3), (1,2), (4,3), (5,3), (6,3)]

def g118 : Edges 7 := [(0,1), (0,3), (1,2), (4,3), (5,3), (6,3)]

theorem boundg118 : Universal (edge g118) 11 :=
  LeafCertificates.relabel g118 PortBatch.g623 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg117 : Universal (edge g117) 11 :=
  combine_pieces g117 g118 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    11 1 (by exact @boundg118) (by exact @boundg2) (by decide) (by decide)

def g112p7 : Rule (edge g112) :=
  labelled_rule g112 g26 g117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg26) (by exact @boundg117) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 20 :=
  ScoreSeed.by_scores ([g112p3, g112p0, g112p7] : List (Rule (edge g112))).get 20 9 10 (by decide) middle7

theorem boundg111 : Universal (edge g111) 20 :=
  combine_pieces g111 g112 g63 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @boundg112) (by exact @boundg63) (by decide) (by decide)

def g106p3 : Rule (edge g106) :=
  labelled_rule g106 g111 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg111) (by exact @boundg4) (by decide) (by decide)

theorem targetg106at30 : Universal (edge g106) 30 :=
  ScoreSeed.by_scores ([g106p0, g106p1, g106p3] : List (Rule (edge g106))).get 30 12 16 (by decide) (PortOrder.turn_middle (D:=edge g106) (E:=edge g107) (by decide) targetg106at30mid (by decide))

theorem fixed105s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g77) 1 1 false) 30 :=
  SingleCatalog.placed _ g106 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg106at30) (by decide)

def cell105s1 : ShortWindow.Cell := ⟨105,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g76) 2 false (edge ForkSavingsGroup5.g77) 1
    ForkSavingsGroup5.site105Labels ForkSavingsGroup5.site105Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed105s0)⟩

def g119 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (12,13), (14,12), (15,14), (16,14)]

def targetg119at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg119at30mid : PortOrder.Middle (edge g119) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g119) targetg119at30grade 30 14 16 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (8,0,true,0), (12,1,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (14,12,false,0), (15,14,false,0), (16,14,false,0), (13,12,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g119) (edge g2) targetg119at30grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g120 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

theorem boundg120 : Universal (edge g120) 17 :=
  LeafCertificates.relabel g120 g69 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @boundg69) (by decide)

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g4 g120 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg4) (by exact @boundg120) (by decide) (by decide)

def g121 : Edges 15 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,11), (12,10), (13,12), (14,12)]

theorem boundg49 : Universal (edge g49) 16 :=
  LeafCertificates.relabel g49 g48 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg121 : Universal (edge g121) 16 :=
  combine_pieces g121 g49 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @boundg49) (by exact @boundg8) (by decide) (by decide)

def g119p1 : Rule (edge g119) :=
  labelled_rule g119 g121 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 1 (by exact @boundg121) (by exact @boundg2) (by decide) (by decide)

def g122 : Edges 16 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g123 : Edges 12 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g124 : Edges 11 := [(0,1), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

theorem boundg124 : Universal (edge g124) 12 :=
  LeafCertificates.relabel g124 g70 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg70) (by decide)

def g123p0 : Rule (edge g123) :=
  labelled_rule g123 g4 g124 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg124) (by decide) (by decide)

def g125 : Edges 8 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6)]

def g126 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6)]

theorem boundg126 : Universal (edge g126) 9 :=
  LeafCertificates.relabel g126 PortBatch.g287 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg125 : Universal (edge g125) 9 :=
  combine_pieces g125 g126 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg126) (by exact @boundg2) (by decide) (by decide)

def g123p7 : Rule (edge g123) :=
  labelled_rule g123 g26 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg26) (by exact @boundg125) (by decide) (by decide)

theorem boundg123 : Universal (edge g123) 18 :=
  by_window ([g123p0, g123p7] : List (Rule (edge g123))).get 18 0 9 (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 18 :=
  combine_pieces g122 g123 g63 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg123) (by exact @boundg63) (by decide) (by decide)

def g119p3 : Rule (edge g119) :=
  labelled_rule g119 g122 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg122) (by exact @boundg4) (by decide) (by decide)

theorem targetg119at30 : Universal (edge g119) 30 :=
  ScoreSeed.by_scores ([g119p0, g119p1, g119p3] : List (Rule (edge g119))).get 30 14 16 (by decide) targetg119at30mid

theorem fixed106s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g82) 1 1 false) 30 :=
  SingleCatalog.placed _ g119 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg119at30) (by decide)

def cell106s1 : ShortWindow.Cell := ⟨106,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 2 false (edge ForkSavingsGroup5.g82) 1
    ForkSavingsGroup5.site106Labels ForkSavingsGroup5.site106Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed106s0)⟩

def g127 : Edges 17 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (12,13), (14,12), (14,15), (14,16)]

def targetg127at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg127at30mid : PortOrder.Middle (edge g127) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g127) targetg127at30grade 30 13 17 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (3,0,true,0), (12,1,false,0), (4,3,false,0), (14,12,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (2,1,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g127) (edge g2) targetg127at30grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g128 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g129 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (4,5), (4,6)]

def g130 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8)]

def g131 : Edges 6 := [(0,1), (2,0), (2,3)]

theorem boundg131 : Universal (edge g131) 6 :=
  LeafCertificates.relabel g131 PortBatch.g111 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g129p4 : Rule (edge g129) :=
  labelled_rule g129 g4 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg131) (by decide) (by decide)

def g129p2 : Rule (edge g129) :=
  labelled_rule g129 g39 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg39) (by exact @boundg75) (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 10 :=
  by_window ([g129p4, g129p2] : List (Rule (edge g129))).get 10 0 3 (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 11 :=
  LeafCertificates.relabel g130 g58 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @boundg58) (by decide)

theorem boundg128 : Universal (edge g128) 18 :=
  combine_pieces g128 g129 g130 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg129) (by exact @boundg130) (by decide) (by decide)

def g127p0 : Rule (edge g127) :=
  labelled_rule g127 g4 g128 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg128) (by decide) (by decide)

def g132 : Edges 15 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,11), (12,10), (12,13), (12,14)]

theorem boundg132 : Universal (edge g132) 17 :=
  combine_pieces g132 g49 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 7 (by exact @boundg49) (by exact @boundg33) (by decide) (by decide)

def g127p1 : Rule (edge g127) :=
  labelled_rule g127 g132 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg132) (by exact @boundg2) (by decide) (by decide)

def g133 : Edges 16 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g134 : Edges 12 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1), (7,8), (9,7), (9,10), (9,11)]

def g135 : Edges 11 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1), (7,8)]

def g136 : Edges 9 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1), (7,8)]

def g137 : Edges 7 := [(0,1), (1,2), (1,3), (1,4), (5,6)]

theorem boundg137 : Universal (edge g137) 7 :=
  LeafCertificates.relabel g137 PortPilot.g9 ([5, 1, 2, 3, 4, 6, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g136p1 : Rule (edge g136) :=
  labelled_rule g136 g137 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg137) (by exact @boundg2) (by decide) (by decide)

def g136p3 : Rule (edge g136) :=
  labelled_rule g136 g115 g9 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4]).get
    5 3 (by exact @boundg115) (by exact @boundg9) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 11 :=
  by_window ([g136p1, g136p3] : List (Rule (edge g136))).get 11 5 1 (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 11 :=
  combine_pieces g135 g136 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg136) (by exact @boundg17) (by decide) (by decide)

def g134p9 : Rule (edge g134) :=
  labelled_rule g134 g4 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg135) (by decide) (by decide)

def g134p7 : Rule (edge g134) :=
  labelled_rule g134 g39 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg39) (by exact @boundg125) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 18 :=
  by_window ([g134p9, g134p7] : List (Rule (edge g134))).get 18 0 9 (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 18 :=
  combine_pieces g133 g134 g63 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg134) (by exact @boundg63) (by decide) (by decide)

def g127p3 : Rule (edge g127) :=
  labelled_rule g127 g133 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg133) (by exact @boundg4) (by decide) (by decide)

theorem targetg127at30 : Universal (edge g127) 30 :=
  ScoreSeed.by_scores ([g127p0, g127p1, g127p3] : List (Rule (edge g127))).get 30 13 17 (by decide) targetg127at30mid

theorem fixed106s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g82) 1 1 true) 30 :=
  SingleCatalog.placed _ g127 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg127at30) (by decide)

def cell106s0 : ShortWindow.Cell := ⟨106,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 2 false (edge ForkSavingsGroup5.g82) 1
    ForkSavingsGroup5.site106Labels ForkSavingsGroup5.site106Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed106s1)⟩

def g138 : Edges 17 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def targetg138at30grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg138at30mid : PortOrder.Middle (edge g138) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g138) targetg138at30grade 30 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,false,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,14,false,0), (16,14,false,0), (13,12,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g138) (edge g2) targetg138at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g139 : Edges 16 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (14,13), (15,13)]

def g140 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,6), (9,8), (10,8)]

def g141 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg141 : Universal (edge g141) 8 :=
  LeafCertificates.relabel g141 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg140 : Universal (edge g140) 12 :=
  combine_pieces g140 g141 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg141) (by exact @boundg8) (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 17 :=
  combine_pieces g139 g5 g140 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg5) (by exact @boundg140) (by decide) (by decide)

def g138p0 : Rule (edge g138) :=
  labelled_rule g138 g139 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg139) (by exact @boundg4) (by decide) (by decide)

def g142 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g143 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g144 : Edges 10 := [(1,2), (1,3), (1,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

theorem boundg144 : Universal (edge g144) 12 :=
  LeafCertificates.relabel g144 g23 ([8, 1, 2, 3, 4, 7, 9, 5, 0, 6]).get true (by decide) (by decide) (by exact @boundg23) (by decide)

def g143p1 : Rule (edge g143) :=
  labelled_rule g143 g2 g144 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg2) (by exact @boundg144) (by decide) (by decide)

def g145 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

def g146 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg146 : Universal (edge g146) 9 :=
  LeafCertificates.relabel g146 PendantCorners07.g48 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

theorem boundg145 : Universal (edge g145) 9 :=
  combine_pieces g145 g146 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg146) (by exact @boundg2) (by decide) (by decide)

def g143p7 : Rule (edge g143) :=
  labelled_rule g143 g26 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg26) (by exact @boundg145) (by decide) (by decide)

def g147 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g147p1 : Rule (edge g147) :=
  labelled_rule g147 g4 g144 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg144) (by decide) (by decide)

def g148 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

def g149 : Edges 6 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

theorem boundg149 : Universal (edge g149) 8 :=
  LeafCertificates.relabel g149 g51 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg51) (by decide)

theorem boundg148 : Universal (edge g148) 8 :=
  combine_pieces g148 g149 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @boundg149) (by exact @boundg2) (by decide) (by decide)

def g147p6 : Rule (edge g147) :=
  labelled_rule g147 g26 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg26) (by exact @boundg148) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 16 :=
  by_window ([g147p1, g147p6] : List (Rule (edge g147))).get 16 0 8 (by decide) (by decide)

def g143p6 : Rule (edge g143) :=
  labelled_rule g143 g4 g147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg147) (by decide) (by decide)

theorem boundg143 : Universal (edge g143) 18 :=
  by_window ([g143p1, g143p7, g143p6] : List (Rule (edge g143))).get 18 0 9 (by decide) (by decide)

theorem boundg142 : Universal (edge g142) 18 :=
  combine_pieces g142 g143 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg143) (by exact @boundg25) (by decide) (by decide)

def g138p7 : Rule (edge g138) :=
  labelled_rule g138 g4 g142 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg142) (by decide) (by decide)

theorem targetg138at30 : Universal (edge g138) 30 :=
  ScoreSeed.by_scores ([g138p0, g138p7] : List (Rule (edge g138))).get 30 13 17 (by decide) targetg138at30mid

theorem fixed107s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g86) 0 1 false) 30 :=
  SingleCatalog.placed _ g138 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg138at30) (by decide)

def cell107s0 : ShortWindow.Cell := ⟨107,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 12 true (edge ForkSavingsGroup5.g86) 0
    ForkSavingsGroup5.site107Labels ForkSavingsGroup5.site107Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed107s0)⟩

def g150 : Edges 17 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def targetg150at30grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg150at30mid : PortOrder.Middle (edge g150) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g150) targetg150at30grade 30 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g150) (edge g2) targetg150at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g151 : Edges 16 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g152 : Edges 11 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,6), (8,9), (8,10)]

theorem boundg152 : Universal (edge g152) 13 :=
  combine_pieces g152 g141 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg141) (by exact @boundg33) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 18 :=
  combine_pieces g151 g5 g152 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg5) (by exact @boundg152) (by decide) (by decide)

def g150p0 : Rule (edge g150) :=
  labelled_rule g150 g151 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg151) (by exact @boundg4) (by decide) (by decide)

def g153 : Edges 16 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g154 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g155 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8)]

def g156 : Edges 9 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8)]

def g157 : Edges 8 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7)]

theorem boundg157 : Universal (edge g157) 8 :=
  combine_pieces g157 g141 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg141) (by exact @boundg10) (by decide) (by decide)

def g156p0 : Rule (edge g156) :=
  labelled_rule g156 g157 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg157) (by exact @boundg4) (by decide) (by decide)

def g158 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg158 : Universal (edge g158) 5 :=
  PortSmall.certified g158 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([4, 3, 2, 0, 1]).get, ([0, 2, 1, 3, 4]).get, ([1, 4, 3, 0, 2]).get, ([4, 3, 0, 1, 2]).get, ([2, 0, 3, 1, 4]).get, ([1, 0, 2, 3, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g156p2 : Rule (edge g156) :=
  labelled_rule g156 g158 g9 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg158) (by exact @boundg9) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 11 :=
  by_window ([g156p0, g156p2] : List (Rule (edge g156))).get 11 5 0 (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 11 :=
  combine_pieces g155 g156 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg156) (by exact @boundg17) (by decide) (by decide)

def g154p9 : Rule (edge g154) :=
  labelled_rule g154 g4 g155 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg155) (by decide) (by decide)

def g154p7 : Rule (edge g154) :=
  labelled_rule g154 g39 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg39) (by exact @boundg145) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 18 :=
  by_window ([g154p9, g154p7] : List (Rule (edge g154))).get 18 0 9 (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 18 :=
  combine_pieces g153 g154 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @boundg154) (by exact @boundg25) (by decide) (by decide)

def g150p7 : Rule (edge g150) :=
  labelled_rule g150 g4 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg153) (by decide) (by decide)

theorem targetg150at30 : Universal (edge g150) 30 :=
  ScoreSeed.by_scores ([g150p0, g150p7] : List (Rule (edge g150))).get 30 12 17 (by decide) targetg150at30mid

theorem fixed107s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g86) 0 1 true) 30 :=
  SingleCatalog.placed _ g150 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg150at30) (by decide)

def cell107s1 : ShortWindow.Cell := ⟨107,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 12 true (edge ForkSavingsGroup5.g86) 0
    ForkSavingsGroup5.site107Labels ForkSavingsGroup5.site107Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed107s1)⟩

def g159 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g160 : Edges 17 := [(0,1), (0,7), (0,12), (1,6), (2,1), (2,3), (2,4), (2,5), (8,7), (8,9), (8,10), (8,11), (12,14), (13,12), (14,15), (14,16)]

def targetg159at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg159at30mid : PortOrder.Middle (edge g160) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g160) targetg159at30grade 30 12 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (13,12,false,0), (6,1,true,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g160) (edge g2) targetg159at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g161 : Edges 16 := [(0,1), (2,1), (3,1), (4,1), (5,0), (6,7), (8,7), (9,7), (10,7), (11,12), (13,11), (14,13), (15,13)]

def g162 : Edges 6 := [(0,1), (2,1), (3,1), (4,1), (5,0)]

def g163 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,5), (8,7), (9,7)]

theorem boundg162 : Universal (edge g162) 10 :=
  LeafCertificates.relabel g162 PendantCases.g744 ([1, 0, 3, 4, 5, 2]).get true (by decide) (by decide) (by exact @PendantCases.boundg744) (by decide)

theorem boundg163 : Universal (edge g163) 11 :=
  combine_pieces g163 g5 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg5) (by exact @boundg8) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 17 :=
  combine_pieces g161 g162 g163 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 11 (by exact @boundg162) (by exact @boundg163) (by decide) (by decide)

def g159p0 : Rule (edge g159) :=
  labelled_rule g159 g161 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg161) (by exact @boundg4) (by decide) (by decide)

def g164 : Edges 15 := [(2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (10,0), (10,11), (12,10), (13,12), (14,12)]

theorem boundg164 : Universal (edge g164) 18 :=
  combine_pieces g164 g13 g25 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg13) (by exact @boundg25) (by decide) (by decide)

def g159p1 : Rule (edge g159) :=
  labelled_rule g159 g2 g164 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @boundg2) (by exact @boundg164) (by decide) (by decide)

def g165 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g166 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (9,7), (10,9), (11,9)]

noncomputable def middle8grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g166) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g166) middle8grade 19 8 9 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,7,false,0), (10,9,false,0), (11,9,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g166) (edge g2) middle8grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g167 : Edges 11 := [(1,0), (5,1), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g168 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g168p5 : Rule (edge g168) :=
  labelled_rule g168 g17 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg17) (by exact @boundg158) (by decide) (by decide)

def g168p2 : Rule (edge g168) :=
  labelled_rule g168 g4 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg16) (by decide) (by decide)

theorem boundg168 : Universal (edge g168) 10 :=
  by_window ([g168p5, g168p2] : List (Rule (edge g168))).get 10 0 5 (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 11 :=
  combine_pieces g167 g168 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg168) (by exact @boundg9) (by decide) (by decide)

def g166p2 : Rule (edge g166) :=
  labelled_rule g166 g167 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg167) (by exact @boundg4) (by decide) (by decide)

def g166p1 : Rule (edge g166) :=
  labelled_rule g166 g2 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg2) (by exact @boundg23) (by decide) (by decide)

def g169 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

def g170 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

theorem boundg170 : Universal (edge g170) 10 :=
  LeafCertificates.relabel g170 PortBatch.g898 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

theorem boundg169 : Universal (edge g169) 10 :=
  combine_pieces g169 g170 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg170) (by exact @boundg2) (by decide) (by decide)

def g166p7 : Rule (edge g166) :=
  labelled_rule g166 g26 g169 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg26) (by exact @boundg169) (by decide) (by decide)

def g171 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,1), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g172 : Edges 9 := [(2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg172 : Universal (edge g172) 10 :=
  combine_pieces g172 g24 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg24) (by exact @boundg26) (by decide) (by decide)

def g171p1 : Rule (edge g171) :=
  labelled_rule g171 g2 g172 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg2) (by exact @boundg172) (by decide) (by decide)

def g173 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,1)]

theorem boundg173 : Universal (edge g173) 8 :=
  LeafCertificates.relabel g173 PortBatch.g946 ([4, 0, 1, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg946) (by decide)

def g171p6 : Rule (edge g171) :=
  labelled_rule g171 g26 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg26) (by exact @boundg173) (by decide) (by decide)

def g174 : Edges 10 := [(1,0), (1,2), (3,2), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g175 : Edges 8 := [(2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg175 : Universal (edge g175) 8 :=
  combine_pieces g175 g24 g20 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg24) (by exact @boundg20) (by decide) (by decide)

def g174p1 : Rule (edge g174) :=
  labelled_rule g174 g2 g175 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg175) (by decide) (by decide)

def g176 : Edges 6 := [(1,0), (1,2), (3,2), (4,1)]

theorem boundg176 : Universal (edge g176) 6 :=
  LeafCertificates.relabel g176 PortBatch.g482 ([3, 0, 1, 2, 5, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg482) (by decide)

def g174p5 : Rule (edge g174) :=
  labelled_rule g174 g26 g176 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg26) (by exact @boundg176) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 13 :=
  by_window ([g174p1, g174p5] : List (Rule (edge g174))).get 13 1 6 (by decide) (by decide)

def g171p3 : Rule (edge g171) :=
  labelled_rule g171 g4 g174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg174) (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 16 :=
  by_window ([g171p1, g171p6, g171p3] : List (Rule (edge g171))).get 16 0 8 (by decide) (by decide)

def g166p3 : Rule (edge g166) :=
  labelled_rule g166 g4 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg171) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 19 :=
  ScoreSeed.by_scores ([g166p2, g166p1, g166p7, g166p3] : List (Rule (edge g166))).get 19 8 9 (by decide) middle8

theorem boundg165 : Universal (edge g165) 19 :=
  combine_pieces g165 g166 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @boundg166) (by exact @boundg25) (by decide) (by decide)

def g159p7 : Rule (edge g159) :=
  labelled_rule g159 g4 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg4) (by exact @boundg165) (by decide) (by decide)

theorem targetg159at30 : Universal (edge g159) 30 :=
  ScoreSeed.by_scores ([g159p0, g159p1, g159p7] : List (Rule (edge g159))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g159) (E:=edge g160) (by decide) targetg159at30mid (by decide))

theorem fixed108s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g1) 0 1 false) 30 :=
  SingleCatalog.placed _ g159 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg159at30) (by decide)

def cell108s0 : ShortWindow.Cell := ⟨108,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g0) 12 true (edge ForkSavingsGroup6.g1) 0
    ForkSavingsGroup6.site108Labels ForkSavingsGroup6.site108Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed108s0)⟩

def g177 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g178 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (6,5), (6,7), (8,9), (8,10), (8,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle9grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g178) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g178) middle9grade 30 10 16 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g178) (edge g2) middle9grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g179 : Edges 16 := [(0,1), (2,1), (3,1), (4,5), (6,5), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g180 : Edges 12 := [(0,1), (2,1), (4,3), (5,3), (6,3), (7,8), (9,7), (9,10), (9,11)]

def g181 : Edges 8 := [(0,1), (2,1), (3,4), (5,3), (5,6), (5,7)]

def g182 : Edges 3 := [(0,1), (2,1)]

theorem boundg182 : Universal (edge g182) 4 :=
  LeafCertificates.relabel g182 g39 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg39) (by decide)

theorem boundg181 : Universal (edge g181) 9 :=
  combine_pieces g181 g33 g182 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg33) (by exact @boundg182) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 13 :=
  combine_pieces g180 g25 g181 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg25) (by exact @boundg181) (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 17 :=
  combine_pieces g179 g99 g180 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg99) (by exact @boundg180) (by decide) (by decide)

def g177p0 : Rule (edge g177) :=
  labelled_rule g177 g179 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg179) (by exact @boundg4) (by decide) (by decide)

def g183 : Edges 16 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g184 : Edges 13 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g185 : Edges 12 := [(2,1), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g186 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g187 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

def g188 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg188 : Universal (edge g188) 10 :=
  LeafCertificates.relabel g188 PendantCases.g35 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

theorem boundg187 : Universal (edge g187) 10 :=
  combine_pieces g187 g188 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg188) (by exact @boundg17) (by decide) (by decide)

def g186p7 : Rule (edge g186) :=
  labelled_rule g186 g4 g187 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg187) (by decide) (by decide)

def g189 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg189 : Universal (edge g189) 7 :=
  LeafCertificates.relabel g189 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g186p5 : Rule (edge g186) :=
  labelled_rule g186 g39 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg39) (by exact @boundg189) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 14 :=
  by_window ([g186p7, g186p5] : List (Rule (edge g186))).get 14 0 7 (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 14 :=
  combine_pieces g185 g186 g20 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg186) (by exact @boundg20) (by decide) (by decide)

def g184p1 : Rule (edge g184) :=
  labelled_rule g184 g4 g185 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg185) (by decide) (by decide)

def g190 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4)]

def g191 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4)]

def g192 : Edges 7 := [(2,1), (3,0), (4,3), (5,3), (6,3)]

theorem boundg192 : Universal (edge g192) 7 :=
  LeafCertificates.relabel g192 g137 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg137) (by decide)

def g191p1 : Rule (edge g191) :=
  labelled_rule g191 g4 g192 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg192) (by decide) (by decide)

def g193 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg193 : Universal (edge g193) 4 :=
  LeafCertificates.relabel g193 g18 ([3, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg18) (by decide)

def g191p4 : Rule (edge g191) :=
  labelled_rule g191 g9 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg9) (by exact @boundg193) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 10 :=
  by_window ([g191p1, g191p4] : List (Rule (edge g191))).get 10 0 4 (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 10 :=
  combine_pieces g190 g191 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @boundg191) (by exact @boundg2) (by decide) (by decide)

def g184p8 : Rule (edge g184) :=
  labelled_rule g184 g39 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg39) (by exact @boundg190) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 20 :=
  by_window ([g184p1, g184p8] : List (Rule (edge g184))).get 20 0 10 (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 20 :=
  combine_pieces g183 g184 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 4 (by exact @boundg184) (by exact @boundg26) (by decide) (by decide)

def g177p1 : Rule (edge g177) :=
  labelled_rule g177 g4 g183 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg183) (by decide) (by decide)

theorem proofr110s1 : Universal (edge g177) 30 :=
  ScoreSeed.by_scores ([g177p0, g177p1] : List (Rule (edge g177))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g177) (E:=edge g178) (by decide) middle9 (by decide))

theorem fixed110s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g38) 0 1 true) 30 :=
  SingleCatalog.placed _ g177 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr110s1) (by decide)

def cell110s1 : ShortWindow.Cell := ⟨110,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g37) 8 true (edge ForkSavingsGroup6.g38) 0
    ForkSavingsGroup6.site110Labels ForkSavingsGroup6.site110Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed110s1)⟩

theorem fixed111s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g38) 0 1 true) 30 :=
  SingleCatalog.placed _ g177 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr110s1) (by decide)

def cell111s1 : ShortWindow.Cell := ⟨111,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g37) 12 true (edge ForkSavingsGroup6.g38) 0
    ForkSavingsGroup6.site111Labels ForkSavingsGroup6.site111Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed111s1)⟩

def g194 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g195 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (9,8), (10,8), (11,8), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle10grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g195) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g195) middle10grade 30 8 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (7,6,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g195) (edge g2) middle10grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g196 : Edges 16 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (7,9), (7,10), (11,12), (13,11), (14,13), (15,13)]

def g197 : Edges 12 := [(1,0), (1,2), (3,4), (3,5), (3,6), (7,8), (9,7), (10,9), (11,9)]

def g198 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (6,5), (7,5)]

def g199 : Edges 3 := [(1,0), (1,2)]

theorem boundg199 : Universal (edge g199) 4 :=
  LeafCertificates.relabel g199 g182 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg182) (by decide)

theorem boundg198 : Universal (edge g198) 9 :=
  combine_pieces g198 g199 g8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg199) (by exact @boundg8) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 13 :=
  combine_pieces g197 g63 g198 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg63) (by exact @boundg198) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 17 :=
  combine_pieces g196 g99 g197 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg99) (by exact @boundg197) (by decide) (by decide)

def g194p0 : Rule (edge g194) :=
  labelled_rule g194 g196 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg196) (by exact @boundg4) (by decide) (by decide)

def g200 : Edges 16 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (7,8), (7,9), (7,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g201 : Edges 13 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

noncomputable def middle11grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g201) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g201) middle11grade 22 9 11 {8}
    [(0,8,true,0), (10,8,false,0), (1,0,false,0), (4,0,false,0), (2,1,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g201) (edge g2) middle11grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g202 : Edges 12 := [(1,0), (2,1), (2,3), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g203 : Edges 9 := [(1,0), (2,1), (2,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g204 : Edges 8 := [(1,0), (3,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg204 : Universal (edge g204) 8 :=
  combine_pieces g204 g16 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg16) (by exact @boundg2) (by decide) (by decide)

def g203p2 : Rule (edge g203) :=
  labelled_rule g203 g4 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg204) (by decide) (by decide)

def g205 : Edges 5 := [(1,0), (2,1), (2,3)]

theorem boundg205 : Universal (edge g205) 5 :=
  LeafCertificates.relabel g205 PortBatch.g518 ([3, 0, 1, 2, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g203p4 : Rule (edge g203) :=
  labelled_rule g203 g26 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg26) (by exact @boundg205) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 12 :=
  by_window ([g203p2, g203p4] : List (Rule (edge g203))).get 12 0 5 (by decide) (by decide)

theorem boundg202 : Universal (edge g202) 12 :=
  combine_pieces g202 g203 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg203) (by exact @boundg9) (by decide) (by decide)

def g201p4 : Rule (edge g201) :=
  labelled_rule g201 g4 g202 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg4) (by exact @boundg202) (by decide) (by decide)

def g201p0 : Rule (edge g201) :=
  labelled_rule g201 g197 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg197) (by exact @boundg4) (by decide) (by decide)

theorem boundg201 : Universal (edge g201) 22 :=
  ScoreSeed.by_scores ([g201p4, g201p0] : List (Rule (edge g201))).get 22 9 11 (by decide) middle11

theorem boundg200 : Universal (edge g200) 22 :=
  combine_pieces g200 g201 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @boundg201) (by exact @boundg26) (by decide) (by decide)

def g194p1 : Rule (edge g194) :=
  labelled_rule g194 g4 g200 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg200) (by decide) (by decide)

theorem proofr112s0 : Universal (edge g194) 30 :=
  ScoreSeed.by_scores ([g194p0, g194p1] : List (Rule (edge g194))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g194) (E:=edge g195) (by decide) middle10 (by decide))

theorem fixed112s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g47) 0 1 false) 30 :=
  SingleCatalog.placed _ g194 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr112s0) (by decide)

def cell112s0 : ShortWindow.Cell := ⟨112,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g46) 12 true (edge ForkSavingsGroup6.g47) 0
    ForkSavingsGroup6.site112Labels ForkSavingsGroup6.site112Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed112s0)⟩

def g206 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g207 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (8,10), (8,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle12grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g207) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g207) middle12grade 30 10 16 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (15,14,true,0), (16,14,true,0), (9,8,true,0), (7,6,false,0), (13,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g207) (edge g2) middle12grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g208 : Edges 16 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (13,11), (14,13), (15,13)]

def g209 : Edges 12 := [(1,0), (1,2), (4,3), (5,3), (6,3), (7,8), (9,7), (10,9), (11,9)]

theorem boundg209 : Universal (edge g209) 13 :=
  combine_pieces g209 g25 g198 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg25) (by exact @boundg198) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 17 :=
  combine_pieces g208 g99 g209 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg99) (by exact @boundg209) (by decide) (by decide)

def g206p0 : Rule (edge g206) :=
  labelled_rule g206 g208 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg208) (by exact @boundg4) (by decide) (by decide)

def g210 : Edges 16 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g211 : Edges 13 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g212 : Edges 9 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4)]

def g213 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4)]

def g214 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg214 : Universal (edge g214) 4 :=
  LeafCertificates.relabel g214 g73 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg73) (by decide)

def g213p4 : Rule (edge g213) :=
  labelled_rule g213 g9 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg9) (by exact @boundg214) (by decide) (by decide)

def g215 : Edges 7 := [(1,0), (3,0), (4,3), (5,3), (6,3)]

theorem boundg215 : Universal (edge g215) 8 :=
  LeafCertificates.relabel g215 g148 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg148) (by decide)

def g213p2 : Rule (edge g213) :=
  labelled_rule g213 g4 g215 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg215) (by decide) (by decide)

def g213p1 : Rule (edge g213) :=
  labelled_rule g213 g10 g14 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 7 (by exact @boundg10) (by exact @boundg14) (by decide) (by decide)

theorem boundg213 : Universal (edge g213) 10 :=
  by_window ([g213p4, g213p2, g213p1] : List (Rule (edge g213))).get 10 0 4 (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 10 :=
  combine_pieces g212 g213 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @boundg213) (by exact @boundg2) (by decide) (by decide)

def g211p8 : Rule (edge g211) :=
  labelled_rule g211 g26 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg26) (by exact @boundg212) (by decide) (by decide)

def g216 : Edges 12 := [(1,0), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g217 : Edges 11 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g217p2 : Rule (edge g217) :=
  labelled_rule g217 g9 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @boundg9) (by exact @boundg16) (by decide) (by decide)

def g218 : Edges 10 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (9,8)]

def g218p2 : Rule (edge g218) :=
  labelled_rule g218 g9 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg9) (by exact @boundg19) (by decide) (by decide)

def g219 : Edges 9 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6)]

def g219p2 : Rule (edge g219) :=
  labelled_rule g219 g9 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg9) (by exact @boundg22) (by decide) (by decide)

def g220 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,2)]

theorem boundg220 : Universal (edge g220) 8 :=
  LeafCertificates.relabel g220 g215 ([0, 1, 3, 4, 5, 6, 2]).get false (by decide) (by decide) (by exact @boundg215) (by decide)

def g219p6 : Rule (edge g219) :=
  labelled_rule g219 g2 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg220) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 11 :=
  by_window ([g219p2, g219p6] : List (Rule (edge g219))).get 11 1 5 (by decide) (by decide)

def g218p9 : Rule (edge g218) :=
  labelled_rule g218 g4 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ())]).get
    0 11 (by exact @boundg4) (by exact @boundg219) (by decide) (by decide)

def g218p6 : Rule (edge g218) :=
  labelled_rule g218 g20 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1]).get
    2 8 (by exact @boundg20) (by exact @boundg220) (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 13 :=
  by_window ([g218p2, g218p9, g218p6] : List (Rule (edge g218))).get 13 0 6 (by decide) (by decide)

def g217p9 : Rule (edge g217) :=
  labelled_rule g217 g4 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg218) (by decide) (by decide)

theorem boundg217 : Universal (edge g217) 16 :=
  by_window ([g217p2, g217p9] : List (Rule (edge g217))).get 16 0 8 (by decide) (by decide)

theorem boundg216 : Universal (edge g216) 16 :=
  combine_pieces g216 g217 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg217) (by exact @boundg2) (by decide) (by decide)

def g211p2 : Rule (edge g211) :=
  labelled_rule g211 g4 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg216) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 20 :=
  by_window ([g211p8, g211p2] : List (Rule (edge g211))).get 20 0 10 (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 20 :=
  combine_pieces g210 g211 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 4 (by exact @boundg211) (by exact @boundg26) (by decide) (by decide)

def g206p1 : Rule (edge g206) :=
  labelled_rule g206 g4 g210 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg210) (by decide) (by decide)

theorem proofr113s0 : Universal (edge g206) 30 :=
  ScoreSeed.by_scores ([g206p0, g206p1] : List (Rule (edge g206))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g206) (E:=edge g207) (by decide) middle12 (by decide))

theorem fixed113s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 1 false) 30 :=
  SingleCatalog.placed _ g206 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr113s0) (by decide)

def cell113s0 : ShortWindow.Cell := ⟨113,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 8 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site113Labels ForkSavingsGroup6.site113Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed113s0)⟩

theorem fixed114s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 1 false) 30 :=
  SingleCatalog.placed _ g206 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr113s0) (by decide)

def cell114s0 : ShortWindow.Cell := ⟨114,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 12 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site114Labels ForkSavingsGroup6.site114Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed114s0)⟩

def g221 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g222 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (8,10), (8,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle13grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g222) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g222) middle13grade 30 10 16 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g222) (edge g2) middle13grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g223 : Edges 16 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

def g224 : Edges 12 := [(1,0), (1,2), (4,3), (5,3), (6,3), (7,8), (9,7), (9,10), (9,11)]

def g225 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (5,6), (5,7)]

theorem boundg225 : Universal (edge g225) 9 :=
  combine_pieces g225 g33 g199 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg33) (by exact @boundg199) (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 13 :=
  combine_pieces g224 g25 g225 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg25) (by exact @boundg225) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 17 :=
  combine_pieces g223 g99 g224 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg99) (by exact @boundg224) (by decide) (by decide)

def g221p0 : Rule (edge g221) :=
  labelled_rule g221 g223 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg223) (by exact @boundg4) (by decide) (by decide)

def g226 : Edges 16 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g227 : Edges 13 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g227p8 : Rule (edge g227) :=
  labelled_rule g227 g39 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg39) (by exact @boundg212) (by decide) (by decide)

def g228 : Edges 12 := [(1,0), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g229 : Edges 11 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g230 : Edges 10 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g231 : Edges 8 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7)]

def g231p2 : Rule (edge g231) :=
  labelled_rule g231 g9 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg9) (by exact @boundg18) (by decide) (by decide)

def g232 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,0), (5,6)]

def g232p2 : Rule (edge g232) :=
  labelled_rule g232 g17 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg17) (by exact @boundg18) (by decide) (by decide)

def g233 : Edges 6 := [(1,0), (2,0), (3,2), (4,2)]

theorem boundg233 : Universal (edge g233) 6 :=
  LeafCertificates.relabel g233 PendantCorners61.g89 ([1, 2, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PendantCorners61.boundg89) (by decide)

def g232p5 : Rule (edge g232) :=
  labelled_rule g232 g4 g233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg233) (by decide) (by decide)

theorem boundg232 : Universal (edge g232) 8 :=
  by_window ([g232p2, g232p5] : List (Rule (edge g232))).get 8 0 4 (by decide) (by decide)

def g231p3 : Rule (edge g231) :=
  labelled_rule g231 g4 g232 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg232) (by decide) (by decide)

theorem boundg231 : Universal (edge g231) 11 :=
  by_window ([g231p2, g231p3] : List (Rule (edge g231))).get 11 0 4 (by decide) (by decide)

theorem boundg230 : Universal (edge g230) 11 :=
  combine_pieces g230 g231 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg231) (by exact @boundg17) (by decide) (by decide)

def g229p8 : Rule (edge g229) :=
  labelled_rule g229 g4 g230 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg230) (by decide) (by decide)

def g229p6 : Rule (edge g229) :=
  labelled_rule g229 g39 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg39) (by exact @boundg220) (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 16 :=
  by_window ([g229p8, g229p6] : List (Rule (edge g229))).get 16 0 8 (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 16 :=
  combine_pieces g228 g229 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @boundg229) (by exact @boundg2) (by decide) (by decide)

def g227p2 : Rule (edge g227) :=
  labelled_rule g227 g4 g228 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg228) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 20 :=
  by_window ([g227p8, g227p2] : List (Rule (edge g227))).get 20 0 10 (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 20 :=
  combine_pieces g226 g227 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 4 (by exact @boundg227) (by exact @boundg26) (by decide) (by decide)

def g221p1 : Rule (edge g221) :=
  labelled_rule g221 g4 g226 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg226) (by decide) (by decide)

theorem proofr113s1 : Universal (edge g221) 30 :=
  ScoreSeed.by_scores ([g221p0, g221p1] : List (Rule (edge g221))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g221) (E:=edge g222) (by decide) middle13 (by decide))

theorem fixed113s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 1 true) 30 :=
  SingleCatalog.placed _ g221 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr113s1) (by decide)

def cell113s1 : ShortWindow.Cell := ⟨113,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 8 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site113Labels ForkSavingsGroup6.site113Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed113s1)⟩

theorem fixed114s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 1 true) 30 :=
  SingleCatalog.placed _ g221 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr113s1) (by decide)

def cell114s1 : ShortWindow.Cell := ⟨114,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 12 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site114Labels ForkSavingsGroup6.site114Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed114s1)⟩

def g234 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g235 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (6,5), (6,7), (9,8), (10,8), (11,8), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle14grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g235) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g235) middle14grade 30 8 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,true,0), (6,5,false,0), (7,6,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (3,2,false,0), (4,2,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g235) (edge g2) middle14grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g236 : Edges 16 := [(1,0), (1,2), (1,3), (4,5), (6,5), (7,8), (7,9), (7,10), (11,12), (13,11), (14,13), (15,13)]

def g237 : Edges 12 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,8), (9,7), (10,9), (11,9)]

def g238 : Edges 8 := [(0,1), (2,1), (3,4), (5,3), (6,5), (7,5)]

theorem boundg238 : Universal (edge g238) 9 :=
  combine_pieces g238 g182 g8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg182) (by exact @boundg8) (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 13 :=
  combine_pieces g237 g63 g238 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg63) (by exact @boundg238) (by decide) (by decide)

theorem boundg236 : Universal (edge g236) 17 :=
  combine_pieces g236 g71 g237 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg71) (by exact @boundg237) (by decide) (by decide)

def g234p0 : Rule (edge g234) :=
  labelled_rule g234 g236 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg236) (by exact @boundg4) (by decide) (by decide)

def g239 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g240 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g241 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (6,5), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g242 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g243 : Edges 9 := [(1,0), (4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg243 : Universal (edge g243) 9 :=
  combine_pieces g243 g16 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

def g242p2 : Rule (edge g242) :=
  labelled_rule g242 g4 g243 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg243) (by decide) (by decide)

def g244 : Edges 6 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg244 : Universal (edge g244) 7 :=
  LeafCertificates.relabel g244 PendantCases.g656 ([2, 1, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg656) (by decide)

def g242p5 : Rule (edge g242) :=
  labelled_rule g242 g26 g244 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg26) (by exact @boundg244) (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 14 :=
  by_window ([g242p2, g242p5] : List (Rule (edge g242))).get 14 0 7 (by decide) (by decide)

theorem boundg241 : Universal (edge g241) 14 :=
  combine_pieces g241 g242 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg242) (by exact @boundg20) (by decide) (by decide)

def g240p5 : Rule (edge g240) :=
  labelled_rule g240 g4 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg241) (by decide) (by decide)

def g245 : Edges 9 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g246 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g247 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (6,5)]

theorem boundg247 : Universal (edge g247) 7 :=
  LeafCertificates.relabel g247 PortPilot.g86 ([4, 0, 1, 2, 3, 6, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g246p5 : Rule (edge g246) :=
  labelled_rule g246 g4 g247 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg247) (by decide) (by decide)

def g246p1 : Rule (edge g246) :=
  labelled_rule g246 g39 g193 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg39) (by exact @boundg193) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 11 :=
  by_window ([g246p5, g246p1] : List (Rule (edge g246))).get 11 0 4 (by decide) (by decide)

theorem boundg245 : Universal (edge g245) 11 :=
  combine_pieces g245 g246 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg246) (by exact @boundg2) (by decide) (by decide)

def g240p8 : Rule (edge g240) :=
  labelled_rule g240 g26 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg26) (by exact @boundg245) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 22 :=
  by_window ([g240p5, g240p8] : List (Rule (edge g240))).get 22 0 11 (by decide) (by decide)

theorem boundg239 : Universal (edge g239) 22 :=
  combine_pieces g239 g240 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg240) (by exact @boundg9) (by decide) (by decide)

def g234p8 : Rule (edge g234) :=
  labelled_rule g234 g4 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg239) (by decide) (by decide)

theorem proofr115s0 : Universal (edge g234) 30 :=
  ScoreSeed.by_scores ([g234p0, g234p8] : List (Rule (edge g234))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g234) (E:=edge g235) (by decide) middle14 (by decide))

theorem fixed115s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g65) 0 1 false) 30 :=
  SingleCatalog.placed _ g234 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr115s0) (by decide)

def cell115s0 : ShortWindow.Cell := ⟨115,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g64) 12 true (edge ForkSavingsGroup6.g65) 0
    ForkSavingsGroup6.site115Labels ForkSavingsGroup6.site115Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed115s0)⟩

def g248 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g249 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (6,5), (6,7), (8,9), (8,10), (8,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle15grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g249) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g249) middle15grade 30 10 16 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (14,12,true,0), (7,6,true,0), (15,14,true,0), (16,14,true,0), (3,2,false,0), (4,2,false,0), (13,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g249) (edge g2) middle15grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g250 : Edges 16 := [(1,0), (1,2), (1,3), (4,5), (6,5), (8,7), (9,7), (10,7), (11,12), (13,11), (14,13), (15,13)]

def g251 : Edges 12 := [(0,1), (2,1), (4,3), (5,3), (6,3), (7,8), (9,7), (10,9), (11,9)]

theorem boundg251 : Universal (edge g251) 13 :=
  combine_pieces g251 g25 g238 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg25) (by exact @boundg238) (by decide) (by decide)

theorem boundg250 : Universal (edge g250) 17 :=
  combine_pieces g250 g71 g251 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg71) (by exact @boundg251) (by decide) (by decide)

def g248p0 : Rule (edge g248) :=
  labelled_rule g248 g250 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg250) (by exact @boundg4) (by decide) (by decide)

def g252 : Edges 13 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g253 : Edges 12 := [(2,1), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g254 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g254p1 : Rule (edge g254) :=
  labelled_rule g254 g9 g24 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg9) (by exact @boundg24) (by decide) (by decide)

def g255 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g256 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg256 : Universal (edge g256) 5 :=
  LeafCertificates.relabel g256 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g255p4 : Rule (edge g255) :=
  labelled_rule g255 g26 g256 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg26) (by exact @boundg256) (by decide) (by decide)

def g255p1 : Rule (edge g255) :=
  labelled_rule g255 g17 g24 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg17) (by exact @boundg24) (by decide) (by decide)

def g255p2 : Rule (edge g255) :=
  labelled_rule g255 g4 g168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg168) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 12 :=
  by_window ([g255p4, g255p1, g255p2] : List (Rule (edge g255))).get 12 0 5 (by decide) (by decide)

def g254p2 : Rule (edge g254) :=
  labelled_rule g254 g4 g255 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg255) (by decide) (by decide)

def g254p5 : Rule (edge g254) :=
  labelled_rule g254 g26 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg26) (by exact @boundg189) (by decide) (by decide)

def g254p7 : Rule (edge g254) :=
  labelled_rule g254 g17 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg17) (by exact @boundg188) (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 14 :=
  by_window ([g254p1, g254p2, g254p5, g254p7] : List (Rule (edge g254))).get 14 0 7 (by decide) (by decide)

theorem boundg253 : Universal (edge g253) 14 :=
  combine_pieces g253 g254 g20 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg254) (by exact @boundg20) (by decide) (by decide)

def g252p1 : Rule (edge g252) :=
  labelled_rule g252 g4 g253 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg253) (by decide) (by decide)

def g252p8 : Rule (edge g252) :=
  labelled_rule g252 g26 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg26) (by exact @boundg190) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 20 :=
  by_window ([g252p1, g252p8] : List (Rule (edge g252))).get 20 0 10 (by decide) (by decide)

def g248p1 : Rule (edge g248) :=
  labelled_rule g248 g39 g252 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @boundg39) (by exact @boundg252) (by decide) (by decide)

def g257 : Edges 16 := [(1,0), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g258 : Edges 14 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g259 : Edges 14 := [(0,1), (0,2), (0,5), (0,9), (3,2), (3,4), (5,6), (5,7), (5,8), (9,11), (10,9), (11,12), (11,13)]

noncomputable def middle16grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g259) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g259) middle16grade 24 10 12 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (11,9,true,0), (4,3,true,0), (12,11,true,0), (13,11,true,0), (10,9,false,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g259) (edge g2) middle16grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g260 : Edges 13 := [(1,2), (3,2), (5,4), (6,4), (7,4), (8,9), (10,8), (11,10), (12,10)]

def g261 : Edges 9 := [(1,2), (3,2), (4,5), (6,4), (7,6), (8,6)]

def g262 : Edges 6 := [(1,2), (3,1), (4,3), (5,3)]

theorem boundg262 : Universal (edge g262) 6 :=
  LeafCertificates.relabel g262 PortBatch.g306 ([5, 0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

theorem boundg261 : Universal (edge g261) 9 :=
  combine_pieces g261 g182 g262 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    4 6 (by exact @boundg182) (by exact @boundg262) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 13 :=
  combine_pieces g260 g25 g261 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @boundg25) (by exact @boundg261) (by decide) (by decide)

def g258p0 : Rule (edge g258) :=
  labelled_rule g258 g260 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg260) (by exact @boundg4) (by decide) (by decide)

def g263 : Edges 13 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (10,8), (11,10), (12,10)]

theorem boundg263 : Universal (edge g263) 16 :=
  combine_pieces g263 g217 g20 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg217) (by exact @boundg20) (by decide) (by decide)

def g258p2 : Rule (edge g258) :=
  labelled_rule g258 g4 g263 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg263) (by decide) (by decide)

def g264 : Edges 10 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5)]

def g265 : Edges 9 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5)]

def g266 : Edges 9 := [(0,1), (0,2), (0,5), (3,2), (3,4), (5,6), (5,7), (5,8)]

noncomputable def middle17grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g266) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g266) middle17grade 14 6 7 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g266) (edge g2) middle17grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g267 : Edges 8 := [(1,2), (3,2), (5,4), (6,4), (7,4)]

def g268 : Edges 4 := [(1,2), (3,2)]

theorem boundg268 : Universal (edge g268) 4 :=
  LeafCertificates.relabel g268 g87 ([3, 1, 0, 2]).get true (by decide) (by decide) (by exact @boundg87) (by decide)

theorem boundg267 : Universal (edge g267) 8 :=
  combine_pieces g267 g25 g268 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg25) (by exact @boundg268) (by decide) (by decide)

def g265p0 : Rule (edge g265) :=
  labelled_rule g265 g267 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg267) (by exact @boundg4) (by decide) (by decide)

def g269 : Edges 8 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4)]

theorem boundg269 : Universal (edge g269) 8 :=
  combine_pieces g269 g51 g20 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg51) (by exact @boundg20) (by decide) (by decide)

def g265p2 : Rule (edge g265) :=
  labelled_rule g265 g4 g269 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg269) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 14 :=
  ScoreSeed.by_scores ([g265p0, g265p2] : List (Rule (edge g265))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g265) (E:=edge g266) (by decide) middle17 (by decide))

theorem boundg264 : Universal (edge g264) 14 :=
  combine_pieces g264 g265 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    14 1 (by exact @boundg265) (by exact @boundg2) (by decide) (by decide)

def g258p9 : Rule (edge g258) :=
  labelled_rule g258 g26 g264 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg26) (by exact @boundg264) (by decide) (by decide)

theorem boundg258 : Universal (edge g258) 24 :=
  ScoreSeed.by_scores ([g258p0, g258p2, g258p9] : List (Rule (edge g258))).get 24 11 13 (by decide) (PortOrder.turn_middle (D:=edge g258) (E:=edge g259) (by decide) middle16 (by decide))

theorem boundg257 : Universal (edge g257) 24 :=
  combine_pieces g257 g258 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg258) (by exact @boundg17) (by decide) (by decide)

def g248p2 : Rule (edge g248) :=
  labelled_rule g248 g4 g257 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg257) (by decide) (by decide)

theorem proofr116s0 : Universal (edge g248) 30 :=
  ScoreSeed.by_scores ([g248p0, g248p1, g248p2] : List (Rule (edge g248))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g248) (E:=edge g249) (by decide) middle15 (by decide))

theorem fixed116s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 1 false) 30 :=
  SingleCatalog.placed _ g248 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr116s0) (by decide)

def cell116s0 : ShortWindow.Cell := ⟨116,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 8 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site116Labels ForkSavingsGroup6.site116Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed116s0)⟩

theorem fixed117s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 1 false) 30 :=
  SingleCatalog.placed _ g248 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr116s0) (by decide)

def cell117s0 : ShortWindow.Cell := ⟨117,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 12 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site117Labels ForkSavingsGroup6.site117Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed117s0)⟩

def g270 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g271 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (6,5), (6,7), (8,9), (8,10), (8,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle18grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g271) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g271) middle18grade 30 10 16 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (14,12,true,0), (3,2,false,0), (7,6,true,0), (4,2,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g271) (edge g2) middle18grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g272 : Edges 16 := [(1,0), (1,2), (1,3), (4,5), (6,5), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

theorem boundg272 : Universal (edge g272) 17 :=
  combine_pieces g272 g71 g180 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg71) (by exact @boundg180) (by decide) (by decide)

def g270p0 : Rule (edge g270) :=
  labelled_rule g270 g272 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg272) (by exact @boundg4) (by decide) (by decide)

def g270p1 : Rule (edge g270) :=
  labelled_rule g270 g39 g184 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @boundg39) (by exact @boundg184) (by decide) (by decide)

def g273 : Edges 16 := [(1,0), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g274 : Edges 14 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (11,9), (11,12), (11,13)]

def g275 : Edges 14 := [(0,1), (0,2), (0,5), (0,9), (3,2), (3,4), (5,6), (5,7), (5,8), (9,11), (10,9), (12,11), (13,11)]

noncomputable def middle19grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g275) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g275) middle19grade 24 10 12 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (11,9,true,0), (4,3,true,0), (12,11,false,0), (13,11,false,0), (10,9,false,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g275) (edge g2) middle19grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g276 : Edges 13 := [(1,2), (3,2), (5,4), (6,4), (7,4), (8,9), (10,8), (10,11), (10,12)]

def g277 : Edges 9 := [(1,2), (3,2), (4,5), (6,4), (6,7), (6,8)]

theorem boundg277 : Universal (edge g277) 9 :=
  combine_pieces g277 g33 g268 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg33) (by exact @boundg268) (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 13 :=
  combine_pieces g276 g25 g277 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @boundg25) (by exact @boundg277) (by decide) (by decide)

def g274p0 : Rule (edge g274) :=
  labelled_rule g274 g276 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg276) (by exact @boundg4) (by decide) (by decide)

def g278 : Edges 13 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (10,8), (10,11), (10,12)]

theorem boundg278 : Universal (edge g278) 16 :=
  combine_pieces g278 g229 g20 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg229) (by exact @boundg20) (by decide) (by decide)

def g274p2 : Rule (edge g274) :=
  labelled_rule g274 g4 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg278) (by decide) (by decide)

def g274p9 : Rule (edge g274) :=
  labelled_rule g274 g39 g264 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg39) (by exact @boundg264) (by decide) (by decide)

theorem boundg274 : Universal (edge g274) 24 :=
  ScoreSeed.by_scores ([g274p0, g274p2, g274p9] : List (Rule (edge g274))).get 24 11 13 (by decide) (PortOrder.turn_middle (D:=edge g274) (E:=edge g275) (by decide) middle19 (by decide))

theorem boundg273 : Universal (edge g273) 24 :=
  combine_pieces g273 g274 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg274) (by exact @boundg17) (by decide) (by decide)

def g270p2 : Rule (edge g270) :=
  labelled_rule g270 g4 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg273) (by decide) (by decide)

theorem proofr116s1 : Universal (edge g270) 30 :=
  ScoreSeed.by_scores ([g270p0, g270p1, g270p2] : List (Rule (edge g270))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g270) (E:=edge g271) (by decide) middle18 (by decide))

theorem fixed116s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 1 true) 30 :=
  SingleCatalog.placed _ g270 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr116s1) (by decide)

def cell116s1 : ShortWindow.Cell := ⟨116,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 8 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site116Labels ForkSavingsGroup6.site116Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed116s1)⟩

theorem fixed117s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 1 true) 30 :=
  SingleCatalog.placed _ g270 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr116s1) (by decide)

def cell117s1 : ShortWindow.Cell := ⟨117,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 12 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site117Labels ForkSavingsGroup6.site117Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed117s1)⟩

def g279 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g280 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (9,8), (10,8), (11,8), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle20grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g280) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g280) middle20grade 30 8 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,true,0), (6,5,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g280) (edge g2) middle20grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g281 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (7,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg281 : Universal (edge g281) 17 :=
  combine_pieces g281 g71 g197 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg71) (by exact @boundg197) (by decide) (by decide)

def g279p0 : Rule (edge g279) :=
  labelled_rule g279 g281 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg281) (by exact @boundg4) (by decide) (by decide)

def g282 : Edges 16 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g283 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g284 : Edges 12 := [(1,0), (4,0), (5,4), (5,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g285 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g285p2 : Rule (edge g285) :=
  labelled_rule g285 g10 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg10) (by exact @boundg16) (by decide) (by decide)

def g286 : Edges 9 := [(1,0), (2,0), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g287 : Edges 8 := [(1,0), (2,0), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g288 : Edges 7 := [(2,3), (4,2), (5,4), (6,4)]

theorem boundg288 : Universal (edge g288) 7 :=
  LeafCertificates.relabel g288 PendantCorners06.g63 ([2, 3, 1, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg63) (by decide)

def g287p0 : Rule (edge g287) :=
  labelled_rule g287 g288 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg288) (by exact @boundg4) (by decide) (by decide)

def g289 : Edges 4 := [(1,0), (2,0)]

theorem boundg289 : Universal (edge g289) 4 :=
  LeafCertificates.relabel g289 g268 ([2, 1, 3, 0]).get false (by decide) (by decide) (by exact @boundg268) (by decide)

def g287p3 : Rule (edge g287) :=
  labelled_rule g287 g26 g289 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg26) (by exact @boundg289) (by decide) (by decide)

theorem boundg287 : Universal (edge g287) 11 :=
  by_window ([g287p0, g287p3] : List (Rule (edge g287))).get 11 4 0 (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 11 :=
  combine_pieces g286 g287 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg287) (by exact @boundg2) (by decide) (by decide)

def g285p3 : Rule (edge g285) :=
  labelled_rule g285 g4 g286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg286) (by decide) (by decide)

def g290 : Edges 6 := [(1,0), (2,0), (3,2), (3,4)]

def g291 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg291 : Universal (edge g291) 5 :=
  PortSmall.certified g291 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

theorem boundg290 : Universal (edge g290) 6 :=
  combine_pieces g290 g291 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg291) (by exact @boundg2) (by decide) (by decide)

def g285p5 : Rule (edge g285) :=
  labelled_rule g285 g26 g290 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg26) (by exact @boundg290) (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 13 :=
  by_window ([g285p2, g285p3, g285p5] : List (Rule (edge g285))).get 13 0 6 (by decide) (by decide)

theorem boundg284 : Universal (edge g284) 13 :=
  combine_pieces g284 g285 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg285) (by exact @boundg17) (by decide) (by decide)

def g283p2 : Rule (edge g283) :=
  labelled_rule g283 g4 g284 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg4) (by exact @boundg284) (by decide) (by decide)

def g292 : Edges 9 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g293 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g294 : Edges 7 := [(1,0), (4,0), (5,4), (5,6)]

theorem boundg294 : Universal (edge g294) 7 :=
  combine_pieces g294 g291 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg291) (by exact @boundg17) (by decide) (by decide)

def g293p2 : Rule (edge g293) :=
  labelled_rule g293 g4 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg294) (by decide) (by decide)

def g293p1 : Rule (edge g293) :=
  labelled_rule g293 g39 g214 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg39) (by exact @boundg214) (by decide) (by decide)

theorem boundg293 : Universal (edge g293) 11 :=
  by_window ([g293p2, g293p1] : List (Rule (edge g293))).get 11 0 4 (by decide) (by decide)

theorem boundg292 : Universal (edge g292) 11 :=
  combine_pieces g292 g293 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg293) (by exact @boundg2) (by decide) (by decide)

def g283p8 : Rule (edge g283) :=
  labelled_rule g283 g26 g292 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg26) (by exact @boundg292) (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 22 :=
  by_window ([g283p2, g283p8] : List (Rule (edge g283))).get 22 0 11 (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 22 :=
  combine_pieces g282 g283 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg283) (by exact @boundg9) (by decide) (by decide)

def g279p8 : Rule (edge g279) :=
  labelled_rule g279 g4 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg282) (by decide) (by decide)

theorem proofr118s0 : Universal (edge g279) 30 :=
  ScoreSeed.by_scores ([g279p0, g279p8] : List (Rule (edge g279))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g279) (E:=edge g280) (by decide) middle20 (by decide))

theorem fixed118s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g80) 0 1 false) 30 :=
  SingleCatalog.placed _ g279 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr118s0) (by decide)

def cell118s0 : ShortWindow.Cell := ⟨118,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g79) 12 true (edge ForkSavingsGroup6.g80) 0
    ForkSavingsGroup6.site118Labels ForkSavingsGroup6.site118Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed118s0)⟩

def g295 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g296 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,9), (8,10), (8,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle21grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g296) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g296) middle21grade 30 10 16 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (14,12,true,0), (3,2,false,0), (15,14,true,0), (16,14,true,0), (4,2,false,0), (7,6,false,0), (13,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g296) (edge g2) middle21grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g297 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (13,11), (14,13), (15,13)]

theorem boundg297 : Universal (edge g297) 17 :=
  LeafCertificates.relabel g297 g196 ([8, 7, 9, 10, 4, 5, 6, 1, 0, 2, 3, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @boundg196) (by decide)

def g295p0 : Rule (edge g295) :=
  labelled_rule g295 g297 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg297) (by exact @boundg4) (by decide) (by decide)

def g295p1 : Rule (edge g295) :=
  labelled_rule g295 g39 g211 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @boundg39) (by exact @boundg211) (by decide) (by decide)

def g298 : Edges 16 := [(1,0), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g299 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g299p5 : Rule (edge g299) :=
  labelled_rule g299 g9 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 13 (by exact @boundg9) (by exact @boundg285) (by decide) (by decide)

def g299p1 : Rule (edge g299) :=
  labelled_rule g299 g4 g211 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg4) (by exact @boundg211) (by decide) (by decide)

def g300 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5)]

def g301 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5)]

def g301p5 : Rule (edge g301) :=
  labelled_rule g301 g9 g291 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @boundg9) (by exact @boundg291) (by decide) (by decide)

def g301p1 : Rule (edge g301) :=
  labelled_rule g301 g4 g213 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg213) (by decide) (by decide)

def g301p2 : Rule (edge g301) :=
  labelled_rule g301 g10 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg10) (by exact @boundg51) (by decide) (by decide)

theorem boundg301 : Universal (edge g301) 12 :=
  by_window ([g301p5, g301p1, g301p2] : List (Rule (edge g301))).get 12 0 5 (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 12 :=
  combine_pieces g300 g301 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @boundg301) (by exact @boundg2) (by decide) (by decide)

def g299p9 : Rule (edge g299) :=
  labelled_rule g299 g26 g300 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg26) (by exact @boundg300) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 24 :=
  by_window ([g299p5, g299p1, g299p9] : List (Rule (edge g299))).get 24 0 12 (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 24 :=
  combine_pieces g298 g299 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg299) (by exact @boundg17) (by decide) (by decide)

def g295p2 : Rule (edge g295) :=
  labelled_rule g295 g4 g298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg298) (by decide) (by decide)

theorem proofr119s0 : Universal (edge g295) 30 :=
  ScoreSeed.by_scores ([g295p0, g295p1, g295p2] : List (Rule (edge g295))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g295) (E:=edge g296) (by decide) middle21 (by decide))

theorem fixed119s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 1 false) 30 :=
  SingleCatalog.placed _ g295 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr119s0) (by decide)

def cell119s0 : ShortWindow.Cell := ⟨119,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 8 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site119Labels ForkSavingsGroup6.site119Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed119s0)⟩

theorem fixed120s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 1 false) 30 :=
  SingleCatalog.placed _ g295 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr119s0) (by decide)

def cell120s0 : ShortWindow.Cell := ⟨120,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 12 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site120Labels ForkSavingsGroup6.site120Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed120s0)⟩

def g302 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g303 : Edges 17 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,9), (8,10), (8,11), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle22grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g303) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g303) middle22grade 30 10 16 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (14,12,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g303) (edge g2) middle22grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g304 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (13,11), (13,14), (13,15)]

theorem boundg304 : Universal (edge g304) 17 :=
  combine_pieces g304 g71 g224 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg71) (by exact @boundg224) (by decide) (by decide)

def g302p0 : Rule (edge g302) :=
  labelled_rule g302 g304 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg304) (by exact @boundg4) (by decide) (by decide)

def g302p1 : Rule (edge g302) :=
  labelled_rule g302 g39 g227 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @boundg39) (by exact @boundg227) (by decide) (by decide)

def g305 : Edges 16 := [(1,0), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g306 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (11,9), (11,12), (11,13)]

def g307 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (5,0), (5,6), (7,5), (7,8), (7,9)]

def g308 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (5,0), (5,6)]

def g309 : Edges 7 := [(1,0), (2,0), (3,2), (3,4), (5,0), (5,6)]

def g309p2 : Rule (edge g309) :=
  labelled_rule g309 g10 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg10) (by exact @boundg18) (by decide) (by decide)

def g309p5 : Rule (edge g309) :=
  labelled_rule g309 g4 g290 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg290) (by decide) (by decide)

theorem boundg309 : Universal (edge g309) 8 :=
  by_window ([g309p2, g309p5] : List (Rule (edge g309))).get 8 0 4 (by decide) (by decide)

theorem boundg308 : Universal (edge g308) 9 :=
  combine_pieces g308 g309 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @boundg309) (by exact @boundg17) (by decide) (by decide)

def g307p7 : Rule (edge g307) :=
  labelled_rule g307 g4 g308 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg308) (by decide) (by decide)

def g307p5 : Rule (edge g307) :=
  labelled_rule g307 g39 g290 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg39) (by exact @boundg290) (by decide) (by decide)

theorem boundg307 : Universal (edge g307) 13 :=
  by_window ([g307p7, g307p5] : List (Rule (edge g307))).get 13 0 6 (by decide) (by decide)

def g306p5 : Rule (edge g306) :=
  labelled_rule g306 g9 g307 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 13 (by exact @boundg9) (by exact @boundg307) (by decide) (by decide)

def g306p1 : Rule (edge g306) :=
  labelled_rule g306 g4 g227 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg4) (by exact @boundg227) (by decide) (by decide)

def g306p9 : Rule (edge g306) :=
  labelled_rule g306 g39 g300 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg39) (by exact @boundg300) (by decide) (by decide)

theorem boundg306 : Universal (edge g306) 24 :=
  by_window ([g306p5, g306p1, g306p9] : List (Rule (edge g306))).get 24 0 12 (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 24 :=
  combine_pieces g305 g306 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg306) (by exact @boundg17) (by decide) (by decide)

def g302p2 : Rule (edge g302) :=
  labelled_rule g302 g4 g305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg305) (by decide) (by decide)

theorem proofr119s1 : Universal (edge g302) 30 :=
  ScoreSeed.by_scores ([g302p0, g302p1, g302p2] : List (Rule (edge g302))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g302) (E:=edge g303) (by decide) middle22 (by decide))

theorem fixed119s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 1 true) 30 :=
  SingleCatalog.placed _ g302 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr119s1) (by decide)

def cell119s1 : ShortWindow.Cell := ⟨119,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 8 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site119Labels ForkSavingsGroup6.site119Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed119s1)⟩

theorem fixed120s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 1 true) 30 :=
  SingleCatalog.placed _ g302 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr119s1) (by decide)

def cell120s1 : ShortWindow.Cell := ⟨120,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 12 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site120Labels ForkSavingsGroup6.site120Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed120s1)⟩

def cells : List ShortWindow.Cell := [cell100s0, cell100s1, cell101s0, cell101s1, cell102s1, cell103s1, cell104s1, cell105s1, cell106s1, cell106s0, cell107s0, cell107s1, cell108s0, cell110s1, cell111s1, cell112s0, cell113s0, cell114s0, cell113s1, cell114s1, cell115s0, cell116s0, cell117s0, cell116s1, cell117s1, cell118s0, cell119s0, cell120s0, cell119s1, cell120s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group5
