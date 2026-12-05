import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group5
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 18 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g1 : Edges 18 := [(1,0), (1,2), (1,12), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g1) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) middle0grade 32 12 18 {8}
    [(7,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (12,1,true,0), (3,2,false,0), (15,12,true,0), (13,12,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,15,true,0), (17,15,true,0), (14,12,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) middle0grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 17 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g4 : Edges 0 := []

def g5 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g6 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g84 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g7 : Edges 6 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

def g8 : Edges 6 := [(0,1), (0,2), (3,0), (4,3), (5,3)]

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

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 PortBatch.g847 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg6 : Universal (edge g6) 14 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 19 :=
  combine_pieces g3 g5 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g12 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g13 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g14 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

def g15 : Edges 11 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g16 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,4), (6,4)]

def g17 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg16 : Universal (edge g16) 10 :=
  LeafCertificates.relabel g16 PortBatch.g843 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem boundg17 : Universal (edge g17) 6 :=
  LeafCertificates.relabel g17 PortPilot.g40 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg15 : Universal (edge g15) 13 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g4 g15 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg15) (by decide) (by decide)

def g18 : Edges 3 := [(1,0), (2,0)]

def g19 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg18 : Universal (edge g18) 4 :=
  LeafCertificates.relabel g18 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g20 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,2)]

def g21 : Edges 2 := []

theorem boundg20 : Universal (edge g20) 10 :=
  LeafCertificates.relabel g20 PortBatch.g546 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg21 : Universal (edge g21) 2 :=
  LeafCertificates.relabel g21 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg19 : Universal (edge g19) 10 :=
  combine_pieces g19 g20 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    10 2 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

def g13p6 : Rule (edge g13) :=
  labelled_rule g13 g18 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 20 :=
  by_window ([g13p1, g13p6] : List (Rule (edge g13))).get 20 0 10 (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 7 :=
  LeafCertificates.relabel g14 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg12 : Universal (edge g12) 20 :=
  combine_pieces g12 g13 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 7 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g4 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg12) (by decide) (by decide)

theorem proofr100s0 : Universal (edge g0) 32 :=
  ScoreSeed.by_scores ([g0p1, g0p0] : List (Rule (edge g0))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) middle0 (by decide))

theorem fixed100s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g49) 1 2 false) 32 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr100s0) (by decide)

def cell100s0 : ShortWindow.Cell := ⟨100,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 7 true (edge ForkSavingsGroup5.g49) 1
    ForkSavingsGroup5.site100Labels ForkSavingsGroup5.site100Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed100s0)⟩

def g22 : Edges 18 := [(0,1), (0,7), (2,1), (2,3), (4,3), (5,3), (6,3), (8,7), (9,8), (10,8), (11,8), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g23 : Edges 18 := [(1,0), (1,2), (1,12), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle1grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g23) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g23) middle1grade 32 12 18 {8}
    [(7,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (12,1,true,0), (3,2,false,0), (15,12,true,0), (13,12,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g23) (edge g2) middle1grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g24 : Edges 17 := [(0,6), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g25 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g26 : Edges 6 := [(0,1), (0,2), (3,0), (3,4), (3,5)]

theorem boundg26 : Universal (edge g26) 8 :=
  LeafCertificates.relabel g26 PortBatch.g810 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg25 : Universal (edge g25) 14 :=
  combine_pieces g25 g7 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg7) (by exact @boundg26) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 19 :=
  combine_pieces g24 g5 g25 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg5) (by exact @boundg25) (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g24 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg24) (by exact @boundg4) (by decide) (by decide)

def g27 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (7,6), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g28 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g29 : Edges 11 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g30 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (4,5), (4,6)]

theorem boundg30 : Universal (edge g30) 10 :=
  LeafCertificates.relabel g30 PendantCases.g648 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg29 : Universal (edge g29) 13 :=
  combine_pieces g29 g30 g17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg30) (by exact @boundg17) (by decide) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g4 g29 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg29) (by decide) (by decide)

def g31 : Edges 3 := [(0,1), (0,2)]

theorem boundg31 : Universal (edge g31) 4 :=
  LeafCertificates.relabel g31 g18 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg18) (by decide)

def g28p6 : Rule (edge g28) :=
  labelled_rule g28 g31 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg31) (by exact @boundg19) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 20 :=
  by_window ([g28p1, g28p6] : List (Rule (edge g28))).get 20 0 10 (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 20 :=
  combine_pieces g27 g28 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 7 (by exact @boundg28) (by exact @boundg14) (by decide) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g4 g27 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg27) (by decide) (by decide)

theorem proofr100s1 : Universal (edge g22) 32 :=
  ScoreSeed.by_scores ([g22p1, g22p0] : List (Rule (edge g22))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g22) (E:=edge g23) (by decide) middle1 (by decide))

theorem fixed100s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g49) 1 2 true) 32 :=
  SingleCatalog.placed _ g22 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr100s1) (by decide)

def cell100s1 : ShortWindow.Cell := ⟨100,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 7 true (edge ForkSavingsGroup5.g49) 1
    ForkSavingsGroup5.site100Labels ForkSavingsGroup5.site100Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed100s1)⟩

def g32 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g33 : Edges 18 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle2grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g33) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g33) middle2grade 32 12 18 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (15,12,true,0), (13,12,false,0), (16,15,true,0), (17,15,true,0), (14,12,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g33) (edge g2) middle2grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g34 : Edges 17 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g35 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g36 : Edges 9 := [(0,1), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5)]

def g37 : Edges 4 := [(0,1)]

theorem boundg37 : Universal (edge g37) 4 :=
  LeafCertificates.relabel g37 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g18 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg18) (by exact @boundg37) (by decide) (by decide)

def g38 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg38 : Universal (edge g38) 8 :=
  LeafCertificates.relabel g38 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g35p5 : Rule (edge g35) :=
  labelled_rule g35 g21 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg21) (by exact @boundg38) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 12 :=
  by_window ([g35p2, g35p5] : List (Rule (edge g35))).get 12 2 4 (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 11 :=
  LeafCertificates.relabel g36 PendantCorners07.g32 ([5, 4, 6, 7, 8, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PendantCorners07.boundg32) (by decide)

theorem boundg34 : Universal (edge g34) 19 :=
  combine_pieces g34 g35 g36 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg35) (by exact @boundg36) (by decide) (by decide)

def g32p1 : Rule (edge g32) :=
  labelled_rule g32 g34 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg34) (by exact @boundg4) (by decide) (by decide)

def g39 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g40 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6)]

def g41 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9)]

noncomputable def middle3grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g41) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g41) middle3grade 16 6 8 {6}
    [(0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g41) (edge g2) middle3grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g42 : Edges 9 := [(1,0), (5,0), (6,5), (7,5), (8,5)]

def g43 : Edges 6 := [(1,0), (2,0), (3,2), (4,2), (5,2)]

theorem boundg43 : Universal (edge g43) 8 :=
  LeafCertificates.relabel g43 g7 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg42 : Universal (edge g42) 9 :=
  combine_pieces g42 g43 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg43) (by exact @boundg9) (by decide) (by decide)

def g40p2 : Rule (edge g40) :=
  labelled_rule g40 g42 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg42) (by exact @boundg4) (by decide) (by decide)

def g44 : Edges 9 := [(2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5)]

theorem boundg44 : Universal (edge g44) 11 :=
  combine_pieces g44 g14 g17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg14) (by exact @boundg17) (by decide) (by decide)

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g4 g44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg44) (by decide) (by decide)

def g40p6 : Rule (edge g40) :=
  labelled_rule g40 g9 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @boundg9) (by exact @boundg20) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 16 :=
  ScoreSeed.by_scores ([g40p2, g40p1, g40p6] : List (Rule (edge g40))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g40) (E:=edge g41) (by decide) middle3 (by decide))

theorem boundg39 : Universal (edge g39) 20 :=
  combine_pieces g39 g40 g16 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg40) (by exact @boundg16) (by decide) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g4 g39 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg39) (by decide) (by decide)

theorem proofr101s0 : Universal (edge g32) 32 :=
  ScoreSeed.by_scores ([g32p1, g32p0] : List (Rule (edge g32))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g32) (E:=edge g33) (by decide) middle2 (by decide))

theorem fixed101s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g51) 11 2 false) 32 :=
  SingleCatalog.placed _ g32 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr101s0) (by decide)

def cell101s0 : ShortWindow.Cell := ⟨101,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 12 true (edge ForkSavingsGroup5.g51) 11
    ForkSavingsGroup5.site101Labels ForkSavingsGroup5.site101Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed101s0)⟩

def g45 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (9,7), (10,7), (12,11), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g46 : Edges 18 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle4grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g46) 32 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g46) middle4grade 32 12 18 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (15,12,true,0), (13,12,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g46) (edge g2) middle4grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g47 : Edges 17 := [(0,10), (1,2), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g48 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g48p2 : Rule (edge g48) :=
  labelled_rule g48 g31 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg31) (by exact @boundg37) (by decide) (by decide)

def g49 : Edges 7 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg49 : Universal (edge g49) 8 :=
  LeafCertificates.relabel g49 PendantCases.g889 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

def g48p5 : Rule (edge g48) :=
  labelled_rule g48 g4 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg49) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 12 :=
  by_window ([g48p2, g48p5] : List (Rule (edge g48))).get 12 0 4 (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 19 :=
  combine_pieces g47 g48 g36 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 11 (by exact @boundg48) (by exact @boundg36) (by decide) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g47 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg47) (by exact @boundg4) (by decide) (by decide)

def g50 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (8,6), (9,6), (11,10), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg50 : Universal (edge g50) 20 :=
  combine_pieces g50 g40 g30 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg40) (by exact @boundg30) (by decide) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g4 g50 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg50) (by decide) (by decide)

theorem proofr101s1 : Universal (edge g45) 32 :=
  ScoreSeed.by_scores ([g45p1, g45p0] : List (Rule (edge g45))).get 32 13 19 (by decide) (PortOrder.turn_middle (D:=edge g45) (E:=edge g46) (by decide) middle4 (by decide))

theorem fixed101s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g51) 11 2 true) 32 :=
  SingleCatalog.placed _ g45 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr101s1) (by decide)

def cell101s1 : ShortWindow.Cell := ⟨101,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g48) 12 true (edge ForkSavingsGroup5.g51) 11
    ForkSavingsGroup5.site101Labels ForkSavingsGroup5.site101Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed101s1)⟩

def g51 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg51at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg51at32mid : PortOrder.Middle (edge g51) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g51) targetg51at32grade 32 14 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (16,15,false,0), (17,15,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,true,0), (11,9,true,0), (13,12,true,0), (2,1,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g51) (edge g2) targetg51at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g53 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5), (7,5)]

def g54 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8)]

def g53p2 : Rule (edge g53) :=
  labelled_rule g53 g18 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg18) (by exact @boundg37) (by decide) (by decide)

def g55 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg55 : Universal (edge g55) 7 :=
  LeafCertificates.relabel g55 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g53p5 : Rule (edge g53) :=
  labelled_rule g53 g21 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @boundg21) (by exact @boundg55) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 11 :=
  by_window ([g53p2, g53p5] : List (Rule (edge g53))).get 11 2 4 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 11 :=
  LeafCertificates.relabel g54 g36 ([0, 1, 2, 3, 4, 6, 5, 7, 8]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

theorem boundg52 : Universal (edge g52) 19 :=
  combine_pieces g52 g53 g54 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 11 (by exact @boundg53) (by exact @boundg54) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g4 g52 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg52) (by decide) (by decide)

def g56 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g57 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9)]

noncomputable def a0roles : Fin 10 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 5 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 5)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g57) :=
  PortOrder.labelled g57 (PortOrder.four 0 3 5 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 8 8 0)
    (PortOrder.forests g4 g9 g38 g4) (PortOrder.four_bounds g4 g9 g38 g4 (by exact @boundg4) (by exact @boundg9) (by exact @boundg38) (by exact @boundg4))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g57.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g9 g38 g4) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge g57))).get ([a0] : List (PortOrder.Rule (edge g57))).get 18 9 (by decide) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 18 :=
  combine_pieces g56 g57 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg57) (by exact @boundg8) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g56 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg56) (by exact @boundg2) (by decide) (by decide)

def g58 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g59 : Edges 13 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g60 : Edges 4 := [(0,1), (0,2), (0,3)]

noncomputable def middle5grade : Fin 13 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g59) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) middle5grade 21 8 10 {1}
    [(0,1,false,0), (7,1,false,0), (3,0,true,0), (8,7,true,0), (9,7,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (10,7,false,0), (11,10,false,0), (12,10,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g2) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g61 : Edges 12 := [(0,1), (1,2), (3,4), (3,5), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g62 : Edges 9 := [(0,1), (1,2), (3,1), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g63 : Edges 5 := [(0,1), (1,2)]

theorem boundg63 : Universal (edge g63) 5 :=
  LeafCertificates.relabel g63 PortBatch.g393 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g62p3 : Rule (edge g62) :=
  labelled_rule g62 g18 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg18) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 6 := [(0,1), (1,2), (3,1), (3,4), (3,5)]

theorem boundg64 : Universal (edge g64) 8 :=
  LeafCertificates.relabel g64 PortBatch.g901 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

def g62p6 : Rule (edge g62) :=
  labelled_rule g62 g21 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg21) (by exact @boundg64) (by decide) (by decide)

def g65 : Edges 8 := [(0,1), (1,2), (3,1), (3,4), (3,5), (6,3), (7,6)]

def g66 : Edges 2 := [(1,0)]

theorem boundg66 : Universal (edge g66) 2 :=
  LeafCertificates.relabel g66 g10 ([1, 0]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

def g65p3 : Rule (edge g65) :=
  labelled_rule g65 g66 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg66) (by exact @boundg63) (by decide) (by decide)

def g67 : Edges 7 := [(0,1), (2,0), (2,3), (2,4), (5,2), (6,5)]

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g66 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg66) (by exact @boundg37) (by decide) (by decide)

def g67p5 : Rule (edge g67) :=
  labelled_rule g67 g2 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg55) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 9 :=
  by_window ([g67p2, g67p5] : List (Rule (edge g67))).get 9 1 4 (by decide) (by decide)

def g65p0 : Rule (edge g65) :=
  labelled_rule g65 g4 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg4) (by exact @boundg67) (by decide) (by decide)

def g65p6 : Rule (edge g65) :=
  labelled_rule g65 g2 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg64) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 10 :=
  by_window ([g65p3, g65p0, g65p6] : List (Rule (edge g65))).get 10 0 5 (by decide) (by decide)

def g62p7 : Rule (edge g62) :=
  labelled_rule g62 g4 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg65) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 12 :=
  by_window ([g62p3, g62p6, g62p7] : List (Rule (edge g62))).get 12 0 5 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 13 :=
  combine_pieces g61 g62 g31 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg62) (by exact @boundg31) (by decide) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g61 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg61) (by exact @boundg4) (by decide) (by decide)

def g68 : Edges 12 := [(0,1), (3,2), (3,4), (3,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g69 : Edges 4 := [(1,0), (1,2), (1,3)]

theorem boundg69 : Universal (edge g69) 6 :=
  LeafCertificates.relabel g69 g17 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

theorem boundg68 : Universal (edge g68) 14 :=
  combine_pieces g68 g53 g69 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg53) (by exact @boundg69) (by decide) (by decide)

def g59p0 : Rule (edge g59) :=
  labelled_rule g59 g4 g68 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg68) (by decide) (by decide)

def g70 : Edges 9 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6)]

def g71 : Edges 7 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6)]

noncomputable def middle6grade : Fin 7 → ℕ := ([0, 0, 0, 0, 5, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g71) 11 5 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g71) middle6grade 11 5 5 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g71) (edge g2) middle6grade {4} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g72 : Edges 6 := [(0,1), (3,2), (3,4), (3,5)]

theorem boundg72 : Universal (edge g72) 6 :=
  LeafCertificates.relabel g72 PortPilot.g39 ([5, 0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g71p0 : Rule (edge g71) :=
  labelled_rule g71 g4 g72 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg72) (by decide) (by decide)

def g73 : Edges 6 := [(0,1), (1,2), (3,4), (3,5)]

theorem boundg73 : Universal (edge g73) 6 :=
  LeafCertificates.relabel g73 PortBatch.g105 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

def g71p3 : Rule (edge g71) :=
  labelled_rule g71 g73 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg73) (by exact @boundg4) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 11 :=
  ScoreSeed.by_scores ([g71p0, g71p3] : List (Rule (edge g71))).get 11 5 5 (by decide) middle6

theorem boundg70 : Universal (edge g70) 11 :=
  combine_pieces g70 g71 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg71) (by exact @boundg21) (by decide) (by decide)

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g18 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg18) (by exact @boundg70) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 21 :=
  ScoreSeed.by_scores ([g59p3, g59p0, g59p7] : List (Rule (edge g59))).get 21 8 10 (by decide) middle5

theorem boundg60 : Universal (edge g60) 6 :=
  LeafCertificates.relabel g60 g69 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg69) (by decide)

theorem boundg58 : Universal (edge g58) 21 :=
  combine_pieces g58 g59 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 6 (by exact @boundg59) (by exact @boundg60) (by decide) (by decide)

def g51p3 : Rule (edge g51) :=
  labelled_rule g51 g58 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @boundg58) (by exact @boundg4) (by decide) (by decide)

theorem targetg51at32 : Universal (edge g51) 32 :=
  ScoreSeed.by_scores ([g51p0, g51p1, g51p3] : List (Rule (edge g51))).get 32 14 18 (by decide) targetg51at32mid

theorem fixed103s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g66) 1 2 false) 32 :=
  SingleCatalog.placed _ g51 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg51at32) (by decide)

def cell103s1 : ShortWindow.Cell := ⟨103,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g65) 2 false (edge ForkSavingsGroup5.g66) 1
    ForkSavingsGroup5.site103Labels ForkSavingsGroup5.site103Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed103s0)⟩

def g74 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg74at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg74at32mid : PortOrder.Middle (edge g74) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g74) targetg74at32grade 32 14 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (16,15,true,0), (17,15,true,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,true,0), (11,9,true,0), (13,12,true,0), (2,1,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g74) (edge g2) targetg74at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g75 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g76 : Edges 8 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7)]

def g77 : Edges 7 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg77 : Universal (edge g77) 7 :=
  LeafCertificates.relabel g77 PortBatch.g502 ([1, 2, 0, 3, 6, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

def g76p5 : Rule (edge g76) :=
  labelled_rule g76 g4 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg77) (by decide) (by decide)

def g76p2 : Rule (edge g76) :=
  labelled_rule g76 g31 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg31) (by exact @boundg37) (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 11 :=
  by_window ([g76p5, g76p2] : List (Rule (edge g76))).get 11 0 4 (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 19 :=
  combine_pieces g75 g76 g54 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 11 (by exact @boundg76) (by exact @boundg54) (by decide) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g4 g75 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg75) (by decide) (by decide)

def g78 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (10,11), (10,12), (13,10), (13,14), (13,15)]

theorem boundg78 : Universal (edge g78) 18 :=
  combine_pieces g78 g57 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg57) (by exact @boundg26) (by decide) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g78 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg78) (by exact @boundg2) (by decide) (by decide)

def g79 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g80 : Edges 13 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g81 : Edges 12 := [(0,1), (3,2), (3,4), (3,5), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg81 : Universal (edge g81) 14 :=
  combine_pieces g81 g76 g69 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg76) (by exact @boundg69) (by decide) (by decide)

def g80p0 : Rule (edge g80) :=
  labelled_rule g80 g4 g81 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg81) (by decide) (by decide)

def g80p7 : Rule (edge g80) :=
  labelled_rule g80 g31 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg31) (by exact @boundg70) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 22 :=
  by_window ([g80p0, g80p7] : List (Rule (edge g80))).get 22 0 11 (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 22 :=
  combine_pieces g79 g80 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 6 (by exact @boundg80) (by exact @boundg60) (by decide) (by decide)

def g74p3 : Rule (edge g74) :=
  labelled_rule g74 g79 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    22 0 (by exact @boundg79) (by exact @boundg4) (by decide) (by decide)

theorem targetg74at32 : Universal (edge g74) 32 :=
  ScoreSeed.by_scores ([g74p0, g74p1, g74p3] : List (Rule (edge g74))).get 32 14 18 (by decide) targetg74at32mid

theorem fixed103s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g66) 1 2 true) 32 :=
  SingleCatalog.placed _ g74 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg74at32) (by decide)

def cell103s0 : ShortWindow.Cell := ⟨103,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g65) 2 false (edge ForkSavingsGroup5.g66) 1
    ForkSavingsGroup5.site103Labels ForkSavingsGroup5.site103Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed103s1)⟩

def g82 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg82at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg82at32mid : PortOrder.Middle (edge g82) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g82) targetg82at32grade 32 14 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (16,15,false,0), (17,15,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,true,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (11,9,false,0), (7,4,true,0), (13,12,true,0), (2,1,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g82) (edge g2) targetg82at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g83 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g84 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (5,6), (7,6), (8,6)]

theorem boundg84 : Universal (edge g84) 11 :=
  LeafCertificates.relabel g84 PendantCorners06.g112 ([2, 1, 3, 4, 5, 6, 0, 7, 8]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg112) (by decide)

theorem boundg83 : Universal (edge g83) 19 :=
  combine_pieces g83 g53 g84 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 11 (by exact @boundg53) (by exact @boundg84) (by decide) (by decide)

def g82p0 : Rule (edge g82) :=
  labelled_rule g82 g4 g83 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg83) (by decide) (by decide)

def g85 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (8,7), (9,7), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g86 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (8,7), (9,7)]

def g87 : Edges 9 := [(0,1), (0,5), (5,6), (7,6), (8,6)]

def g88 : Edges 6 := [(0,1), (0,2), (2,3), (4,3), (5,3)]

def g89 : Edges 5 := [(0,1), (0,2), (2,3), (4,3)]

theorem boundg89 : Universal (edge g89) 5 :=
  PortSmall.certified g89 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 4, 3]).get, ([0, 3, 1, 2, 4]).get, ([3, 0, 4, 2, 1]).get, ([0, 1, 3, 4, 2]).get, ([1, 4, 2, 0, 3]).get, ([2, 3, 0, 1, 4]).get] (by decide) (by decide) (by decide)

def g88p4 : Rule (edge g88) :=
  labelled_rule g88 g4 g89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg89) (by decide) (by decide)

def g88p2 : Rule (edge g88) :=
  labelled_rule g88 g10 g18 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg10) (by exact @boundg18) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 8 :=
  by_window ([g88p4, g88p2] : List (Rule (edge g88))).get 8 0 4 (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 9 :=
  combine_pieces g87 g88 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg88) (by exact @boundg9) (by decide) (by decide)

def g86p2 : Rule (edge g86) :=
  labelled_rule g86 g4 g87 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg87) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 18 :=
  by_window ([g86p2] : List (Rule (edge g86))).get 18 0 9 (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 18 :=
  combine_pieces g85 g86 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg86) (by exact @boundg8) (by decide) (by decide)

def g82p1 : Rule (edge g82) :=
  labelled_rule g82 g85 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg85) (by exact @boundg2) (by decide) (by decide)

def g90 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g91 : Edges 13 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g92 : Edges 9 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

def g93 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4)]

def g94 : Edges 6 := [(0,1), (2,3), (4,3), (5,3)]

theorem boundg94 : Universal (edge g94) 6 :=
  LeafCertificates.relabel g94 g72 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg72) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g4 g94 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg94) (by decide) (by decide)

def g95 : Edges 3 := [(0,1), (1,2)]

theorem boundg95 : Universal (edge g95) 3 :=
  LeafCertificates.relabel g95 PortPilot.g22 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g93p3 : Rule (edge g93) :=
  labelled_rule g93 g95 g18 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    3 4 (by exact @boundg95) (by exact @boundg18) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 9 :=
  by_window ([g93p0, g93p3] : List (Rule (edge g93))).get 9 0 4 (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 9 :=
  combine_pieces g92 g93 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg93) (by exact @boundg21) (by decide) (by decide)

def g91p7 : Rule (edge g91) :=
  labelled_rule g91 g18 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg18) (by exact @boundg92) (by decide) (by decide)

def g96 : Edges 12 := [(0,1), (2,3), (4,3), (5,3), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g97 : Edges 4 := [(0,1), (2,1), (3,1)]

theorem boundg97 : Universal (edge g97) 6 :=
  LeafCertificates.relabel g97 g60 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg60) (by decide)

theorem boundg96 : Universal (edge g96) 14 :=
  combine_pieces g96 g53 g97 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg53) (by exact @boundg97) (by decide) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g4 g96 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg96) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 18 :=
  by_window ([g91p7, g91p0] : List (Rule (edge g91))).get 18 0 9 (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 19 :=
  combine_pieces g90 g91 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @boundg91) (by exact @boundg60) (by decide) (by decide)

def g82p3 : Rule (edge g82) :=
  labelled_rule g82 g90 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg90) (by exact @boundg4) (by decide) (by decide)

theorem targetg82at32 : Universal (edge g82) 32 :=
  ScoreSeed.by_scores ([g82p0, g82p1, g82p3] : List (Rule (edge g82))).get 32 14 18 (by decide) targetg82at32mid

theorem fixed104s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g69) 1 2 false) 32 :=
  SingleCatalog.placed _ g82 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg82at32) (by decide)

def cell104s1 : ShortWindow.Cell := ⟨104,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g68) 2 false (edge ForkSavingsGroup5.g69) 1
    ForkSavingsGroup5.site104Labels ForkSavingsGroup5.site104Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed104s0)⟩

def g98 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg98at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg98at32mid : PortOrder.Middle (edge g98) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g98) targetg98at32grade 32 14 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (16,15,true,0), (17,15,true,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,true,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (11,9,false,0), (7,4,true,0), (13,12,true,0), (2,1,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g98) (edge g2) targetg98at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g99 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg99 : Universal (edge g99) 19 :=
  combine_pieces g99 g76 g84 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 11 (by exact @boundg76) (by exact @boundg84) (by decide) (by decide)

def g98p0 : Rule (edge g98) :=
  labelled_rule g98 g4 g99 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg99) (by decide) (by decide)

def g100 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (8,7), (9,7), (10,11), (10,12), (13,10), (13,14), (13,15)]

theorem boundg100 : Universal (edge g100) 18 :=
  combine_pieces g100 g86 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg86) (by exact @boundg26) (by decide) (by decide)

def g98p1 : Rule (edge g98) :=
  labelled_rule g98 g100 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg100) (by exact @boundg2) (by decide) (by decide)

def g101 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g102 : Edges 13 := [(0,1), (0,3), (1,2), (3,4), (5,4), (6,4), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g102p7 : Rule (edge g102) :=
  labelled_rule g102 g31 g92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg31) (by exact @boundg92) (by decide) (by decide)

def g103 : Edges 12 := [(0,1), (2,3), (4,3), (5,3), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg103 : Universal (edge g103) 14 :=
  combine_pieces g103 g76 g97 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg76) (by exact @boundg97) (by decide) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g4 g103 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg103) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 18 :=
  by_window ([g102p7, g102p0] : List (Rule (edge g102))).get 18 0 9 (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 19 :=
  combine_pieces g101 g102 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @boundg102) (by exact @boundg60) (by decide) (by decide)

def g98p3 : Rule (edge g98) :=
  labelled_rule g98 g101 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg101) (by exact @boundg4) (by decide) (by decide)

theorem targetg98at32 : Universal (edge g98) 32 :=
  ScoreSeed.by_scores ([g98p0, g98p1, g98p3] : List (Rule (edge g98))).get 32 14 18 (by decide) targetg98at32mid

theorem fixed104s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g69) 1 2 true) 32 :=
  SingleCatalog.placed _ g98 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg98at32) (by decide)

def cell104s0 : ShortWindow.Cell := ⟨104,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g68) 2 false (edge ForkSavingsGroup5.g69) 1
    ForkSavingsGroup5.site104Labels ForkSavingsGroup5.site104Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed104s1)⟩

def g104 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg104at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg104at32mid : PortOrder.Middle (edge g104) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g104) targetg104at32grade 32 14 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (16,15,false,0), (17,15,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (13,12,true,0), (2,1,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g104) (edge g2) targetg104at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g105 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg105 : Universal (edge g105) 19 :=
  LeafCertificates.relabel g105 g83 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @boundg83) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g4 g105 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg105) (by decide) (by decide)

def g106 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6), (10,11), (10,12), (13,10), (14,13), (15,13)]

def g107 : Edges 10 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6)]

def g108 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg108 : Universal (edge g108) 8 :=
  LeafCertificates.relabel g108 g5 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

noncomputable def a1roles : Fin 10 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g107) :=
  PortOrder.labelled g107 (PortOrder.four 0 5 3 0) (PortOrder.four 0 8 3 0) (PortOrder.four 0 8 8 0)
    (PortOrder.forests g4 g108 g9 g4) (PortOrder.four_bounds g4 g108 g9 g4 (by exact @boundg4) (by exact @boundg108) (by exact @boundg9) (by exact @boundg4))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g107.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g108 g9 g4) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge g107))).get ([a1] : List (PortOrder.Rule (edge g107))).get 18 9 (by decide) (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 18 :=
  combine_pieces g106 g107 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg107) (by exact @boundg8) (by decide) (by decide)

def g104p1 : Rule (edge g104) :=
  labelled_rule g104 g106 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg106) (by exact @boundg2) (by decide) (by decide)

def g109 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g110 : Edges 13 := [(0,1), (0,3), (1,2), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

noncomputable def middle7grade : Fin 13 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g110) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g110) middle7grade 21 9 10 {1}
    [(0,1,false,0), (7,1,false,0), (3,0,true,0), (8,7,true,0), (9,7,true,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (11,10,false,0), (12,10,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g110) (edge g2) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g111 : Edges 12 := [(0,1), (1,2), (6,1), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg111 : Universal (edge g111) 12 :=
  combine_pieces g111 g62 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg62) (by exact @boundg9) (by decide) (by decide)

def g110p3 : Rule (edge g110) :=
  labelled_rule g110 g111 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg111) (by exact @boundg4) (by decide) (by decide)

def g112 : Edges 12 := [(0,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg112 : Universal (edge g112) 14 :=
  LeafCertificates.relabel g112 g96 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg96) (by decide)

def g110p0 : Rule (edge g110) :=
  labelled_rule g110 g4 g112 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg112) (by decide) (by decide)

def g113 : Edges 9 := [(0,1), (0,3), (1,2), (4,3), (5,3), (6,3)]

def g114 : Edges 7 := [(0,1), (0,3), (1,2), (4,3), (5,3), (6,3)]

theorem boundg114 : Universal (edge g114) 11 :=
  LeafCertificates.relabel g114 PortBatch.g623 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg113 : Universal (edge g113) 11 :=
  combine_pieces g113 g114 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @boundg114) (by exact @boundg21) (by decide) (by decide)

def g110p7 : Rule (edge g110) :=
  labelled_rule g110 g18 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg18) (by exact @boundg113) (by decide) (by decide)

theorem boundg110 : Universal (edge g110) 21 :=
  ScoreSeed.by_scores ([g110p3, g110p0, g110p7] : List (Rule (edge g110))).get 21 9 10 (by decide) middle7

theorem boundg109 : Universal (edge g109) 21 :=
  combine_pieces g109 g110 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 6 (by exact @boundg110) (by exact @boundg60) (by decide) (by decide)

def g104p3 : Rule (edge g104) :=
  labelled_rule g104 g109 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @boundg109) (by exact @boundg4) (by decide) (by decide)

theorem targetg104at32 : Universal (edge g104) 32 :=
  ScoreSeed.by_scores ([g104p0, g104p1, g104p3] : List (Rule (edge g104))).get 32 14 18 (by decide) targetg104at32mid

theorem fixed105s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g77) 1 2 false) 32 :=
  SingleCatalog.placed _ g104 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg104at32) (by decide)

def cell105s1 : ShortWindow.Cell := ⟨105,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g76) 2 false (edge ForkSavingsGroup5.g77) 1
    ForkSavingsGroup5.site105Labels ForkSavingsGroup5.site105Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed105s0)⟩

def g115 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg115at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

theorem targetg115at32mid : PortOrder.Middle (edge g115) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g115) targetg115at32grade 32 14 18 {12}
    [(1,12,true,0), (15,12,false,0), (0,1,false,0), (16,15,true,0), (17,15,true,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (13,12,true,0), (2,1,true,0), (14,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g115) (edge g2) targetg115at32grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g116 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg116 : Universal (edge g116) 19 :=
  LeafCertificates.relabel g116 g99 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @boundg99) (by decide)

def g115p0 : Rule (edge g115) :=
  labelled_rule g115 g4 g116 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

def g117 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (8,6), (9,6), (10,11), (10,12), (13,10), (13,14), (13,15)]

theorem boundg117 : Universal (edge g117) 18 :=
  combine_pieces g117 g107 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 8 (by exact @boundg107) (by exact @boundg26) (by decide) (by decide)

def g115p1 : Rule (edge g115) :=
  labelled_rule g115 g117 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg117) (by exact @boundg2) (by decide) (by decide)

def g118 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (8,7), (9,7), (10,7), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g119 : Edges 13 := [(0,1), (0,3), (1,2), (4,3), (5,3), (6,3), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g120 : Edges 12 := [(0,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg120 : Universal (edge g120) 14 :=
  LeafCertificates.relabel g120 g103 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg103) (by decide)

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g4 g120 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg120) (by decide) (by decide)

def g119p7 : Rule (edge g119) :=
  labelled_rule g119 g31 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg31) (by exact @boundg113) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 22 :=
  by_window ([g119p0, g119p7] : List (Rule (edge g119))).get 22 0 11 (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 22 :=
  combine_pieces g118 g119 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 6 (by exact @boundg119) (by exact @boundg60) (by decide) (by decide)

def g115p3 : Rule (edge g115) :=
  labelled_rule g115 g118 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    22 0 (by exact @boundg118) (by exact @boundg4) (by decide) (by decide)

theorem targetg115at32 : Universal (edge g115) 32 :=
  ScoreSeed.by_scores ([g115p0, g115p1, g115p3] : List (Rule (edge g115))).get 32 14 18 (by decide) targetg115at32mid

theorem fixed105s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g77) 1 2 true) 32 :=
  SingleCatalog.placed _ g115 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg115at32) (by decide)

def cell105s0 : ShortWindow.Cell := ⟨105,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g76) 2 false (edge ForkSavingsGroup5.g77) 1
    ForkSavingsGroup5.site105Labels ForkSavingsGroup5.site105Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed105s1)⟩

def g121 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg121at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg121at32mid : PortOrder.Middle (edge g121) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g121) targetg121at32grade 32 14 18 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (3,0,true,0), (12,1,false,0), (4,3,false,0), (13,12,true,0), (15,12,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (16,15,false,0), (17,15,false,0), (14,12,true,0), (2,1,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g121) (edge g2) targetg121at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g122 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg122 : Universal (edge g122) 19 :=
  LeafCertificates.relabel g122 g52 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @boundg52) (by decide)

def g121p0 : Rule (edge g121) :=
  labelled_rule g121 g4 g122 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg122) (by decide) (by decide)

def g123 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,11), (10,12), (13,10), (14,13), (15,13)]

theorem boundg41 : Universal (edge g41) 16 :=
  LeafCertificates.relabel g41 g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg40) (by decide)

theorem boundg123 : Universal (edge g123) 18 :=
  combine_pieces g123 g41 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg41) (by exact @boundg8) (by decide) (by decide)

def g121p1 : Rule (edge g121) :=
  labelled_rule g121 g123 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg123) (by exact @boundg2) (by decide) (by decide)

def g124 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,1), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g125 : Edges 13 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g126 : Edges 9 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6)]

def g127 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6)]

theorem boundg127 : Universal (edge g127) 9 :=
  LeafCertificates.relabel g127 PortBatch.g287 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem boundg126 : Universal (edge g126) 9 :=
  combine_pieces g126 g127 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg127) (by exact @boundg21) (by decide) (by decide)

def g125p7 : Rule (edge g125) :=
  labelled_rule g125 g18 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg18) (by exact @boundg126) (by decide) (by decide)

def g128 : Edges 12 := [(0,1), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

theorem boundg128 : Universal (edge g128) 14 :=
  LeafCertificates.relabel g128 g68 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg68) (by decide)

def g125p0 : Rule (edge g125) :=
  labelled_rule g125 g4 g128 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg128) (by decide) (by decide)

theorem boundg125 : Universal (edge g125) 18 :=
  by_window ([g125p7, g125p0] : List (Rule (edge g125))).get 18 0 9 (by decide) (by decide)

theorem boundg124 : Universal (edge g124) 19 :=
  combine_pieces g124 g125 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @boundg125) (by exact @boundg60) (by decide) (by decide)

def g121p3 : Rule (edge g121) :=
  labelled_rule g121 g124 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg124) (by exact @boundg4) (by decide) (by decide)

theorem targetg121at32 : Universal (edge g121) 32 :=
  ScoreSeed.by_scores ([g121p0, g121p1, g121p3] : List (Rule (edge g121))).get 32 14 18 (by decide) targetg121at32mid

theorem fixed106s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g82) 1 2 false) 32 :=
  SingleCatalog.placed _ g121 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg121at32) (by decide)

def cell106s1 : ShortWindow.Cell := ⟨106,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 2 false (edge ForkSavingsGroup5.g82) 1
    ForkSavingsGroup5.site106Labels ForkSavingsGroup5.site106Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed106s0)⟩

def g129 : Edges 18 := [(0,1), (0,3), (0,8), (1,2), (4,3), (4,5), (4,6), (4,7), (8,9), (8,10), (8,11), (12,1), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg129at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg129at32mid : PortOrder.Middle (edge g129) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g129) targetg129at32grade 32 14 18 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (3,0,true,0), (12,1,false,0), (4,3,false,0), (13,12,true,0), (15,12,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (16,15,true,0), (17,15,true,0), (14,12,true,0), (2,1,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g129) (edge g2) targetg129at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g130 : Edges 17 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg130 : Universal (edge g130) 19 :=
  LeafCertificates.relabel g130 g75 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @boundg75) (by decide)

def g129p0 : Rule (edge g129) :=
  labelled_rule g129 g4 g130 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg130) (by decide) (by decide)

def g131 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (6,8), (6,9), (10,11), (10,12), (13,10), (13,14), (13,15)]

theorem boundg131 : Universal (edge g131) 18 :=
  combine_pieces g131 g41 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @boundg41) (by exact @boundg26) (by decide) (by decide)

def g129p1 : Rule (edge g129) :=
  labelled_rule g129 g131 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 1 (by exact @boundg131) (by exact @boundg2) (by decide) (by decide)

def g132 : Edges 17 := [(0,1), (0,7), (1,2), (3,4), (3,5), (3,6), (7,8), (7,9), (7,10), (11,1), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g133 : Edges 13 := [(0,1), (0,3), (1,2), (3,4), (3,5), (3,6), (7,1), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g133p7 : Rule (edge g133) :=
  labelled_rule g133 g31 g126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg31) (by exact @boundg126) (by decide) (by decide)

def g134 : Edges 12 := [(0,1), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg134 : Universal (edge g134) 14 :=
  LeafCertificates.relabel g134 g81 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg81) (by decide)

def g133p0 : Rule (edge g133) :=
  labelled_rule g133 g4 g134 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg134) (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 18 :=
  by_window ([g133p7, g133p0] : List (Rule (edge g133))).get 18 0 9 (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 19 :=
  combine_pieces g132 g133 g60 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @boundg133) (by exact @boundg60) (by decide) (by decide)

def g129p3 : Rule (edge g129) :=
  labelled_rule g129 g132 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg132) (by exact @boundg4) (by decide) (by decide)

theorem targetg129at32 : Universal (edge g129) 32 :=
  ScoreSeed.by_scores ([g129p0, g129p1, g129p3] : List (Rule (edge g129))).get 32 14 18 (by decide) targetg129at32mid

theorem fixed106s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g82) 1 2 true) 32 :=
  SingleCatalog.placed _ g129 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg129at32) (by decide)

def cell106s0 : ShortWindow.Cell := ⟨106,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 2 false (edge ForkSavingsGroup5.g82) 1
    ForkSavingsGroup5.site106Labels ForkSavingsGroup5.site106Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed106s1)⟩

def g135 : Edges 18 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def targetg135at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg135at32mid : PortOrder.Middle (edge g135) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g135) targetg135at32grade 32 13 18 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (15,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,15,false,0), (17,15,false,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g135) (edge g2) targetg135at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g136 : Edges 17 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g137 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g138 : Edges 6 := [(0,1), (1,2), (1,3), (1,4), (5,0)]

theorem boundg138 : Universal (edge g138) 8 :=
  LeafCertificates.relabel g138 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg137 : Universal (edge g137) 14 :=
  combine_pieces g137 g138 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg138) (by exact @boundg8) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 19 :=
  combine_pieces g136 g5 g137 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg5) (by exact @boundg137) (by decide) (by decide)

def g135p0 : Rule (edge g135) :=
  labelled_rule g135 g136 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg136) (by exact @boundg4) (by decide) (by decide)

def g139 : Edges 17 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g140 : Edges 13 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g141 : Edges 9 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

def g142 : Edges 7 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1)]

theorem boundg142 : Universal (edge g142) 9 :=
  LeafCertificates.relabel g142 PendantCorners07.g48 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

theorem boundg141 : Universal (edge g141) 9 :=
  combine_pieces g141 g142 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg142) (by exact @boundg21) (by decide) (by decide)

def g140p7 : Rule (edge g140) :=
  labelled_rule g140 g18 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg18) (by exact @boundg141) (by decide) (by decide)

def g143 : Edges 11 := [(1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

theorem boundg143 : Universal (edge g143) 13 :=
  combine_pieces g143 g16 g60 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg16) (by exact @boundg60) (by decide) (by decide)

def g140p1 : Rule (edge g140) :=
  labelled_rule g140 g2 g143 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg2) (by exact @boundg143) (by decide) (by decide)

def g144 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g145 : Edges 8 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

def g146 : Edges 6 := [(1,0), (1,2), (2,3), (2,4), (2,5)]

theorem boundg146 : Universal (edge g146) 8 :=
  LeafCertificates.relabel g146 g43 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg43) (by decide)

theorem boundg145 : Universal (edge g145) 8 :=
  combine_pieces g145 g146 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg146) (by exact @boundg21) (by decide) (by decide)

def g144p6 : Rule (edge g144) :=
  labelled_rule g144 g18 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg18) (by exact @boundg145) (by decide) (by decide)

def g144p1 : Rule (edge g144) :=
  labelled_rule g144 g4 g143 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg143) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 17 :=
  by_window ([g144p6, g144p1] : List (Rule (edge g144))).get 17 0 8 (by decide) (by decide)

def g140p6 : Rule (edge g140) :=
  labelled_rule g140 g4 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg4) (by exact @boundg144) (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 18 :=
  by_window ([g140p7, g140p1, g140p6] : List (Rule (edge g140))).get 18 0 9 (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 19 :=
  combine_pieces g139 g140 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @boundg140) (by exact @boundg17) (by decide) (by decide)

def g135p7 : Rule (edge g135) :=
  labelled_rule g135 g4 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg139) (by decide) (by decide)

theorem targetg135at32 : Universal (edge g135) 32 :=
  ScoreSeed.by_scores ([g135p0, g135p7] : List (Rule (edge g135))).get 32 13 18 (by decide) targetg135at32mid

theorem fixed107s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g86) 0 2 false) 32 :=
  SingleCatalog.placed _ g135 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg135at32) (by decide)

def cell107s0 : ShortWindow.Cell := ⟨107,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 12 true (edge ForkSavingsGroup5.g86) 0
    ForkSavingsGroup5.site107Labels ForkSavingsGroup5.site107Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed107s0)⟩

def g147 : Edges 18 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def targetg147at32grade : Fin 18 → ℕ := ([0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg147at32mid : PortOrder.Middle (edge g147) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g147) targetg147at32grade 32 13 18 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (15,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,15,true,0), (17,15,true,0), (14,12,true,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g147) (edge g2) targetg147at32grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g148 : Edges 17 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g149 : Edges 12 := [(0,1), (1,2), (1,3), (1,4), (5,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

theorem boundg149 : Universal (edge g149) 14 :=
  combine_pieces g149 g138 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg138) (by exact @boundg26) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 19 :=
  combine_pieces g148 g5 g149 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg5) (by exact @boundg149) (by decide) (by decide)

def g147p0 : Rule (edge g147) :=
  labelled_rule g147 g148 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg148) (by exact @boundg4) (by decide) (by decide)

def g150 : Edges 17 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g151 : Edges 13 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g151p7 : Rule (edge g151) :=
  labelled_rule g151 g31 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg31) (by exact @boundg141) (by decide) (by decide)

def g152 : Edges 11 := [(1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

theorem boundg152 : Universal (edge g152) 13 :=
  combine_pieces g152 g30 g60 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg30) (by exact @boundg60) (by decide) (by decide)

def g151p1 : Rule (edge g151) :=
  labelled_rule g151 g2 g152 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @boundg2) (by exact @boundg152) (by decide) (by decide)

def g153 : Edges 12 := [(1,0), (1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g153p6 : Rule (edge g153) :=
  labelled_rule g153 g31 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg31) (by exact @boundg145) (by decide) (by decide)

def g153p1 : Rule (edge g153) :=
  labelled_rule g153 g4 g152 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg152) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 17 :=
  by_window ([g153p6, g153p1] : List (Rule (edge g153))).get 17 0 8 (by decide) (by decide)

def g151p6 : Rule (edge g151) :=
  labelled_rule g151 g4 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg4) (by exact @boundg153) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 18 :=
  by_window ([g151p7, g151p1, g151p6] : List (Rule (edge g151))).get 18 0 9 (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 19 :=
  combine_pieces g150 g151 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @boundg151) (by exact @boundg17) (by decide) (by decide)

def g147p7 : Rule (edge g147) :=
  labelled_rule g147 g4 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg4) (by exact @boundg150) (by decide) (by decide)

theorem targetg147at32 : Universal (edge g147) 32 :=
  ScoreSeed.by_scores ([g147p0, g147p7] : List (Rule (edge g147))).get 32 13 18 (by decide) targetg147at32mid

theorem fixed107s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup5.g86) 0 2 true) 32 :=
  SingleCatalog.placed _ g147 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg147at32) (by decide)

def cell107s1 : ShortWindow.Cell := ⟨107,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup5.g81) 12 true (edge ForkSavingsGroup5.g86) 0
    ForkSavingsGroup5.site107Labels ForkSavingsGroup5.site107Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed107s1)⟩

def g154 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g155 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (6,5), (6,7), (9,8), (10,8), (11,8), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle8grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g155) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g155) middle8grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g155) (edge g2) middle8grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g156 : Edges 17 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,8), (7,9), (7,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g157 : Edges 13 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g158 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g159 : Edges 3 := [(0,1), (2,1)]

theorem boundg159 : Universal (edge g159) 4 :=
  LeafCertificates.relabel g159 g31 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg31) (by decide)

theorem boundg158 : Universal (edge g158) 10 :=
  combine_pieces g158 g8 g159 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg8) (by exact @boundg159) (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 14 :=
  combine_pieces g157 g60 g158 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg60) (by exact @boundg158) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 18 :=
  combine_pieces g156 g97 g157 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg97) (by exact @boundg157) (by decide) (by decide)

def g154p0 : Rule (edge g154) :=
  labelled_rule g154 g156 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg156) (by exact @boundg4) (by decide) (by decide)

def g160 : Edges 17 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g161 : Edges 14 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle9grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g161) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g161) middle9grade 24 10 13 {8}
    [(0,8,true,0), (11,8,false,0), (1,0,false,0), (4,0,false,0), (12,11,false,0), (2,1,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (3,2,false,0), (13,11,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g161) (edge g2) middle9grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g161p0 : Rule (edge g161) :=
  labelled_rule g161 g157 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg157) (by exact @boundg4) (by decide) (by decide)

def g162 : Edges 13 := [(1,0), (1,2), (3,2), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g163 : Edges 10 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g164 : Edges 9 := [(2,1), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

theorem boundg164 : Universal (edge g164) 10 :=
  combine_pieces g164 g16 g66 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg16) (by exact @boundg66) (by decide) (by decide)

def g163p1 : Rule (edge g163) :=
  labelled_rule g163 g4 g164 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg164) (by decide) (by decide)

def g165 : Edges 6 := [(1,0), (1,2), (3,2)]

theorem boundg165 : Universal (edge g165) 6 :=
  LeafCertificates.relabel g165 PortBatch.g15 ([1, 0, 2, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g163p4 : Rule (edge g163) :=
  labelled_rule g163 g18 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg18) (by exact @boundg165) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 14 :=
  by_window ([g163p1, g163p4] : List (Rule (edge g163))).get 14 0 6 (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 14 :=
  combine_pieces g162 g163 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg163) (by exact @boundg9) (by decide) (by decide)

def g161p4 : Rule (edge g161) :=
  labelled_rule g161 g4 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg162) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 24 :=
  ScoreSeed.by_scores ([g161p0, g161p4] : List (Rule (edge g161))).get 24 10 13 (by decide) middle9

theorem boundg160 : Universal (edge g160) 24 :=
  combine_pieces g160 g161 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg161) (by exact @boundg18) (by decide) (by decide)

def g154p1 : Rule (edge g154) :=
  labelled_rule g154 g4 g160 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg160) (by decide) (by decide)

def g166 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11)]

def g167 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11)]

def g168 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (4,6), (4,7)]

theorem boundg168 : Universal (edge g168) 10 :=
  LeafCertificates.relabel g168 PendantCorners06.g116 ([5, 0, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg116) (by decide)

noncomputable def a2roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g167) :=
  PortOrder.labelled g167 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g4 g66 g168 g4) (PortOrder.four_bounds g4 g66 g168 g4 (by exact @boundg4) (by exact @boundg66) (by exact @boundg168) (by exact @boundg4))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g167.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g66 g168 g4) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg167 : Universal (edge g167) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g167))).get ([a2] : List (PortOrder.Rule (edge g167))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 22 :=
  combine_pieces g166 g167 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg167) (by exact @boundg21) (by decide) (by decide)

def g154p12 : Rule (edge g154) :=
  labelled_rule g154 g18 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg18) (by exact @boundg166) (by decide) (by decide)

theorem proofr109s0 : Universal (edge g154) 32 :=
  ScoreSeed.by_scores ([g154p0, g154p1, g154p12] : List (Rule (edge g154))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g154) (E:=edge g155) (by decide) middle8 (by decide))

theorem fixed109s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g30) 0 2 false) 32 :=
  SingleCatalog.placed _ g154 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr109s0) (by decide)

def cell109s0 : ShortWindow.Cell := ⟨109,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g29) 12 true (edge ForkSavingsGroup6.g30) 0
    ForkSavingsGroup6.site109Labels ForkSavingsGroup6.site109Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed109s0)⟩

def g169 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g170 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (6,5), (6,7), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg169at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg169at32mid : PortOrder.Middle (edge g170) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g170) targetg169at32grade 32 12 17 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,false,0), (15,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (16,15,true,0), (17,15,true,0), (13,12,false,0), (14,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g170) (edge g2) targetg169at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g171 : Edges 17 := [(0,1), (2,1), (3,1), (4,5), (6,5), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g172 : Edges 13 := [(0,1), (2,1), (4,3), (5,3), (6,3), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg172 : Universal (edge g172) 14 :=
  combine_pieces g172 g17 g158 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg17) (by exact @boundg158) (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 18 :=
  combine_pieces g171 g97 g172 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg97) (by exact @boundg172) (by decide) (by decide)

def g169p0 : Rule (edge g169) :=
  labelled_rule g169 g171 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg171) (by exact @boundg4) (by decide) (by decide)

def g173 : Edges 17 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g174 : Edges 14 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g175 : Edges 10 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4)]

def g176 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4)]

def g177 : Edges 7 := [(2,1), (3,0), (4,3), (5,3), (6,3)]

theorem boundg177 : Universal (edge g177) 7 :=
  LeafCertificates.relabel g177 PortPilot.g9 ([5, 6, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g176p1 : Rule (edge g176) :=
  labelled_rule g176 g4 g177 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg177) (by decide) (by decide)

def g178 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg178 : Universal (edge g178) 4 :=
  LeafCertificates.relabel g178 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g176p4 : Rule (edge g176) :=
  labelled_rule g176 g9 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg9) (by exact @boundg178) (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 10 :=
  by_window ([g176p1, g176p4] : List (Rule (edge g176))).get 10 0 4 (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 10 :=
  combine_pieces g175 g176 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg176) (by exact @boundg21) (by decide) (by decide)

def g174p8 : Rule (edge g174) :=
  labelled_rule g174 g18 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg18) (by exact @boundg175) (by decide) (by decide)

def g179 : Edges 13 := [(2,1), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g180 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g181 : Edges 7 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg181 : Universal (edge g181) 7 :=
  LeafCertificates.relabel g181 PendantCases.g477 ([4, 1, 0, 2, 3, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg477) (by decide)

def g180p5 : Rule (edge g180) :=
  labelled_rule g180 g18 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg18) (by exact @boundg181) (by decide) (by decide)

def g182 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g183 : Edges 6 := [(1,0), (2,1), (3,1)]

theorem boundg183 : Universal (edge g183) 6 :=
  LeafCertificates.relabel g183 PortBatch.g389 ([1, 0, 4, 5, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

def g182p4 : Rule (edge g182) :=
  labelled_rule g182 g18 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg18) (by exact @boundg183) (by decide) (by decide)

def g182p1 : Rule (edge g182) :=
  labelled_rule g182 g21 g16 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg21) (by exact @boundg16) (by decide) (by decide)

def g184 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (4,6), (7,4), (8,7)]

def g184p4 : Rule (edge g184) :=
  labelled_rule g184 g66 g183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg66) (by exact @boundg183) (by decide) (by decide)

def g185 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3), (7,6)]

def g186 : Edges 5 := [(1,0), (2,1)]

theorem boundg186 : Universal (edge g186) 5 :=
  LeafCertificates.relabel g186 g63 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @boundg63) (by decide)

def g185p3 : Rule (edge g185) :=
  labelled_rule g185 g66 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg66) (by exact @boundg186) (by decide) (by decide)

def g187 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,4)]

theorem boundg187 : Universal (edge g187) 8 :=
  LeafCertificates.relabel g187 g138 ([2, 1, 3, 4, 0, 5]).get false (by decide) (by decide) (by exact @boundg138) (by decide)

def g185p1 : Rule (edge g185) :=
  labelled_rule g185 g2 g187 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 8 (by exact @boundg2) (by exact @boundg187) (by decide) (by decide)

def g188 : Edges 7 := [(1,0), (2,1), (3,0), (3,4), (3,5), (6,3)]

theorem boundg188 : Universal (edge g188) 9 :=
  LeafCertificates.relabel g188 PortBatch.g392 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

def g185p7 : Rule (edge g185) :=
  labelled_rule g185 g4 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 9 (by exact @boundg4) (by exact @boundg188) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 10 :=
  by_window ([g185p3, g185p1, g185p7] : List (Rule (edge g185))).get 10 0 5 (by decide) (by decide)

def g184p2 : Rule (edge g184) :=
  labelled_rule g184 g4 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg185) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 12 :=
  by_window ([g184p4, g184p2] : List (Rule (edge g184))).get 12 0 6 (by decide) (by decide)

def g182p8 : Rule (edge g182) :=
  labelled_rule g182 g4 g184 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg184) (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 14 :=
  by_window ([g182p4, g182p1, g182p8] : List (Rule (edge g182))).get 14 0 6 (by decide) (by decide)

def g180p2 : Rule (edge g180) :=
  labelled_rule g180 g4 g182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg182) (by decide) (by decide)

def g189 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

def g189p5 : Rule (edge g189) :=
  labelled_rule g189 g4 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg181) (by decide) (by decide)

def g189p1 : Rule (edge g189) :=
  labelled_rule g189 g9 g69 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @boundg9) (by exact @boundg69) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 12 :=
  by_window ([g189p5, g189p1] : List (Rule (edge g189))).get 12 0 6 (by decide) (by decide)

def g180p8 : Rule (edge g180) :=
  labelled_rule g180 g21 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg21) (by exact @boundg189) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 16 :=
  by_window ([g180p5, g180p2, g180p8] : List (Rule (edge g180))).get 16 0 7 (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 16 :=
  combine_pieces g179 g180 g66 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg180) (by exact @boundg66) (by decide) (by decide)

def g174p1 : Rule (edge g174) :=
  labelled_rule g174 g4 g179 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg179) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 20 :=
  by_window ([g174p8, g174p1] : List (Rule (edge g174))).get 20 0 10 (by decide) (by decide)

theorem boundg173 : Universal (edge g173) 20 :=
  combine_pieces g173 g174 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @boundg174) (by exact @boundg18) (by decide) (by decide)

def g169p1 : Rule (edge g169) :=
  labelled_rule g169 g4 g173 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg173) (by decide) (by decide)

theorem targetg169at32 : Universal (edge g169) 32 :=
  ScoreSeed.by_scores ([g169p0, g169p1] : List (Rule (edge g169))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g169) (E:=edge g170) (by decide) targetg169at32mid (by decide))

theorem fixed110s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g38) 0 2 false) 32 :=
  SingleCatalog.placed _ g169 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg169at32) (by decide)

def cell110s0 : ShortWindow.Cell := ⟨110,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g37) 8 true (edge ForkSavingsGroup6.g38) 0
    ForkSavingsGroup6.site110Labels ForkSavingsGroup6.site110Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed110s0)⟩

theorem fixed111s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g38) 0 2 false) 32 :=
  SingleCatalog.placed _ g169 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg169at32) (by decide)

def cell111s0 : ShortWindow.Cell := ⟨111,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g37) 12 true (edge ForkSavingsGroup6.g38) 0
    ForkSavingsGroup6.site111Labels ForkSavingsGroup6.site111Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed111s0)⟩

def g190 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g191 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (6,5), (6,7), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg190at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg190at32mid : PortOrder.Middle (edge g191) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g191) targetg190at32grade 32 12 17 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,false,0), (15,12,true,0), (13,12,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g191) (edge g2) targetg190at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g192 : Edges 17 := [(0,1), (2,1), (3,1), (4,5), (6,5), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g193 : Edges 13 := [(0,1), (2,1), (4,3), (5,3), (6,3), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g194 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (6,3), (6,7), (6,8)]

theorem boundg194 : Universal (edge g194) 10 :=
  combine_pieces g194 g26 g159 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg26) (by exact @boundg159) (by decide) (by decide)

theorem boundg193 : Universal (edge g193) 14 :=
  combine_pieces g193 g17 g194 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg17) (by exact @boundg194) (by decide) (by decide)

theorem boundg192 : Universal (edge g192) 18 :=
  combine_pieces g192 g97 g193 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg97) (by exact @boundg193) (by decide) (by decide)

def g190p0 : Rule (edge g190) :=
  labelled_rule g190 g192 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg192) (by exact @boundg4) (by decide) (by decide)

def g195 : Edges 17 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g196 : Edges 14 := [(1,0), (1,2), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g196p8 : Rule (edge g196) :=
  labelled_rule g196 g31 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg31) (by exact @boundg175) (by decide) (by decide)

def g197 : Edges 13 := [(2,1), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g198 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (8,9), (8,10)]

def g198p5 : Rule (edge g198) :=
  labelled_rule g198 g31 g181 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg31) (by exact @boundg181) (by decide) (by decide)

def g199 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7)]

theorem boundg199 : Universal (edge g199) 12 :=
  combine_pieces g199 g189 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg189) (by exact @boundg21) (by decide) (by decide)

def g198p8 : Rule (edge g198) :=
  labelled_rule g198 g4 g199 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg199) (by decide) (by decide)

def g198p1 : Rule (edge g198) :=
  labelled_rule g198 g9 g30 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @boundg9) (by exact @boundg30) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 15 :=
  by_window ([g198p5, g198p8, g198p1] : List (Rule (edge g198))).get 15 0 7 (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 15 :=
  combine_pieces g197 g198 g66 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg198) (by exact @boundg66) (by decide) (by decide)

def g196p1 : Rule (edge g196) :=
  labelled_rule g196 g4 g197 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg4) (by exact @boundg197) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 20 :=
  by_window ([g196p8, g196p1] : List (Rule (edge g196))).get 20 0 10 (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 20 :=
  combine_pieces g195 g196 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @boundg196) (by exact @boundg18) (by decide) (by decide)

def g190p1 : Rule (edge g190) :=
  labelled_rule g190 g4 g195 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg195) (by decide) (by decide)

theorem targetg190at32 : Universal (edge g190) 32 :=
  ScoreSeed.by_scores ([g190p0, g190p1] : List (Rule (edge g190))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g190) (E:=edge g191) (by decide) targetg190at32mid (by decide))

theorem fixed110s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g38) 0 2 true) 32 :=
  SingleCatalog.placed _ g190 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg190at32) (by decide)

def cell110s1 : ShortWindow.Cell := ⟨110,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g37) 8 true (edge ForkSavingsGroup6.g38) 0
    ForkSavingsGroup6.site110Labels ForkSavingsGroup6.site110Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed110s1)⟩

theorem fixed111s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g38) 0 2 true) 32 :=
  SingleCatalog.placed _ g190 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg190at32) (by decide)

def cell111s1 : ShortWindow.Cell := ⟨111,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g37) 12 true (edge ForkSavingsGroup6.g38) 0
    ForkSavingsGroup6.site111Labels ForkSavingsGroup6.site111Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed111s1)⟩

def g200 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g201 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (9,8), (10,8), (11,8), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle10grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g201) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g201) middle10grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (7,6,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g201) (edge g2) middle10grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g202 : Edges 17 := [(0,1), (2,1), (3,1), (5,4), (5,6), (7,8), (7,9), (7,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg202 : Universal (edge g202) 18 :=
  LeafCertificates.relabel g202 g156 ([8, 7, 9, 10, 4, 5, 6, 1, 0, 2, 3, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg156) (by decide)

def g200p0 : Rule (edge g200) :=
  labelled_rule g200 g202 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg202) (by exact @boundg4) (by decide) (by decide)

def g203 : Edges 17 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (7,8), (7,9), (7,10), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g204 : Edges 14 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

noncomputable def middle11grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g204) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g204) middle11grade 24 10 13 {8}
    [(0,8,true,0), (11,8,false,0), (1,0,false,0), (4,0,false,0), (12,11,false,0), (2,1,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (3,2,true,0), (13,11,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g204) (edge g2) middle11grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g205 : Edges 13 := [(1,0), (1,2), (3,4), (3,5), (3,6), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg205 : Universal (edge g205) 14 :=
  LeafCertificates.relabel g205 g172 ([0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg172) (by decide)

def g204p0 : Rule (edge g204) :=
  labelled_rule g204 g205 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg205) (by exact @boundg4) (by decide) (by decide)

def g206 : Edges 13 := [(1,0), (2,1), (2,3), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g207 : Edges 10 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g208 : Edges 6 := [(1,0), (2,1), (2,3)]

theorem boundg208 : Universal (edge g208) 6 :=
  LeafCertificates.relabel g208 PortBatch.g111 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g207p4 : Rule (edge g207) :=
  labelled_rule g207 g18 g208 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg18) (by exact @boundg208) (by decide) (by decide)

def g207p1 : Rule (edge g207) :=
  labelled_rule g207 g10 g16 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @boundg10) (by exact @boundg16) (by decide) (by decide)

def g209 : Edges 9 := [(1,0), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g210 : Edges 8 := [(1,0), (2,0), (2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg210 : Universal (edge g210) 12 :=
  LeafCertificates.relabel g210 g35 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg35) (by decide)

theorem boundg209 : Universal (edge g209) 12 :=
  combine_pieces g209 g210 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @boundg210) (by exact @boundg2) (by decide) (by decide)

def g207p2 : Rule (edge g207) :=
  labelled_rule g207 g4 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg209) (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 14 :=
  by_window ([g207p4, g207p1, g207p2] : List (Rule (edge g207))).get 14 0 6 (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 14 :=
  combine_pieces g206 g207 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg207) (by exact @boundg9) (by decide) (by decide)

def g204p4 : Rule (edge g204) :=
  labelled_rule g204 g4 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg4) (by exact @boundg206) (by decide) (by decide)

theorem boundg204 : Universal (edge g204) 24 :=
  ScoreSeed.by_scores ([g204p0, g204p4] : List (Rule (edge g204))).get 24 10 13 (by decide) middle11

theorem boundg203 : Universal (edge g203) 24 :=
  combine_pieces g203 g204 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @boundg204) (by exact @boundg18) (by decide) (by decide)

def g200p1 : Rule (edge g200) :=
  labelled_rule g200 g4 g203 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg203) (by decide) (by decide)

def g211 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11)]

def g212 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11)]

def g213 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (5,6)]

theorem boundg213 : Universal (edge g213) 8 :=
  LeafCertificates.relabel g213 PortBatch.g652 ([0, 1, 2, 3, 5, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

noncomputable def a3roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g212) :=
  PortOrder.labelled g212 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g4 g9 g213 g4) (PortOrder.four_bounds g4 g9 g213 g4 (by exact @boundg4) (by exact @boundg9) (by exact @boundg213) (by exact @boundg4))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g212.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g9 g213 g4) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g212))).get ([a3] : List (PortOrder.Rule (edge g212))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 22 :=
  combine_pieces g211 g212 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @boundg212) (by exact @boundg21) (by decide) (by decide)

def g200p12 : Rule (edge g200) :=
  labelled_rule g200 g18 g211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inl 0, .inl 1, .inl 2]).get
    4 22 (by exact @boundg18) (by exact @boundg211) (by decide) (by decide)

theorem proofr112s0 : Universal (edge g200) 32 :=
  ScoreSeed.by_scores ([g200p0, g200p1, g200p12] : List (Rule (edge g200))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g200) (E:=edge g201) (by decide) middle10 (by decide))

theorem fixed112s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g47) 0 2 false) 32 :=
  SingleCatalog.placed _ g200 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr112s0) (by decide)

def cell112s0 : ShortWindow.Cell := ⟨112,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g46) 12 true (edge ForkSavingsGroup6.g47) 0
    ForkSavingsGroup6.site112Labels ForkSavingsGroup6.site112Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed112s0)⟩

def g214 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g215 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

def targetg214at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg214at32mid : PortOrder.Middle (edge g215) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g215) targetg214at32grade 32 12 17 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (15,12,true,0), (13,12,false,0), (3,2,true,0), (4,2,true,0), (16,15,true,0), (17,15,true,0), (7,6,false,0), (14,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g215) (edge g2) targetg214at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g216 : Edges 17 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g217 : Edges 13 := [(1,0), (1,2), (4,3), (5,3), (6,3), (7,8), (7,9), (10,7), (11,10), (12,10)]

theorem boundg217 : Universal (edge g217) 14 :=
  LeafCertificates.relabel g217 g157 ([0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg157) (by decide)

theorem boundg216 : Universal (edge g216) 18 :=
  combine_pieces g216 g97 g217 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg97) (by exact @boundg217) (by decide) (by decide)

def g214p0 : Rule (edge g214) :=
  labelled_rule g214 g216 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg216) (by exact @boundg4) (by decide) (by decide)

def g218 : Edges 17 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g219 : Edges 14 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g220 : Edges 10 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4)]

def g221 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4)]

def g222 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg222 : Universal (edge g222) 4 :=
  LeafCertificates.relabel g222 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g221p4 : Rule (edge g221) :=
  labelled_rule g221 g9 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @boundg9) (by exact @boundg222) (by decide) (by decide)

def g223 : Edges 7 := [(1,0), (3,0), (4,3), (5,3), (6,3)]

theorem boundg223 : Universal (edge g223) 8 :=
  combine_pieces g223 g43 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg43) (by exact @boundg2) (by decide) (by decide)

def g221p2 : Rule (edge g221) :=
  labelled_rule g221 g4 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg223) (by decide) (by decide)

def g221p1 : Rule (edge g221) :=
  labelled_rule g221 g10 g14 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 7 (by exact @boundg10) (by exact @boundg14) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 10 :=
  by_window ([g221p4, g221p2, g221p1] : List (Rule (edge g221))).get 10 0 4 (by decide) (by decide)

theorem boundg220 : Universal (edge g220) 10 :=
  combine_pieces g220 g221 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @boundg221) (by exact @boundg21) (by decide) (by decide)

def g219p8 : Rule (edge g219) :=
  labelled_rule g219 g18 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg18) (by exact @boundg220) (by decide) (by decide)

def g219p1 : Rule (edge g219) :=
  labelled_rule g219 g10 g180 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @boundg10) (by exact @boundg180) (by decide) (by decide)

def g224 : Edges 13 := [(1,0), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g225 : Edges 12 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (10,9), (11,9)]

def g226 : Edges 8 := [(1,0), (2,0), (3,2), (4,2), (5,2)]

theorem boundg226 : Universal (edge g226) 8 :=
  LeafCertificates.relabel g226 g145 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @boundg145) (by decide)

def g225p6 : Rule (edge g225) :=
  labelled_rule g225 g18 g226 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg18) (by exact @boundg226) (by decide) (by decide)

def g225p1 : Rule (edge g225) :=
  labelled_rule g225 g4 g180 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg4) (by exact @boundg180) (by decide) (by decide)

def g227 : Edges 9 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8)]

def g228 : Edges 9 := [(0,1), (0,2), (0,6), (2,3), (2,4), (2,5), (7,6), (8,6)]

noncomputable def middle12grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g228) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g228) middle12grade 14 6 7 {2}
    [(0,2,false,0), (3,2,true,0), (1,0,true,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g228) (edge g2) middle12grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g229 : Edges 8 := [(2,1), (3,1), (4,1), (5,6), (5,7)]

def g230 : Edges 4 := [(1,2), (1,3)]

theorem boundg230 : Universal (edge g230) 4 :=
  LeafCertificates.relabel g230 PortBatch.g550 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg229 : Universal (edge g229) 8 :=
  combine_pieces g229 g17 g230 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg17) (by exact @boundg230) (by decide) (by decide)

def g227p0 : Rule (edge g227) :=
  labelled_rule g227 g229 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg229) (by exact @boundg4) (by decide) (by decide)

def g227p6 : Rule (edge g227) :=
  labelled_rule g227 g4 g226 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg226) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 14 :=
  ScoreSeed.by_scores ([g227p0, g227p6] : List (Rule (edge g227))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g227) (E:=edge g228) (by decide) middle12 (by decide))

def g225p9 : Rule (edge g225) :=
  labelled_rule g225 g21 g227 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg21) (by exact @boundg227) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 18 :=
  by_window ([g225p6, g225p1, g225p9] : List (Rule (edge g225))).get 18 0 8 (by decide) (by decide)

theorem boundg224 : Universal (edge g224) 18 :=
  combine_pieces g224 g225 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @boundg225) (by exact @boundg2) (by decide) (by decide)

def g219p2 : Rule (edge g219) :=
  labelled_rule g219 g4 g224 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg224) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 20 :=
  by_window ([g219p8, g219p1, g219p2] : List (Rule (edge g219))).get 20 0 10 (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 20 :=
  combine_pieces g218 g219 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @boundg219) (by exact @boundg18) (by decide) (by decide)

def g214p1 : Rule (edge g214) :=
  labelled_rule g214 g4 g218 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg218) (by decide) (by decide)

theorem targetg214at32 : Universal (edge g214) 32 :=
  ScoreSeed.by_scores ([g214p0, g214p1] : List (Rule (edge g214))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g214) (E:=edge g215) (by decide) targetg214at32mid (by decide))

theorem fixed113s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 2 false) 32 :=
  SingleCatalog.placed _ g214 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg214at32) (by decide)

def cell113s0 : ShortWindow.Cell := ⟨113,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 8 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site113Labels ForkSavingsGroup6.site113Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed113s0)⟩

theorem fixed114s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 2 false) 32 :=
  SingleCatalog.placed _ g214 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg214at32) (by decide)

def cell114s0 : ShortWindow.Cell := ⟨114,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 12 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site114Labels ForkSavingsGroup6.site114Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed114s0)⟩

def g231 : Edges 18 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g232 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

def targetg231at32grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg231at32mid : PortOrder.Middle (edge g232) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g232) targetg231at32grade 32 12 17 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (15,12,true,0), (13,12,false,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g232) (edge g2) targetg231at32grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g233 : Edges 17 := [(0,1), (2,1), (3,1), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g234 : Edges 13 := [(1,0), (1,2), (4,3), (5,3), (6,3), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g235 : Edges 9 := [(1,0), (1,2), (3,4), (3,5), (6,3), (6,7), (6,8)]

def g236 : Edges 3 := [(1,0), (1,2)]

theorem boundg236 : Universal (edge g236) 4 :=
  LeafCertificates.relabel g236 g159 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg159) (by decide)

theorem boundg235 : Universal (edge g235) 10 :=
  combine_pieces g235 g26 g236 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg26) (by exact @boundg236) (by decide) (by decide)

theorem boundg234 : Universal (edge g234) 14 :=
  combine_pieces g234 g17 g235 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @boundg17) (by exact @boundg235) (by decide) (by decide)

theorem boundg233 : Universal (edge g233) 18 :=
  combine_pieces g233 g97 g234 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg97) (by exact @boundg234) (by decide) (by decide)

def g231p0 : Rule (edge g231) :=
  labelled_rule g231 g233 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg233) (by exact @boundg4) (by decide) (by decide)

def g237 : Edges 17 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g238 : Edges 14 := [(1,0), (2,1), (2,3), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g238p8 : Rule (edge g238) :=
  labelled_rule g238 g31 g220 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg31) (by exact @boundg220) (by decide) (by decide)

def g239 : Edges 13 := [(1,0), (3,0), (4,3), (5,3), (6,3), (7,0), (7,8), (7,9), (10,7), (10,11), (10,12)]

def g240 : Edges 12 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,6), (9,10), (9,11)]

def g240p6 : Rule (edge g240) :=
  labelled_rule g240 g31 g226 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg31) (by exact @boundg226) (by decide) (by decide)

def g241 : Edges 11 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8)]

theorem boundg241 : Universal (edge g241) 14 :=
  combine_pieces g241 g227 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg227) (by exact @boundg21) (by decide) (by decide)

def g240p9 : Rule (edge g240) :=
  labelled_rule g240 g4 g241 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg241) (by decide) (by decide)

def g242 : Edges 8 := [(1,0), (2,0), (2,3), (2,4), (5,2), (5,6), (5,7)]

theorem boundg242 : Universal (edge g242) 12 :=
  LeafCertificates.relabel g242 g48 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

def g240p2 : Rule (edge g240) :=
  labelled_rule g240 g9 g242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg9) (by exact @boundg242) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 17 :=
  by_window ([g240p6, g240p9, g240p2] : List (Rule (edge g240))).get 17 0 8 (by decide) (by decide)

theorem boundg239 : Universal (edge g239) 17 :=
  combine_pieces g239 g240 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg240) (by exact @boundg2) (by decide) (by decide)

def g238p2 : Rule (edge g238) :=
  labelled_rule g238 g4 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg4) (by exact @boundg239) (by decide) (by decide)

def g238p1 : Rule (edge g238) :=
  labelled_rule g238 g10 g198 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 15 (by exact @boundg10) (by exact @boundg198) (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 20 :=
  by_window ([g238p8, g238p2, g238p1] : List (Rule (edge g238))).get 20 0 10 (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 20 :=
  combine_pieces g237 g238 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @boundg238) (by exact @boundg18) (by decide) (by decide)

def g231p1 : Rule (edge g231) :=
  labelled_rule g231 g4 g237 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg4) (by exact @boundg237) (by decide) (by decide)

theorem targetg231at32 : Universal (edge g231) 32 :=
  ScoreSeed.by_scores ([g231p0, g231p1] : List (Rule (edge g231))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g231) (E:=edge g232) (by decide) targetg231at32mid (by decide))

theorem fixed113s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 2 true) 32 :=
  SingleCatalog.placed _ g231 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg231at32) (by decide)

def cell113s1 : ShortWindow.Cell := ⟨113,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 8 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site113Labels ForkSavingsGroup6.site113Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed113s1)⟩

theorem fixed114s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g52) 0 2 true) 32 :=
  SingleCatalog.placed _ g231 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @targetg231at32) (by decide)

def cell114s1 : ShortWindow.Cell := ⟨114,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g51) 12 true (edge ForkSavingsGroup6.g52) 0
    ForkSavingsGroup6.site114Labels ForkSavingsGroup6.site114Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed114s1)⟩

def g243 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g244 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (6,5), (6,7), (9,8), (10,8), (11,8), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle13grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g244) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g244) middle13grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,true,0), (6,5,false,0), (9,8,false,0), (7,6,true,0), (10,8,false,0), (11,8,false,0), (3,2,false,0), (4,2,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g244) (edge g2) middle13grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g245 : Edges 17 := [(1,0), (1,2), (1,3), (4,5), (6,5), (7,8), (7,9), (7,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg245 : Universal (edge g245) 18 :=
  LeafCertificates.relabel g245 g216 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg216) (by decide)

def g243p0 : Rule (edge g243) :=
  labelled_rule g243 g245 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg245) (by exact @boundg4) (by decide) (by decide)

def g246 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g247 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g248 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g249 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g250 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (6,5)]

theorem boundg250 : Universal (edge g250) 7 :=
  LeafCertificates.relabel g250 PortPilot.g86 ([4, 0, 1, 2, 3, 6, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g249p5 : Rule (edge g249) :=
  labelled_rule g249 g4 g250 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg250) (by decide) (by decide)

def g249p1 : Rule (edge g249) :=
  labelled_rule g249 g31 g178 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg31) (by exact @boundg178) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 11 :=
  by_window ([g249p5, g249p1] : List (Rule (edge g249))).get 11 0 4 (by decide) (by decide)

theorem boundg248 : Universal (edge g248) 11 :=
  combine_pieces g248 g249 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg249) (by exact @boundg21) (by decide) (by decide)

def g247p8 : Rule (edge g247) :=
  labelled_rule g247 g18 g248 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg18) (by exact @boundg248) (by decide) (by decide)

def g251 : Edges 13 := [(1,0), (4,0), (4,5), (6,5), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g252 : Edges 11 := [(1,0), (2,0), (2,3), (4,3), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g253 : Edges 10 := [(1,0), (3,2), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

theorem boundg253 : Universal (edge g253) 12 :=
  combine_pieces g253 g210 g66 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg210) (by exact @boundg66) (by decide) (by decide)

def g252p2 : Rule (edge g252) :=
  labelled_rule g252 g4 g253 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg253) (by decide) (by decide)

def g254 : Edges 7 := [(1,0), (2,0), (2,3), (4,3)]

def g255 : Edges 5 := [(1,0), (2,0), (2,3), (4,3)]

theorem boundg255 : Universal (edge g255) 8 :=
  LeafCertificates.relabel g255 PortBatch.g603 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg603) (by decide)

theorem boundg254 : Universal (edge g254) 8 :=
  combine_pieces g254 g255 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    8 2 (by exact @boundg255) (by exact @boundg21) (by decide) (by decide)

def g252p5 : Rule (edge g252) :=
  labelled_rule g252 g18 g254 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg18) (by exact @boundg254) (by decide) (by decide)

theorem boundg252 : Universal (edge g252) 16 :=
  by_window ([g252p2, g252p5] : List (Rule (edge g252))).get 16 0 8 (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 16 :=
  combine_pieces g251 g252 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg252) (by exact @boundg21) (by decide) (by decide)

def g247p2 : Rule (edge g247) :=
  labelled_rule g247 g4 g251 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg251) (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 22 :=
  by_window ([g247p8, g247p2] : List (Rule (edge g247))).get 22 0 11 (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 22 :=
  combine_pieces g246 g247 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @boundg247) (by exact @boundg9) (by decide) (by decide)

def g243p8 : Rule (edge g243) :=
  labelled_rule g243 g4 g246 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg246) (by decide) (by decide)

theorem proofr115s0 : Universal (edge g243) 32 :=
  ScoreSeed.by_scores ([g243p0, g243p8] : List (Rule (edge g243))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g243) (E:=edge g244) (by decide) middle13 (by decide))

theorem fixed115s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g65) 0 2 false) 32 :=
  SingleCatalog.placed _ g243 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr115s0) (by decide)

def cell115s0 : ShortWindow.Cell := ⟨115,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g64) 12 true (edge ForkSavingsGroup6.g65) 0
    ForkSavingsGroup6.site115Labels ForkSavingsGroup6.site115Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed115s0)⟩

def g256 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g257 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (6,5), (6,7), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle14grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g257) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g257) middle14grade 32 12 17 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (15,12,true,0), (13,12,false,0), (3,2,false,0), (7,6,true,0), (16,15,true,0), (17,15,true,0), (4,2,false,0), (14,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g257) (edge g2) middle14grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g258 : Edges 17 := [(1,0), (1,2), (1,3), (4,5), (6,5), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg258 : Universal (edge g258) 18 :=
  LeafCertificates.relabel g258 g202 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg202) (by decide)

def g256p0 : Rule (edge g256) :=
  labelled_rule g256 g258 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg258) (by exact @boundg4) (by decide) (by decide)

def g256p1 : Rule (edge g256) :=
  labelled_rule g256 g31 g174 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 20 (by exact @boundg31) (by exact @boundg174) (by decide) (by decide)

def g259 : Edges 17 := [(1,0), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g260 : Edges 15 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

noncomputable def middle15grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g260) 26 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g260) middle15grade 26 12 13 {9}
    [(0,9,true,0), (10,9,true,0), (12,9,false,0), (1,0,false,0), (2,0,false,0), (5,0,false,0), (13,12,false,0), (14,12,false,0), (3,2,true,0), (6,5,false,0), (7,5,false,0), (4,3,false,0), (8,5,false,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g260) (edge g2) middle15grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g261 : Edges 14 := [(1,2), (3,2), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g262 : Edges 10 := [(1,2), (3,2), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g263 : Edges 4 := [(1,2), (3,2)]

theorem boundg263 : Universal (edge g263) 4 :=
  LeafCertificates.relabel g263 g230 ([0, 2, 1, 3]).get true (by decide) (by decide) (by exact @boundg230) (by decide)

theorem boundg262 : Universal (edge g262) 10 :=
  combine_pieces g262 g8 g263 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg8) (by exact @boundg263) (by decide) (by decide)

theorem boundg261 : Universal (edge g261) 14 :=
  combine_pieces g261 g17 g262 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 10 (by exact @boundg17) (by exact @boundg262) (by decide) (by decide)

def g260p0 : Rule (edge g260) :=
  labelled_rule g260 g261 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg261) (by exact @boundg4) (by decide) (by decide)

def g264 : Edges 14 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

theorem boundg264 : Universal (edge g264) 18 :=
  combine_pieces g264 g225 g66 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @boundg225) (by exact @boundg66) (by decide) (by decide)

def g260p2 : Rule (edge g260) :=
  labelled_rule g260 g4 g264 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg4) (by exact @boundg264) (by decide) (by decide)

def g265 : Edges 11 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5)]

def g266 : Edges 9 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5)]

def g267 : Edges 9 := [(0,1), (0,2), (0,5), (3,2), (3,4), (5,6), (5,7), (5,8)]

noncomputable def middle16grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g267) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g267) middle16grade 14 6 7 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g267) (edge g2) middle16grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g268 : Edges 8 := [(1,2), (3,2), (5,4), (6,4), (7,4)]

theorem boundg268 : Universal (edge g268) 8 :=
  combine_pieces g268 g17 g263 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg17) (by exact @boundg263) (by decide) (by decide)

def g266p0 : Rule (edge g266) :=
  labelled_rule g266 g268 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg268) (by exact @boundg4) (by decide) (by decide)

def g269 : Edges 8 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4)]

theorem boundg269 : Universal (edge g269) 8 :=
  combine_pieces g269 g43 g66 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg43) (by exact @boundg66) (by decide) (by decide)

def g266p2 : Rule (edge g266) :=
  labelled_rule g266 g4 g269 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg269) (by decide) (by decide)

theorem boundg266 : Universal (edge g266) 14 :=
  ScoreSeed.by_scores ([g266p0, g266p2] : List (Rule (edge g266))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g266) (E:=edge g267) (by decide) middle16 (by decide))

theorem boundg265 : Universal (edge g265) 14 :=
  combine_pieces g265 g266 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @boundg266) (by exact @boundg21) (by decide) (by decide)

def g260p9 : Rule (edge g260) :=
  labelled_rule g260 g18 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg18) (by exact @boundg265) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 26 :=
  ScoreSeed.by_scores ([g260p0, g260p2, g260p9] : List (Rule (edge g260))).get 26 12 13 (by decide) middle15

theorem boundg259 : Universal (edge g259) 26 :=
  combine_pieces g259 g260 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg260) (by exact @boundg21) (by decide) (by decide)

def g256p2 : Rule (edge g256) :=
  labelled_rule g256 g4 g259 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg259) (by decide) (by decide)

theorem proofr116s0 : Universal (edge g256) 32 :=
  ScoreSeed.by_scores ([g256p0, g256p1, g256p2] : List (Rule (edge g256))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g256) (E:=edge g257) (by decide) middle14 (by decide))

theorem fixed116s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 2 false) 32 :=
  SingleCatalog.placed _ g256 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr116s0) (by decide)

def cell116s0 : ShortWindow.Cell := ⟨116,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 8 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site116Labels ForkSavingsGroup6.site116Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed116s0)⟩

theorem fixed117s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 2 false) 32 :=
  SingleCatalog.placed _ g256 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr116s0) (by decide)

def cell117s0 : ShortWindow.Cell := ⟨117,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 12 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site117Labels ForkSavingsGroup6.site117Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed117s0)⟩

def g270 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g271 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (6,5), (6,7), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle17grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g271) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g271) middle17grade 32 12 17 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (15,12,true,0), (13,12,false,0), (3,2,false,0), (4,2,false,0), (7,6,true,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g271) (edge g2) middle17grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g272 : Edges 17 := [(1,0), (1,2), (1,3), (4,5), (6,5), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg272 : Universal (edge g272) 18 :=
  combine_pieces g272 g69 g193 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg69) (by exact @boundg193) (by decide) (by decide)

def g270p0 : Rule (edge g270) :=
  labelled_rule g270 g272 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg272) (by exact @boundg4) (by decide) (by decide)

def g270p1 : Rule (edge g270) :=
  labelled_rule g270 g31 g196 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 20 (by exact @boundg31) (by exact @boundg196) (by decide) (by decide)

def g273 : Edges 17 := [(1,0), (4,0), (4,5), (6,5), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g274 : Edges 15 := [(1,0), (2,0), (2,3), (4,3), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,9), (12,13), (12,14)]

noncomputable def middle18grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g274) 26 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g274) middle18grade 26 12 13 {9}
    [(0,9,true,0), (10,9,true,0), (12,9,false,0), (1,0,false,0), (2,0,false,0), (5,0,false,0), (13,12,true,0), (14,12,true,0), (3,2,true,0), (6,5,false,0), (7,5,false,0), (4,3,false,0), (8,5,false,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g274) (edge g2) middle18grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g275 : Edges 14 := [(1,2), (3,2), (5,4), (6,4), (7,4), (8,9), (8,10), (11,8), (11,12), (11,13)]

def g276 : Edges 10 := [(1,2), (3,2), (4,5), (4,6), (7,4), (7,8), (7,9)]

theorem boundg276 : Universal (edge g276) 10 :=
  combine_pieces g276 g26 g263 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg26) (by exact @boundg263) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 14 :=
  combine_pieces g275 g17 g276 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 10 (by exact @boundg17) (by exact @boundg276) (by decide) (by decide)

def g274p0 : Rule (edge g274) :=
  labelled_rule g274 g275 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg275) (by exact @boundg4) (by decide) (by decide)

def g277 : Edges 14 := [(1,0), (3,2), (4,0), (5,4), (6,4), (7,4), (8,0), (8,9), (8,10), (11,8), (11,12), (11,13)]

theorem boundg277 : Universal (edge g277) 17 :=
  combine_pieces g277 g240 g66 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg240) (by exact @boundg66) (by decide) (by decide)

def g274p2 : Rule (edge g274) :=
  labelled_rule g274 g4 g277 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg4) (by exact @boundg277) (by decide) (by decide)

def g274p9 : Rule (edge g274) :=
  labelled_rule g274 g31 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg31) (by exact @boundg265) (by decide) (by decide)

theorem boundg274 : Universal (edge g274) 26 :=
  ScoreSeed.by_scores ([g274p0, g274p2, g274p9] : List (Rule (edge g274))).get 26 12 13 (by decide) middle18

theorem boundg273 : Universal (edge g273) 26 :=
  combine_pieces g273 g274 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @boundg274) (by exact @boundg21) (by decide) (by decide)

def g270p2 : Rule (edge g270) :=
  labelled_rule g270 g4 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @boundg4) (by exact @boundg273) (by decide) (by decide)

theorem proofr116s1 : Universal (edge g270) 32 :=
  ScoreSeed.by_scores ([g270p0, g270p1, g270p2] : List (Rule (edge g270))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g270) (E:=edge g271) (by decide) middle17 (by decide))

theorem fixed116s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 2 true) 32 :=
  SingleCatalog.placed _ g270 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr116s1) (by decide)

def cell116s1 : ShortWindow.Cell := ⟨116,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 8 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site116Labels ForkSavingsGroup6.site116Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed116s1)⟩

theorem fixed117s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g71) 0 2 true) 32 :=
  SingleCatalog.placed _ g270 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr116s1) (by decide)

def cell117s1 : ShortWindow.Cell := ⟨117,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g70) 12 true (edge ForkSavingsGroup6.g71) 0
    ForkSavingsGroup6.site117Labels ForkSavingsGroup6.site117Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed117s1)⟩

def g278 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g279 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (9,8), (10,8), (11,8), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle19grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g279) 32 10 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g279) middle19grade 32 10 17 {15}
    [(12,15,false,0), (0,12,false,0), (13,12,false,0), (1,0,true,0), (5,0,true,0), (8,0,true,0), (2,1,true,0), (6,5,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (14,12,false,0), (16,15,true,0), (17,15,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g279) (edge g2) middle19grade {15} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g280 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (7,9), (7,10), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg280 : Universal (edge g280) 18 :=
  LeafCertificates.relabel g280 g171 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg171) (by decide)

def g278p0 : Rule (edge g278) :=
  labelled_rule g278 g280 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg280) (by exact @boundg4) (by decide) (by decide)

def g281 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g282 : Edges 14 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (11,8), (12,11), (13,11)]

def g283 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g284 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g285 : Edges 7 := [(1,0), (4,0), (5,4), (5,6)]

def g286 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg286 : Universal (edge g286) 5 :=
  LeafCertificates.relabel g286 g89 ([3, 4, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg89) (by decide)

theorem boundg285 : Universal (edge g285) 7 :=
  combine_pieces g285 g286 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg286) (by exact @boundg21) (by decide) (by decide)

def g284p2 : Rule (edge g284) :=
  labelled_rule g284 g4 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg285) (by decide) (by decide)

def g284p1 : Rule (edge g284) :=
  labelled_rule g284 g31 g222 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg31) (by exact @boundg222) (by decide) (by decide)

theorem boundg284 : Universal (edge g284) 11 :=
  by_window ([g284p2, g284p1] : List (Rule (edge g284))).get 11 0 4 (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 11 :=
  combine_pieces g283 g284 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @boundg284) (by exact @boundg21) (by decide) (by decide)

def g282p8 : Rule (edge g282) :=
  labelled_rule g282 g18 g283 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg18) (by exact @boundg283) (by decide) (by decide)

def g287 : Edges 13 := [(1,0), (4,0), (5,4), (5,6), (7,0), (7,8), (7,9), (10,7), (11,10), (12,10)]

def g288 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (5,0), (5,6), (5,7), (8,5), (9,8), (10,8)]

def g289 : Edges 7 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg289 : Universal (edge g289) 7 :=
  LeafCertificates.relabel g289 g285 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @boundg285) (by decide)

def g288p5 : Rule (edge g288) :=
  labelled_rule g288 g18 g289 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg18) (by exact @boundg289) (by decide) (by decide)

def g290 : Edges 10 := [(1,0), (2,0), (4,0), (4,5), (4,6), (7,4), (8,7), (9,7)]

def g291 : Edges 9 := [(1,0), (2,0), (3,0), (3,4), (3,5), (6,3), (7,6), (8,6)]

def g292 : Edges 8 := [(2,3), (2,4), (5,2), (6,5), (7,5)]

theorem boundg292 : Universal (edge g292) 8 :=
  combine_pieces g292 g8 g21 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg8) (by exact @boundg21) (by decide) (by decide)

def g291p0 : Rule (edge g291) :=
  labelled_rule g291 g292 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg292) (by exact @boundg4) (by decide) (by decide)

def g293 : Edges 5 := [(1,0), (2,0)]

theorem boundg293 : Universal (edge g293) 5 :=
  LeafCertificates.relabel g293 PendantCases.g701 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PendantCases.boundg701) (by decide)

def g291p3 : Rule (edge g291) :=
  labelled_rule g291 g18 g293 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg18) (by exact @boundg293) (by decide) (by decide)

theorem boundg291 : Universal (edge g291) 13 :=
  by_window ([g291p0, g291p3] : List (Rule (edge g291))).get 13 4 0 (by decide) (by decide)

theorem boundg290 : Universal (edge g290) 13 :=
  combine_pieces g290 g291 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @boundg291) (by exact @boundg2) (by decide) (by decide)

def g288p3 : Rule (edge g288) :=
  labelled_rule g288 g4 g290 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg290) (by decide) (by decide)

def g288p2 : Rule (edge g288) :=
  labelled_rule g288 g10 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 12 (by exact @boundg10) (by exact @boundg210) (by decide) (by decide)

theorem boundg288 : Universal (edge g288) 16 :=
  by_window ([g288p5, g288p3, g288p2] : List (Rule (edge g288))).get 16 0 7 (by decide) (by decide)

theorem boundg287 : Universal (edge g287) 16 :=
  combine_pieces g287 g288 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg288) (by exact @boundg21) (by decide) (by decide)

def g282p2 : Rule (edge g282) :=
  labelled_rule g282 g4 g287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg287) (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 22 :=
  by_window ([g282p8, g282p2] : List (Rule (edge g282))).get 22 0 11 (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 22 :=
  combine_pieces g281 g282 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @boundg282) (by exact @boundg9) (by decide) (by decide)

def g278p8 : Rule (edge g278) :=
  labelled_rule g278 g4 g281 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg4) (by exact @boundg281) (by decide) (by decide)

theorem proofr118s0 : Universal (edge g278) 32 :=
  ScoreSeed.by_scores ([g278p0, g278p8] : List (Rule (edge g278))).get 32 14 21 (by decide) (PortOrder.turn_middle (D:=edge g278) (E:=edge g279) (by decide) middle19 (by decide))

theorem fixed118s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g80) 0 2 false) 32 :=
  SingleCatalog.placed _ g278 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr118s0) (by decide)

def cell118s0 : ShortWindow.Cell := ⟨118,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g79) 12 true (edge ForkSavingsGroup6.g80) 0
    ForkSavingsGroup6.site118Labels ForkSavingsGroup6.site118Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed118s0)⟩

def g294 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (16,15), (17,15)]

def g295 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (15,16), (15,17)]

noncomputable def middle20grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g295) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g295) middle20grade 32 12 17 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (15,12,true,0), (13,12,false,0), (3,2,false,0), (4,2,false,0), (16,15,true,0), (17,15,true,0), (7,6,false,0), (14,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g295) (edge g2) middle20grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g296 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (15,14), (16,14)]

theorem boundg296 : Universal (edge g296) 18 :=
  LeafCertificates.relabel g296 g258 ([8, 7, 9, 10, 4, 5, 6, 1, 0, 2, 3, 14, 15, 16, 11, 12, 13]).get true (by decide) (by decide) (by exact @boundg258) (by decide)

def g294p0 : Rule (edge g294) :=
  labelled_rule g294 g296 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg296) (by exact @boundg4) (by decide) (by decide)

def g294p1 : Rule (edge g294) :=
  labelled_rule g294 g31 g219 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 20 (by exact @boundg31) (by exact @boundg219) (by decide) (by decide)

def g297 : Edges 17 := [(1,0), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (15,14), (16,14)]

def g298 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,9), (13,12), (14,12)]

def g299 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5)]

def g300 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5)]

def g300p5 : Rule (edge g300) :=
  labelled_rule g300 g9 g286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @boundg9) (by exact @boundg286) (by decide) (by decide)

def g300p1 : Rule (edge g300) :=
  labelled_rule g300 g4 g221 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg221) (by decide) (by decide)

def g300p2 : Rule (edge g300) :=
  labelled_rule g300 g10 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg10) (by exact @boundg43) (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 12 :=
  by_window ([g300p5, g300p1, g300p2] : List (Rule (edge g300))).get 12 0 5 (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 12 :=
  combine_pieces g299 g300 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    12 2 (by exact @boundg300) (by exact @boundg21) (by decide) (by decide)

def g298p9 : Rule (edge g298) :=
  labelled_rule g298 g18 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg18) (by exact @boundg299) (by decide) (by decide)

def g298p1 : Rule (edge g298) :=
  labelled_rule g298 g4 g219 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg4) (by exact @boundg219) (by decide) (by decide)

theorem boundg298 : Universal (edge g298) 24 :=
  by_window ([g298p9, g298p1] : List (Rule (edge g298))).get 24 0 12 (by decide) (by decide)

theorem boundg297 : Universal (edge g297) 24 :=
  combine_pieces g297 g298 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @boundg298) (by exact @boundg21) (by decide) (by decide)

def g294p2 : Rule (edge g294) :=
  labelled_rule g294 g4 g297 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg297) (by decide) (by decide)

theorem proofr119s0 : Universal (edge g294) 32 :=
  ScoreSeed.by_scores ([g294p0, g294p1, g294p2] : List (Rule (edge g294))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g294) (E:=edge g295) (by decide) middle20 (by decide))

theorem fixed119s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 2 false) 32 :=
  SingleCatalog.placed _ g294 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr119s0) (by decide)

def cell119s0 : ShortWindow.Cell := ⟨119,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 8 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site119Labels ForkSavingsGroup6.site119Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed119s0)⟩

theorem fixed120s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 2 false) 32 :=
  SingleCatalog.placed _ g294 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr119s0) (by decide)

def cell120s0 : ShortWindow.Cell := ⟨120,2,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 12 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site120Labels ForkSavingsGroup6.site120Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 2 32
    (by exact @fixed120s0)⟩

def g301 : Edges 18 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (9,8), (10,8), (11,8), (12,0), (12,13), (12,14), (15,12), (15,16), (15,17)]

def g302 : Edges 18 := [(0,1), (0,5), (0,8), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,9), (8,10), (8,11), (12,15), (13,12), (14,12), (16,15), (17,15)]

noncomputable def middle21grade : Fin 18 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g302) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g302) middle21grade 32 12 17 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (15,12,true,0), (13,12,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (16,15,false,0), (17,15,false,0), (14,12,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g302) (edge g2) middle21grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g303 : Edges 17 := [(1,0), (1,2), (1,3), (5,4), (5,6), (8,7), (9,7), (10,7), (11,12), (11,13), (14,11), (14,15), (14,16)]

theorem boundg303 : Universal (edge g303) 18 :=
  combine_pieces g303 g69 g234 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11, .inr 12]).get
    6 14 (by exact @boundg69) (by exact @boundg234) (by decide) (by decide)

def g301p0 : Rule (edge g301) :=
  labelled_rule g301 g303 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg303) (by exact @boundg4) (by decide) (by decide)

def g301p1 : Rule (edge g301) :=
  labelled_rule g301 g31 g238 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 20 (by exact @boundg31) (by exact @boundg238) (by decide) (by decide)

def g304 : Edges 17 := [(1,0), (4,0), (5,4), (5,6), (7,0), (8,7), (9,7), (10,7), (11,0), (11,12), (11,13), (14,11), (14,15), (14,16)]

def g305 : Edges 15 := [(1,0), (2,0), (3,2), (3,4), (5,0), (6,5), (7,5), (8,5), (9,0), (9,10), (9,11), (12,9), (12,13), (12,14)]

def g305p9 : Rule (edge g305) :=
  labelled_rule g305 g31 g299 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg31) (by exact @boundg299) (by decide) (by decide)

def g305p1 : Rule (edge g305) :=
  labelled_rule g305 g4 g238 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg4) (by exact @boundg238) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 24 :=
  by_window ([g305p9, g305p1] : List (Rule (edge g305))).get 24 0 12 (by decide) (by decide)

theorem boundg304 : Universal (edge g304) 24 :=
  combine_pieces g304 g305 g21 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @boundg305) (by exact @boundg21) (by decide) (by decide)

def g301p2 : Rule (edge g301) :=
  labelled_rule g301 g4 g304 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @boundg4) (by exact @boundg304) (by decide) (by decide)

theorem proofr119s1 : Universal (edge g301) 32 :=
  ScoreSeed.by_scores ([g301p0, g301p1, g301p2] : List (Rule (edge g301))).get 32 14 19 (by decide) (PortOrder.turn_middle (D:=edge g301) (E:=edge g302) (by decide) middle21 (by decide))

theorem fixed119s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 2 true) 32 :=
  SingleCatalog.placed _ g301 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr119s1) (by decide)

def cell119s1 : ShortWindow.Cell := ⟨119,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 8 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site119Labels ForkSavingsGroup6.site119Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed119s1)⟩

theorem fixed120s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup6.g86) 0 2 true) 32 :=
  SingleCatalog.placed _ g301 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14]).get) ([15, 16, 17]).get) false
    (by decide) (by decide) (by exact @proofr119s1) (by decide)

def cell120s1 : ShortWindow.Cell := ⟨120,2,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup6.g85) 12 true (edge ForkSavingsGroup6.g86) 0
    ForkSavingsGroup6.site120Labels ForkSavingsGroup6.site120Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 2 32
    (by exact @fixed120s1)⟩

def cells : List ShortWindow.Cell := [cell100s0, cell100s1, cell101s0, cell101s1, cell103s1, cell103s0, cell104s1, cell104s0, cell105s1, cell105s0, cell106s1, cell106s0, cell107s0, cell107s1, cell109s0, cell110s0, cell111s0, cell110s1, cell111s1, cell112s0, cell113s0, cell114s0, cell113s1, cell114s1, cell115s0, cell116s0, cell117s0, cell116s1, cell117s1, cell118s0, cell119s0, cell120s0, cell119s1, cell120s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT2Group5
