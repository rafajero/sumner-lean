import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group1
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,9), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (10,9), (11,9), (12,1), (13,12), (13,14), (13,15)]

def g1 : Edges 16 := [(1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (9,0), (9,10), (9,11), (12,13), (14,13), (15,13)]

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g1) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) middle0grade 28 8 15 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,false,0), (7,6,false,0), (10,9,true,0), (11,9,true,0), (13,12,true,0), (8,6,false,0), (14,13,false,0), (15,13,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 15 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8), (12,11), (12,13), (12,14)]

def g4 : Edges 0 := []

def g5 : Edges 4 := [(0,1), (2,1), (3,1)]

def g6 : Edges 11 := [(1,0), (2,0), (3,0), (4,5), (4,6), (8,7), (8,9), (8,10)]

theorem boundg5 : Universal (edge g5) 6 :=
  LeafCertificates.relabel g5 PortPilot.g40 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g7 : Edges 4 := [(1,0), (2,0), (3,0)]

def g8 : Edges 7 := [(0,1), (0,2), (4,3), (4,5), (4,6)]

theorem boundg7 : Universal (edge g7) 6 :=
  LeafCertificates.relabel g7 g5 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg5) (by decide)

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 PortBatch.g655 ([4, 5, 6, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg6 : Universal (edge g6) 12 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  combine_pieces g3 g5 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g9 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,8), (11,0), (12,11), (12,13), (12,14)]

def g10 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (9,8), (9,10), (9,11)]

def g11 : Edges 3 := [(1,0), (2,0)]

def g12 : Edges 12 := [(0,1), (0,5), (0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (8,9), (10,9), (11,9)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g12) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g12) middle1grade 20 8 11 {1}
    [(0,1,false,0), (5,0,true,0), (8,0,true,0), (6,5,false,0), (7,5,false,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g12) (edge g2) middle1grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g10p0 : Rule (edge g10) :=
  labelled_rule g10 g6 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg6) (by exact @boundg4) (by decide) (by decide)

def g13 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (7,0), (8,7), (8,9), (8,10)]

def g14 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (6,7), (6,8)]

def g15 : Edges 2 := []

def g16 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

def g17 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,0)]

def g18 : Edges 3 := []

def g19 : Edges 2 := [(1,0)]

theorem boundg18 : Universal (edge g18) 3 :=
  LeafCertificates.relabel g18 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg19 : Universal (edge g19) 2 :=
  LeafCertificates.relabel g19 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g18 g19 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

def g20 : Edges 5 := [(1,0), (2,1), (3,1), (4,0)]

theorem boundg20 : Universal (edge g20) 5 :=
  LeafCertificates.relabel g20 PortBatch.g358 ([1, 0, 3, 4, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

def g17p2 : Rule (edge g17) :=
  labelled_rule g17 g4 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg20) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 8 :=
  by_window ([g17p1, g17p2] : List (Rule (edge g17))).get 8 0 2 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 2 :=
  LeafCertificates.relabel g15 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg16 : Universal (edge g16) 8 :=
  combine_pieces g16 g17 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg17) (by exact @boundg15) (by decide) (by decide)

def g14p6 : Rule (edge g14) :=
  labelled_rule g14 g4 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg16) (by decide) (by decide)

def g21 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg21 : Universal (edge g21) 7 :=
  LeafCertificates.relabel g21 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g18 g21 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @boundg18) (by exact @boundg21) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 14 :=
  by_window ([g14p6, g14p1] : List (Rule (edge g14))).get 14 0 7 (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 14 :=
  combine_pieces g13 g14 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g10p5 : Rule (edge g10) :=
  labelled_rule g10 g4 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg13) (by decide) (by decide)

def g22 : Edges 8 := [(1,0), (1,2), (1,3), (4,0), (5,4), (5,6), (5,7)]

theorem boundg22 : Universal (edge g22) 12 :=
  LeafCertificates.relabel g22 PortBatch.g661 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

def g10p1 : Rule (edge g10) :=
  labelled_rule g10 g18 g22 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @boundg18) (by exact @boundg22) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 20 :=
  ScoreSeed.by_scores ([g10p0, g10p5, g10p1] : List (Rule (edge g10))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g10) (E:=edge g12) (by decide) middle1 (by decide))

theorem boundg11 : Universal (edge g11) 4 :=
  LeafCertificates.relabel g11 PortPilot.g36 ([0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg9 : Universal (edge g9) 20 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g4 g9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg9) (by decide) (by decide)

theorem proofr20s1 : Universal (edge g0) 28 :=
  ScoreSeed.by_scores ([g0p1, g0p0] : List (Rule (edge g0))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) middle0 (by decide))

theorem fixed20s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 0 true) 28 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr20s1) (by decide)

def cell20s1 : ShortWindow.Cell := ⟨20,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 2 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site020Labels ForkSavingsGroup1.site020Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed20s1)⟩

theorem fixed21s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g18) 1 0 true) 28 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr20s1) (by decide)

def cell21s1 : ShortWindow.Cell := ⟨21,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g17) 6 true (edge ForkSavingsGroup1.g18) 1
    ForkSavingsGroup1.site021Labels ForkSavingsGroup1.site021Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed21s1)⟩

def g23 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (13,12), (14,13), (15,13)]

def g24 : Edges 16 := [(0,9), (1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9), (12,13), (13,14), (13,15)]

noncomputable def middle2grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g24) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g24) middle2grade 28 8 15 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,true,0), (7,6,false,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (8,6,false,0), (10,9,false,0), (11,9,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g24) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g25 : Edges 15 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10), (12,11), (13,12), (14,12)]

def g26 : Edges 4 := [(1,0), (1,2), (1,3)]

def g27 : Edges 11 := [(1,0), (2,0), (3,0), (4,5), (4,6), (8,7), (9,8), (10,8)]

theorem boundg26 : Universal (edge g26) 6 :=
  LeafCertificates.relabel g26 g7 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

def g28 : Edges 7 := [(0,1), (0,2), (4,3), (5,4), (6,4)]

theorem boundg28 : Universal (edge g28) 8 :=
  LeafCertificates.relabel g28 PortBatch.g391 ([0, 5, 6, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem boundg27 : Universal (edge g27) 12 :=
  combine_pieces g27 g7 g28 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg7) (by exact @boundg28) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 16 :=
  combine_pieces g25 g26 g27 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg26) (by exact @boundg27) (by decide) (by decide)

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g25 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg25) (by exact @boundg4) (by decide) (by decide)

def g29 : Edges 15 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,0), (8,9), (8,10), (11,1), (12,11), (13,12), (14,12)]

def g30 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,0), (6,7), (6,8), (9,1), (10,9), (11,10), (12,10)]

def g31 : Edges 13 := [(0,6), (1,0), (1,2), (1,9), (2,3), (2,4), (2,5), (7,6), (8,6), (9,10), (10,11), (10,12)]

noncomputable def middle3grade : Fin 13 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g31) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) middle3grade 22 10 12 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (9,1,true,0), (6,0,true,0), (10,9,true,0), (7,6,false,0), (8,6,false,0), (11,10,true,0), (12,10,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g2) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g32 : Edges 12 := [(2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (9,8), (10,9), (11,9)]

def g33 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (6,5), (7,5)]

theorem boundg33 : Universal (edge g33) 9 :=
  LeafCertificates.relabel g33 PortBatch.g374 ([1, 2, 3, 4, 5, 0, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

theorem boundg32 : Universal (edge g32) 13 :=
  combine_pieces g32 g26 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg26) (by exact @boundg33) (by decide) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g32 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg32) (by exact @boundg4) (by decide) (by decide)

def g34 : Edges 9 := [(0,1), (2,0), (2,3), (2,4), (5,1), (6,5), (7,6), (8,6)]

def g35 : Edges 8 := [(0,1), (4,1), (5,4), (6,5), (7,5)]

def g36 : Edges 6 := [(0,1), (2,1), (3,2), (4,3), (5,3)]

def g37 : Edges 5 := [(0,1), (2,1), (3,2), (4,3)]

theorem boundg37 : Universal (edge g37) 5 :=
  PortSmall.certified g37 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 3, 2]).get, ([0, 4, 3, 2, 1]).get, ([1, 2, 0, 4, 3]).get, ([3, 4, 1, 0, 2]).get] (by decide) (by decide) (by decide)

def g36p4 : Rule (edge g36) :=
  labelled_rule g36 g4 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg37) (by decide) (by decide)

def g38 : Edges 3 := [(0,1), (2,1)]

theorem boundg38 : Universal (edge g38) 4 :=
  LeafCertificates.relabel g38 g11 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg11) (by decide)

def g36p3 : Rule (edge g36) :=
  labelled_rule g36 g15 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg15) (by exact @boundg38) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 8 :=
  by_window ([g36p4, g36p3] : List (Rule (edge g36))).get 8 0 4 (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 8 :=
  combine_pieces g35 g36 g15 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg36) (by exact @boundg15) (by decide) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g4 g35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg35) (by decide) (by decide)

def g39 : Edges 3 := [(0,1), (0,2)]

def g40 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg39 : Universal (edge g39) 4 :=
  LeafCertificates.relabel g39 g38 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg38) (by decide)

theorem boundg40 : Universal (edge g40) 6 :=
  LeafCertificates.relabel g40 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g39 g40 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 6 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 12 :=
  by_window ([g34p2, g34p0] : List (Rule (edge g34))).get 12 0 6 (by decide) (by decide)

def g30p2 : Rule (edge g30) :=
  labelled_rule g30 g18 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @boundg18) (by exact @boundg34) (by decide) (by decide)

def g41 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,1), (9,8), (10,9), (11,9)]

def g42 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,7), (9,7)]

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g18 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg18) (by exact @boundg36) (by decide) (by decide)

def g43 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,6), (8,6)]

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g18 g40 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @boundg18) (by exact @boundg40) (by decide) (by decide)

def g44 : Edges 8 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,5), (7,5)]

def g44p5 : Rule (edge g44) :=
  labelled_rule g44 g15 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg15) (by exact @boundg20) (by decide) (by decide)

def g45 : Edges 7 := [(1,0), (2,1), (3,0), (4,3), (5,4), (6,4)]

def g46 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg46 : Universal (edge g46) 4 :=
  LeafCertificates.relabel g46 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g45p4 : Rule (edge g45) :=
  labelled_rule g45 g15 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg15) (by exact @boundg46) (by decide) (by decide)

def g47 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (5,4)]

def g48 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg48 : Universal (edge g48) 4 :=
  LeafCertificates.relabel g48 PortPilot.g12 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g2 g48 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg48) (by decide) (by decide)

def g49 : Edges 5 := [(1,0), (2,0), (3,2), (4,3)]

theorem boundg49 : Universal (edge g49) 5 :=
  LeafCertificates.relabel g49 g37 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg37) (by decide)

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g4 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg49) (by decide) (by decide)

def g50 : Edges 3 := [(1,0), (2,1)]

theorem boundg50 : Universal (edge g50) 3 :=
  LeafCertificates.relabel g50 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g47p3 : Rule (edge g47) :=
  labelled_rule g47 g19 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg19) (by exact @boundg50) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 6 :=
  by_window ([g47p1, g47p2, g47p3] : List (Rule (edge g47))).get 6 0 3 (by decide) (by decide)

def g45p5 : Rule (edge g45) :=
  labelled_rule g45 g4 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg47) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 8 :=
  by_window ([g45p4, g45p5] : List (Rule (edge g45))).get 8 0 4 (by decide) (by decide)

def g44p2 : Rule (edge g44) :=
  labelled_rule g44 g4 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg45) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 10 :=
  by_window ([g44p5, g44p2] : List (Rule (edge g44))).get 10 0 5 (by decide) (by decide)

def g43p2 : Rule (edge g43) :=
  labelled_rule g43 g4 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg44) (by decide) (by decide)

def g43p6 : Rule (edge g43) :=
  labelled_rule g43 g15 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg15) (by exact @boundg17) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  by_window ([g43p1, g43p2, g43p6] : List (Rule (edge g43))).get 12 0 6 (by decide) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g4 g43 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg43) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 16 :=
  by_window ([g42p2, g42p0] : List (Rule (edge g42))).get 16 0 8 (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 16 :=
  combine_pieces g41 g42 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @boundg42) (by exact @boundg15) (by decide) (by decide)

def g30p6 : Rule (edge g30) :=
  labelled_rule g30 g4 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg41) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 22 :=
  ScoreSeed.by_scores ([g30p1, g30p2, g30p6] : List (Rule (edge g30))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge g30) (E:=edge g31) (by decide) middle3 (by decide))

theorem boundg29 : Universal (edge g29) 22 :=
  combine_pieces g29 g30 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg30) (by exact @boundg15) (by decide) (by decide)

def g23p6 : Rule (edge g23) :=
  labelled_rule g23 g4 g29 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg4) (by exact @boundg29) (by decide) (by decide)

def g51 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (5,7), (8,0), (9,8), (10,9), (11,9)]

def g52 : Edges 12 := [(0,1), (0,5), (0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (8,9), (9,10), (9,11)]

noncomputable def middle4grade : Fin 12 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g52) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g52) middle4grade 20 8 11 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (8,0,true,0), (6,5,false,0), (7,5,false,0), (9,8,true,0), (10,9,true,0), (11,9,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g52) (edge g2) middle4grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g27 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg27) (by exact @boundg4) (by decide) (by decide)

def g53 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (7,0), (8,7), (9,8), (10,8)]

theorem boundg53 : Universal (edge g53) 12 :=
  combine_pieces g53 g43 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg43) (by exact @boundg15) (by decide) (by decide)

def g51p5 : Rule (edge g51) :=
  labelled_rule g51 g4 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg53) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 20 :=
  ScoreSeed.by_scores ([g51p0, g51p5] : List (Rule (edge g51))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g51) (E:=edge g52) (by decide) middle4 (by decide))

def g23p0 : Rule (edge g23) :=
  labelled_rule g23 g39 g51 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @boundg39) (by exact @boundg51) (by decide) (by decide)

theorem proofr26s0 : Universal (edge g23) 28 :=
  ScoreSeed.by_scores ([g23p1, g23p6, g23p0] : List (Rule (edge g23))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g23) (E:=edge g24) (by decide) middle2 (by decide))

theorem fixed26s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 0 false) 28 :=
  SingleCatalog.placed _ g23 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr26s0) (by decide)

def cell26s0 : ShortWindow.Cell := ⟨26,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 2 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site026Labels ForkSavingsGroup1.site026Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed26s0)⟩

theorem fixed27s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 0 false) 28 :=
  SingleCatalog.placed _ g23 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr26s0) (by decide)

def cell27s0 : ShortWindow.Cell := ⟨27,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 6 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site027Labels ForkSavingsGroup1.site027Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed27s0)⟩

def g54 : Edges 16 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,0), (9,10), (9,11), (12,1), (13,12), (13,14), (13,15)]

def g55 : Edges 16 := [(0,9), (1,0), (1,2), (1,6), (1,12), (2,3), (2,4), (2,5), (7,6), (8,6), (10,9), (11,9), (12,13), (14,13), (15,13)]

noncomputable def middle5grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g55) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g55) middle5grade 28 8 15 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (12,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (13,12,true,0), (10,9,false,0), (11,9,false,0), (14,13,false,0), (15,13,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g55) (edge g2) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g56 : Edges 15 := [(2,1), (3,1), (4,1), (5,6), (5,7), (8,0), (8,9), (8,10), (12,11), (12,13), (12,14)]

theorem boundg56 : Universal (edge g56) 16 :=
  combine_pieces g56 g26 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg26) (by exact @boundg6) (by decide) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g56 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg56) (by exact @boundg4) (by decide) (by decide)

def g57 : Edges 15 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (11,1), (12,11), (12,13), (12,14)]

def g58 : Edges 13 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8), (9,1), (10,9), (10,11), (10,12)]

def g59 : Edges 13 := [(1,0), (1,2), (1,6), (1,9), (2,3), (2,4), (2,5), (7,6), (8,6), (9,10), (11,10), (12,10)]

noncomputable def middle6grade : Fin 13 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g59) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) middle6grade 22 8 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (9,1,true,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,10,false,0), (12,10,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g2) middle6grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g60 : Edges 12 := [(2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (9,10), (9,11)]

def g61 : Edges 8 := [(1,2), (1,3), (5,4), (5,6), (5,7)]

def g62 : Edges 4 := [(1,2), (1,3)]

theorem boundg62 : Universal (edge g62) 4 :=
  LeafCertificates.relabel g62 PortBatch.g550 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg61 : Universal (edge g61) 8 :=
  combine_pieces g61 g26 g62 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @boundg26) (by exact @boundg62) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 12 :=
  combine_pieces g60 g7 g61 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 8 (by exact @boundg7) (by exact @boundg61) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g60 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg60) (by exact @boundg4) (by decide) (by decide)

def g63 : Edges 12 := [(0,1), (2,1), (3,2), (4,2), (5,2), (8,1), (9,8), (9,10), (9,11)]

def g64 : Edges 10 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (7,9)]

def g65 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1)]

def g66 : Edges 7 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1)]

theorem boundg66 : Universal (edge g66) 10 :=
  LeafCertificates.relabel g66 PendantCases.g648 ([5, 0, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem boundg65 : Universal (edge g65) 10 :=
  combine_pieces g65 g66 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg66) (by exact @boundg15) (by decide) (by decide)

def g64p7 : Rule (edge g64) :=
  labelled_rule g64 g4 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg65) (by decide) (by decide)

def g67 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (3,5)]

def g68 : Edges 5 := [(0,1), (2,1), (3,2), (3,4)]

theorem boundg68 : Universal (edge g68) 5 :=
  PortSmall.certified g68 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 3, 2, 4]).get, ([0, 4, 3, 1, 2]).get, ([1, 2, 4, 3, 0]).get, ([4, 2, 1, 0, 3]).get, ([0, 1, 4, 2, 3]).get, ([0, 3, 2, 1, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g67p4 : Rule (edge g67) :=
  labelled_rule g67 g68 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg68) (by exact @boundg4) (by decide) (by decide)

def g69 : Edges 2 := [(0,1)]

theorem boundg69 : Universal (edge g69) 2 :=
  LeafCertificates.relabel g69 g19 ([1, 0]).get false (by decide) (by decide) (by exact @boundg19) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g39 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 2 (by exact @boundg39) (by exact @boundg69) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 8 :=
  by_window ([g67p4, g67p2] : List (Rule (edge g67))).get 8 4 0 (by decide) (by decide)

def g64p2 : Rule (edge g64) :=
  labelled_rule g64 g18 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg18) (by exact @boundg67) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 16 :=
  by_window ([g64p7, g64p2] : List (Rule (edge g64))).get 16 0 8 (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 16 :=
  combine_pieces g63 g64 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @boundg64) (by exact @boundg15) (by decide) (by decide)

def g58p6 : Rule (edge g58) :=
  labelled_rule g58 g4 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg63) (by decide) (by decide)

def g70 : Edges 9 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,1), (6,7), (6,8)]

def g71 : Edges 9 := [(1,0), (1,2), (1,6), (2,3), (2,4), (2,5), (7,6), (8,6)]

noncomputable def middle7grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g71) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g71) middle7grade 14 6 7 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (7,6,false,0), (8,6,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g71) (edge g2) middle7grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g72 : Edges 8 := [(2,1), (3,1), (4,1), (5,6), (5,7)]

theorem boundg72 : Universal (edge g72) 8 :=
  combine_pieces g72 g7 g62 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg7) (by exact @boundg62) (by decide) (by decide)

def g70p1 : Rule (edge g70) :=
  labelled_rule g70 g72 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg72) (by exact @boundg4) (by decide) (by decide)

def g73 : Edges 8 := [(0,1), (2,1), (3,2), (4,2), (5,2)]

theorem boundg73 : Universal (edge g73) 8 :=
  LeafCertificates.relabel g73 g16 ([5, 0, 1, 2, 3, 4, 6, 7]).get false (by decide) (by decide) (by exact @boundg16) (by decide)

def g70p6 : Rule (edge g70) :=
  labelled_rule g70 g4 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg73) (by decide) (by decide)

theorem boundg70 : Universal (edge g70) 14 :=
  ScoreSeed.by_scores ([g70p1, g70p6] : List (Rule (edge g70))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge g70) (E:=edge g71) (by decide) middle7 (by decide))

def g58p9 : Rule (edge g58) :=
  labelled_rule g58 g39 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @boundg39) (by exact @boundg70) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 22 :=
  ScoreSeed.by_scores ([g58p1, g58p6, g58p9] : List (Rule (edge g58))).get 22 10 13 (by decide) (PortOrder.turn_middle (D:=edge g58) (E:=edge g59) (by decide) middle6 (by decide))

theorem boundg57 : Universal (edge g57) 22 :=
  combine_pieces g57 g58 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @boundg58) (by exact @boundg15) (by decide) (by decide)

def g54p9 : Rule (edge g54) :=
  labelled_rule g54 g4 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg4) (by exact @boundg57) (by decide) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g39 g10 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @boundg39) (by exact @boundg10) (by decide) (by decide)

theorem proofr26s1 : Universal (edge g54) 28 :=
  ScoreSeed.by_scores ([g54p1, g54p9, g54p0] : List (Rule (edge g54))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge g54) (E:=edge g55) (by decide) middle5 (by decide))

theorem fixed26s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 0 true) 28 :=
  SingleCatalog.placed _ g54 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr26s1) (by decide)

def cell26s1 : ShortWindow.Cell := ⟨26,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 2 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site026Labels ForkSavingsGroup1.site026Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed26s1)⟩

theorem fixed27s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g50) 1 0 true) 28 :=
  SingleCatalog.placed _ g54 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr26s1) (by decide)

def cell27s1 : ShortWindow.Cell := ⟨27,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g49) 6 true (edge ForkSavingsGroup1.g50) 1
    ForkSavingsGroup1.site027Labels ForkSavingsGroup1.site027Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed27s1)⟩

def g74 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (13,12), (14,13), (15,13)]

def g75 : Edges 16 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7), (12,13), (13,14), (13,15)]

def targetg74at28grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg74at28mid : PortOrder.Middle (edge g75) 28 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) targetg74at28grade 28 10 15 {2}
    [(1,2,false,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (13,12,true,0), (7,6,true,0), (11,6,true,0), (14,13,true,0), (15,13,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g2) targetg74at28grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 15 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (12,11), (13,12), (14,12)]

def g77 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1)]

theorem boundg77 : Universal (edge g77) 12 :=
  LeafCertificates.relabel g77 PortBatch.g540 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg540) (by decide)

theorem boundg76 : Universal (edge g76) 16 :=
  combine_pieces g76 g77 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 9 (by exact @boundg77) (by exact @boundg33) (by decide) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g76 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg76) (by exact @boundg4) (by decide) (by decide)

def g78 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (12,11), (13,12), (14,12)]

def g79 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,0)]

theorem boundg79 : Universal (edge g79) 10 :=
  LeafCertificates.relabel g79 PortBatch.g546 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg78 : Universal (edge g78) 18 :=
  combine_pieces g78 g79 g43 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7, .inr 8]).get
    10 12 (by exact @boundg79) (by exact @boundg43) (by decide) (by decide)

def g74p0 : Rule (edge g74) :=
  labelled_rule g74 g4 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg4) (by exact @boundg78) (by decide) (by decide)

theorem targetg74at28 : Universal (edge g74) 28 :=
  ScoreSeed.by_scores ([g74p1, g74p0] : List (Rule (edge g74))).get 28 12 17 (by decide) (PortOrder.turn_middle (D:=edge g74) (E:=edge g75) (by decide) targetg74at28mid (by decide))

theorem fixed28s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 0 false) 28 :=
  SingleCatalog.placed _ g74 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg74at28) (by decide)

def cell28s1 : ShortWindow.Cell := ⟨28,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 2 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site028Labels ForkSavingsGroup1.site028Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed28s0)⟩

theorem fixed29s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 0 false) 28 :=
  SingleCatalog.placed _ g74 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg74at28) (by decide)

def cell29s1 : ShortWindow.Cell := ⟨29,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 6 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site029Labels ForkSavingsGroup1.site029Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed29s0)⟩

def g80 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,6), (12,1), (13,12), (13,14), (13,15)]

def g81 : Edges 16 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (6,11), (8,7), (9,7), (10,7), (12,13), (14,13), (15,13)]

noncomputable def middle8grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g81) 28 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g81) middle8grade 28 9 15 {2}
    [(1,2,false,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (13,12,true,0), (7,6,true,0), (11,6,true,0), (14,13,false,0), (15,13,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g81) (edge g2) middle8grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g82 : Edges 15 := [(0,1), (2,1), (3,2), (4,2), (5,2), (6,7), (6,8), (6,9), (11,1), (12,11), (12,13), (12,14)]

def g83 : Edges 5 := [(0,1), (0,2), (0,3)]

theorem boundg83 : Universal (edge g83) 6 :=
  LeafCertificates.relabel g83 PortBatch.g446 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

theorem boundg82 : Universal (edge g82) 16 :=
  combine_pieces g82 g64 g83 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @boundg64) (by exact @boundg83) (by decide) (by decide)

def g80p6 : Rule (edge g80) :=
  labelled_rule g80 g82 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg82) (by exact @boundg4) (by decide) (by decide)

def g84 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0), (12,11), (12,13), (12,14)]

theorem boundg84 : Universal (edge g84) 19 :=
  combine_pieces g84 g14 g79 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 10 (by exact @boundg14) (by exact @boundg79) (by decide) (by decide)

def g80p0 : Rule (edge g80) :=
  labelled_rule g80 g4 g84 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg4) (by exact @boundg84) (by decide) (by decide)

theorem proofr28s1 : Universal (edge g80) 28 :=
  ScoreSeed.by_scores ([g80p6, g80p0] : List (Rule (edge g80))).get 28 12 18 (by decide) (PortOrder.turn_middle (D:=edge g80) (E:=edge g81) (by decide) middle8 (by decide))

theorem fixed28s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 0 true) 28 :=
  SingleCatalog.placed _ g80 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr28s1) (by decide)

def cell28s0 : ShortWindow.Cell := ⟨28,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 2 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site028Labels ForkSavingsGroup1.site028Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed28s1)⟩

theorem fixed29s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g59) 1 0 true) 28 :=
  SingleCatalog.placed _ g80 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @proofr28s1) (by decide)

def cell29s0 : ShortWindow.Cell := ⟨29,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g58) 6 false (edge ForkSavingsGroup1.g59) 1
    ForkSavingsGroup1.site029Labels ForkSavingsGroup1.site029Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed29s1)⟩

def g85 : Edges 16 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (13,12), (14,13), (15,13)]

def g86 : Edges 16 := [(0,11), (1,0), (1,2), (1,12), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,13), (13,14), (13,15)]

def targetg85at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0]).get

theorem targetg85at28mid : PortOrder.Middle (edge g86) 28 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g86) targetg85at28grade 28 11 15 {13}
    [(12,13,false,0), (1,12,false,0), (0,1,true,0), (2,1,true,0), (6,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,0,true,0), (14,13,true,0), (15,13,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g86) (edge g2) targetg85at28grade {13} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g87 : Edges 15 := [(0,5), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,0), (12,11), (13,12), (14,12)]

def g88 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0)]

def g89 : Edges 8 := [(0,1), (0,2), (0,3), (5,4), (6,5), (7,5)]

theorem boundg88 : Universal (edge g88) 11 :=
  LeafCertificates.relabel g88 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg89 : Universal (edge g89) 9 :=
  LeafCertificates.relabel g89 PendantCorners61.g45 ([0, 1, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @PendantCorners61.boundg45) (by decide)

theorem boundg87 : Universal (edge g87) 16 :=
  combine_pieces g87 g88 g89 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    11 9 (by exact @boundg88) (by exact @boundg89) (by decide) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g87 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg87) (by exact @boundg4) (by decide) (by decide)

def g90 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (6,5), (6,7), (6,8), (6,9), (10,0), (11,10), (12,11), (13,11)]

def g91 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,6), (8,6)]

def g92 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

noncomputable def middle9grade : Fin 9 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g91) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g91) middle9grade 15 6 7 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,6,false,0), (8,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g91) (edge g2) middle9grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93 : Edges 8 := [(4,0), (5,4), (6,5), (7,5)]

theorem boundg93 : Universal (edge g93) 8 :=
  LeafCertificates.relabel g93 PendantCorners06.g59 ([5, 2, 3, 4, 1, 0, 6, 7]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg59) (by decide)

def g91p1 : Rule (edge g91) :=
  labelled_rule g91 g4 g93 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg93) (by decide) (by decide)

def g91p0 : Rule (edge g91) :=
  labelled_rule g91 g89 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg89) (by exact @boundg4) (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 15 :=
  ScoreSeed.by_scores ([g91p1, g91p0] : List (Rule (edge g91))).get 15 6 7 (by decide) middle9

theorem boundg92 : Universal (edge g92) 8 :=
  LeafCertificates.relabel g92 PortBatch.g84 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg90 : Universal (edge g90) 17 :=
  combine_pieces g90 g91 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @boundg91) (by exact @boundg92) (by decide) (by decide)

def g85p0 : Rule (edge g85) :=
  labelled_rule g85 g2 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 17 (by exact @boundg2) (by exact @boundg90) (by decide) (by decide)

def g94 : Edges 15 := [(0,1), (0,5), (6,5), (6,7), (6,8), (6,9), (10,0), (11,1), (12,11), (13,12), (14,12)]

def g95 : Edges 12 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,0), (8,1), (9,8), (10,9), (11,9)]

noncomputable def middle10grade : Fin 12 → ℕ := ([0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g95) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g95) middle10grade 20 8 10 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,1,false,0), (9,8,false,0), (10,9,false,0), (11,9,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g95) (edge g2) middle10grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g96 : Edges 11 := [(0,1), (0,2), (6,0), (7,1), (8,7), (9,8), (10,8)]

def g97 : Edges 8 := [(0,1), (0,2), (3,0), (4,1), (5,4), (6,5), (7,5)]

def g98 : Edges 6 := [(2,0), (3,2), (4,3), (5,3)]

theorem boundg98 : Universal (edge g98) 6 :=
  LeafCertificates.relabel g98 PortBatch.g306 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g97p0 : Rule (edge g97) :=
  labelled_rule g97 g2 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg98) (by decide) (by decide)

def g99 : Edges 7 := [(0,1), (0,2), (3,1), (4,3), (5,4), (6,4)]

def g99p0 : Rule (edge g99) :=
  labelled_rule g99 g4 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg98) (by decide) (by decide)

def g100 : Edges 4 := [(0,1), (0,2), (3,1)]

theorem boundg100 : Universal (edge g100) 4 :=
  LeafCertificates.relabel g100 PortBatch.g8 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g99p4 : Rule (edge g99) :=
  labelled_rule g99 g15 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg15) (by exact @boundg100) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 8 :=
  by_window ([g99p0, g99p4] : List (Rule (edge g99))).get 8 0 4 (by decide) (by decide)

def g97p3 : Rule (edge g97) :=
  labelled_rule g97 g4 g99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg99) (by decide) (by decide)

def g101 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg101 : Universal (edge g101) 5 :=
  LeafCertificates.relabel g101 PortPilot.g16 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

def g97p4 : Rule (edge g97) :=
  labelled_rule g97 g11 g101 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg11) (by exact @boundg101) (by decide) (by decide)

theorem boundg97 : Universal (edge g97) 10 :=
  by_window ([g97p0, g97p3, g97p4] : List (Rule (edge g97))).get 10 0 5 (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 11 :=
  combine_pieces g96 g97 g18 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg97) (by exact @boundg18) (by decide) (by decide)

def g95p3 : Rule (edge g95) :=
  labelled_rule g95 g4 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg96) (by decide) (by decide)

def g102 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (8,7), (9,8), (10,8)]

def g103 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg103 : Universal (edge g103) 5 :=
  LeafCertificates.relabel g103 g101 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg101) (by decide)

theorem boundg102 : Universal (edge g102) 12 :=
  combine_pieces g102 g88 g103 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 5 (by exact @boundg88) (by exact @boundg103) (by decide) (by decide)

def g95p1 : Rule (edge g95) :=
  labelled_rule g95 g102 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg102) (by exact @boundg4) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 20 :=
  ScoreSeed.by_scores ([g95p3, g95p1] : List (Rule (edge g95))).get 20 8 10 (by decide) middle10

theorem boundg94 : Universal (edge g94) 20 :=
  combine_pieces g94 g95 g18 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg95) (by exact @boundg18) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g4 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @boundg4) (by exact @boundg94) (by decide) (by decide)

theorem targetg85at28 : Universal (edge g85) 28 :=
  ScoreSeed.by_scores ([g85p1, g85p0, g85p2] : List (Rule (edge g85))).get 28 12 16 (by decide) (PortOrder.turn_middle (D:=edge g85) (E:=edge g86) (by decide) targetg85at28mid (by decide))

theorem fixed31s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g75) 1 0 false) 28 :=
  SingleCatalog.placed _ g85 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg85at28) (by decide)

def cell31s0 : ShortWindow.Cell := ⟨31,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g74) 6 true (edge ForkSavingsGroup1.g75) 1
    ForkSavingsGroup1.site031Labels ForkSavingsGroup1.site031Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed31s0)⟩

def g104 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (13,12), (14,13), (15,13)]

def g105 : Edges 16 := [(0,11), (1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (12,13), (13,14), (13,15)]

def targetg104at28grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg104at28mid : PortOrder.Middle (edge g105) 28 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g105) targetg104at28grade 28 11 15 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (13,12,true,0), (7,6,true,0), (14,13,true,0), (15,13,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,0,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g105) (edge g2) targetg104at28grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g106 : Edges 15 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (12,11), (13,12), (14,12)]

theorem boundg106 : Universal (edge g106) 16 :=
  combine_pieces g106 g88 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    11 9 (by exact @boundg88) (by exact @boundg33) (by decide) (by decide)

def g104p1 : Rule (edge g104) :=
  labelled_rule g104 g106 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg106) (by exact @boundg4) (by decide) (by decide)

def g107 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,10), (12,11), (13,11)]

theorem boundg107 : Universal (edge g107) 17 :=
  combine_pieces g107 g43 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg43) (by exact @boundg92) (by decide) (by decide)

def g104p0 : Rule (edge g104) :=
  labelled_rule g104 g2 g107 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 17 (by exact @boundg2) (by exact @boundg107) (by decide) (by decide)

def g108 : Edges 15 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (12,11), (13,12), (14,12)]

def g109 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (9,8), (10,9), (11,9)]

noncomputable def middle11grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g109) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g109) middle11grade 19 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (8,1,false,0), (6,0,true,0), (9,8,false,0), (10,9,false,0), (11,9,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g109) (edge g2) middle11grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g110 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,0), (8,7), (9,8), (10,8)]

def g111 : Edges 7 := [(0,1), (2,0), (4,3), (5,4), (6,4)]

theorem boundg111 : Universal (edge g111) 7 :=
  LeafCertificates.relabel g111 PortBatch.g103 ([0, 6, 1, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg103) (by decide)

theorem boundg110 : Universal (edge g110) 11 :=
  combine_pieces g110 g7 g111 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg7) (by exact @boundg111) (by decide) (by decide)

def g109p1 : Rule (edge g109) :=
  labelled_rule g109 g110 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg110) (by exact @boundg4) (by decide) (by decide)

def g112 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (6,0), (7,6), (8,7), (9,7)]

theorem boundg112 : Universal (edge g112) 12 :=
  combine_pieces g112 g43 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg43) (by exact @boundg2) (by decide) (by decide)

def g109p0 : Rule (edge g109) :=
  labelled_rule g109 g2 g112 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @boundg2) (by exact @boundg112) (by decide) (by decide)

def g109p2 : Rule (edge g109) :=
  labelled_rule g109 g18 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg18) (by exact @boundg97) (by decide) (by decide)

def g113 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0), (7,1), (8,7), (9,8), (10,8)]

noncomputable def middle12grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g113) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g113) middle12grade 17 7 8 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,false,0), (4,2,false,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g113) (edge g2) middle12grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g114 : Edges 10 := [(0,4), (2,1), (3,1), (5,0), (7,6), (8,7), (9,7)]

theorem boundg114 : Universal (edge g114) 10 :=
  combine_pieces g114 g11 g111 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    4 7 (by exact @boundg11) (by exact @boundg111) (by decide) (by decide)

def g113p1 : Rule (edge g113) :=
  labelled_rule g113 g114 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg114) (by exact @boundg4) (by decide) (by decide)

def g115 : Edges 9 := [(1,0), (2,1), (3,1), (5,0), (6,5), (7,6), (8,6)]

theorem boundg115 : Universal (edge g115) 10 :=
  combine_pieces g115 g44 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg44) (by exact @boundg2) (by decide) (by decide)

def g113p0 : Rule (edge g113) :=
  labelled_rule g113 g2 g115 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @boundg2) (by exact @boundg115) (by decide) (by decide)

def g116 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (5,0), (6,1), (7,6), (8,7), (9,7)]

def g117 : Edges 8 := [(1,0), (2,1), (4,0), (5,4), (6,5), (7,5)]

theorem boundg117 : Universal (edge g117) 8 :=
  combine_pieces g117 g45 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g116p0 : Rule (edge g116) :=
  labelled_rule g116 g2 g117 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg117) (by decide) (by decide)

def g118 : Edges 9 := [(0,1), (0,3), (2,1), (4,0), (5,1), (6,5), (7,6), (8,6)]

def g119 : Edges 7 := [(1,0), (3,0), (4,3), (5,4), (6,4)]

def g120 : Edges 6 := [(1,0), (2,0), (3,2), (4,3), (5,3)]

theorem boundg120 : Universal (edge g120) 8 :=
  LeafCertificates.relabel g120 g36 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg36) (by decide)

theorem boundg119 : Universal (edge g119) 8 :=
  combine_pieces g119 g120 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg120) (by exact @boundg2) (by decide) (by decide)

def g118p0 : Rule (edge g118) :=
  labelled_rule g118 g2 g119 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg2) (by exact @boundg119) (by decide) (by decide)

def g121 : Edges 5 := [(0,1), (0,3), (2,1), (4,0)]

theorem boundg121 : Universal (edge g121) 5 :=
  LeafCertificates.relabel g121 PortBatch.g314 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g118p5 : Rule (edge g118) :=
  labelled_rule g118 g11 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg11) (by exact @boundg121) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 12 :=
  by_window ([g118p0, g118p5] : List (Rule (edge g118))).get 12 1 5 (by decide) (by decide)

def g116p3 : Rule (edge g116) :=
  labelled_rule g116 g4 g118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg118) (by decide) (by decide)

def g122 : Edges 6 := [(0,1), (0,4), (2,1), (3,2), (5,0)]

theorem boundg122 : Universal (edge g122) 7 :=
  LeafCertificates.relabel g122 PortBatch.g315 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg315) (by decide)

def g116p6 : Rule (edge g116) :=
  labelled_rule g116 g11 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg11) (by exact @boundg122) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 14 :=
  by_window ([g116p0, g116p3, g116p6] : List (Rule (edge g116))).get 14 0 7 (by decide) (by decide)

def g113p3 : Rule (edge g113) :=
  labelled_rule g113 g4 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg116) (by decide) (by decide)

def g123 : Edges 7 := [(0,1), (0,5), (2,1), (3,2), (4,2), (6,0)]

theorem boundg123 : Universal (edge g123) 9 :=
  LeafCertificates.relabel g123 PortBatch.g376 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg376) (by decide)

def g113p7 : Rule (edge g113) :=
  labelled_rule g113 g11 g123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg11) (by exact @boundg123) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 17 :=
  ScoreSeed.by_scores ([g113p1, g113p0, g113p3, g113p7] : List (Rule (edge g113))).get 17 7 8 (by decide) middle12

def g109p3 : Rule (edge g109) :=
  labelled_rule g109 g4 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg4) (by exact @boundg113) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 19 :=
  ScoreSeed.by_scores ([g109p1, g109p0, g109p2, g109p3] : List (Rule (edge g109))).get 19 8 9 (by decide) middle11

theorem boundg108 : Universal (edge g108) 19 :=
  combine_pieces g108 g109 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 3 (by exact @boundg109) (by exact @boundg18) (by decide) (by decide)

def g104p7 : Rule (edge g104) :=
  labelled_rule g104 g4 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg4) (by exact @boundg108) (by decide) (by decide)

theorem targetg104at28 : Universal (edge g104) 28 :=
  ScoreSeed.by_scores ([g104p1, g104p0, g104p7] : List (Rule (edge g104))).get 28 12 16 (by decide) (PortOrder.turn_middle (D:=edge g104) (E:=edge g105) (by decide) targetg104at28mid (by decide))

theorem fixed32s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 0 false) 28 :=
  SingleCatalog.placed _ g104 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg104at28) (by decide)

def cell32s0 : ShortWindow.Cell := ⟨32,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 2 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site032Labels ForkSavingsGroup1.site032Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed32s0)⟩

theorem fixed33s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 0 false) 28 :=
  SingleCatalog.placed _ g104 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg104at28) (by decide)

def cell33s0 : ShortWindow.Cell := ⟨33,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 6 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site033Labels ForkSavingsGroup1.site033Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed33s0)⟩

def g124 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (11,0), (12,1), (13,12), (13,14), (13,15)]

def g125 : Edges 16 := [(0,11), (1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (12,13), (14,13), (15,13)]

def targetg124at28grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg124at28mid : PortOrder.Middle (edge g125) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g125) targetg124at28grade 28 11 16 {2}
    [(1,2,false,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (13,12,true,0), (7,6,true,0), (14,13,false,0), (15,13,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (11,0,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g125) (edge g2) targetg124at28grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g126 : Edges 15 := [(0,5), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (12,11), (12,13), (12,14)]

def g127 : Edges 8 := [(1,0), (2,0), (3,0), (5,4), (5,6), (5,7)]

theorem boundg127 : Universal (edge g127) 10 :=
  LeafCertificates.relabel g127 PendantCorners06.g116 ([0, 5, 6, 7, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg116) (by decide)

theorem boundg126 : Universal (edge g126) 17 :=
  combine_pieces g126 g88 g127 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    11 10 (by exact @boundg88) (by exact @boundg127) (by decide) (by decide)

def g124p1 : Rule (edge g124) :=
  labelled_rule g124 g126 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg126) (by exact @boundg4) (by decide) (by decide)

def g128 : Edges 14 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (10,0), (11,10), (11,12), (11,13)]

theorem boundg128 : Universal (edge g128) 17 :=
  combine_pieces g128 g14 g92 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @boundg14) (by exact @boundg92) (by decide) (by decide)

def g124p0 : Rule (edge g124) :=
  labelled_rule g124 g2 g128 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 17 (by exact @boundg2) (by exact @boundg128) (by decide) (by decide)

def g129 : Edges 15 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (10,0), (11,1), (12,11), (12,13), (12,14)]

def g130 : Edges 12 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1), (9,8), (9,10), (9,11)]

noncomputable def middle13grade : Fin 12 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g130) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g130) middle13grade 19 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (0,1,false,0), (8,1,false,0), (6,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (4,2,false,0), (5,2,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g130) (edge g2) middle13grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g131 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,0), (8,7), (8,9), (8,10)]

def g132 : Edges 7 := [(0,1), (2,0), (4,3), (4,5), (4,6)]

theorem boundg132 : Universal (edge g132) 7 :=
  LeafCertificates.relabel g132 PortPilot.g53 ([0, 1, 6, 3, 2, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg53) (by decide)

theorem boundg131 : Universal (edge g131) 11 :=
  combine_pieces g131 g7 g132 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg7) (by exact @boundg132) (by decide) (by decide)

def g130p1 : Rule (edge g130) :=
  labelled_rule g130 g131 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg131) (by exact @boundg4) (by decide) (by decide)

def g133 : Edges 11 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1)]

def g134 : Edges 9 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0), (8,1)]

def g135 : Edges 5 := [(0,1), (0,2), (3,0), (4,1)]

theorem boundg135 : Universal (edge g135) 5 :=
  LeafCertificates.relabel g135 g121 ([0, 1, 3, 4, 2]).get false (by decide) (by decide) (by exact @boundg121) (by decide)

def g134p2 : Rule (edge g134) :=
  labelled_rule g134 g18 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg18) (by exact @boundg135) (by decide) (by decide)

def g136 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (6,0)]

theorem boundg136 : Universal (edge g136) 8 :=
  combine_pieces g136 g17 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5]).get
    8 1 (by exact @boundg17) (by exact @boundg2) (by decide) (by decide)

def g134p0 : Rule (edge g134) :=
  labelled_rule g134 g2 g136 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 8 (by exact @boundg2) (by exact @boundg136) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 11 :=
  by_window ([g134p2, g134p0] : List (Rule (edge g134))).get 11 1 5 (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 11 :=
  combine_pieces g133 g134 g15 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    11 2 (by exact @boundg134) (by exact @boundg15) (by decide) (by decide)

def g130p9 : Rule (edge g130) :=
  labelled_rule g130 g4 g133 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg133) (by decide) (by decide)

def g137 : Edges 8 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (7,0)]

theorem boundg137 : Universal (edge g137) 10 :=
  LeafCertificates.relabel g137 PortBatch.g375 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

def g130p8 : Rule (edge g130) :=
  labelled_rule g130 g39 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg39) (by exact @boundg137) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 19 :=
  ScoreSeed.by_scores ([g130p1, g130p9, g130p8] : List (Rule (edge g130))).get 19 8 9 (by decide) middle13

theorem boundg129 : Universal (edge g129) 19 :=
  combine_pieces g129 g130 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 3 (by exact @boundg130) (by exact @boundg18) (by decide) (by decide)

def g124p7 : Rule (edge g124) :=
  labelled_rule g124 g4 g129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @boundg4) (by exact @boundg129) (by decide) (by decide)

theorem targetg124at28 : Universal (edge g124) 28 :=
  ScoreSeed.by_scores ([g124p1, g124p0, g124p7] : List (Rule (edge g124))).get 28 11 16 (by decide) (PortOrder.turn_middle (D:=edge g124) (E:=edge g125) (by decide) targetg124at28mid (by decide))

theorem fixed32s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 0 true) 28 :=
  SingleCatalog.placed _ g124 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg124at28) (by decide)

def cell32s1 : ShortWindow.Cell := ⟨32,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 2 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site032Labels ForkSavingsGroup1.site032Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed32s1)⟩

theorem fixed33s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g82) 1 0 true) 28 :=
  SingleCatalog.placed _ g124 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg124at28) (by decide)

def cell33s1 : ShortWindow.Cell := ⟨33,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g81) 6 true (edge ForkSavingsGroup1.g82) 1
    ForkSavingsGroup1.site033Labels ForkSavingsGroup1.site033Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed33s1)⟩

def g138 : Edges 16 := [(0,1), (0,6), (0,11), (2,1), (3,2), (4,2), (5,2), (7,6), (7,8), (7,9), (7,10), (12,1), (13,12), (14,13), (15,13)]

def g139 : Edges 16 := [(1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,0), (12,13), (13,14), (13,15)]

def targetg138at28grade : Fin 16 → ℕ := ([0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg138at28mid : PortOrder.Middle (edge g139) 28 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g139) targetg138at28grade 28 11 15 {2}
    [(1,2,false,0), (0,1,true,0), (12,1,true,0), (6,0,false,0), (11,0,false,0), (13,12,true,0), (7,6,true,0), (14,13,true,0), (15,13,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g139) (edge g2) targetg138at28grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g140 : Edges 15 := [(0,5), (0,10), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (12,11), (13,12), (14,12)]

def g141 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

theorem boundg141 : Universal (edge g141) 12 :=
  LeafCertificates.relabel g141 PortBatch.g613 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg140 : Universal (edge g140) 16 :=
  combine_pieces g140 g141 g33 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 9 (by exact @boundg141) (by exact @boundg33) (by decide) (by decide)

def g138p1 : Rule (edge g138) :=
  labelled_rule g138 g140 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg140) (by exact @boundg4) (by decide) (by decide)

def g142 : Edges 15 := [(1,0), (2,1), (3,1), (4,1), (6,5), (6,7), (6,8), (6,9), (11,0), (12,11), (13,12), (14,12)]

def g143 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg143 : Universal (edge g143) 8 :=
  LeafCertificates.relabel g143 PortBatch.g618 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

theorem boundg142 : Universal (edge g142) 17 :=
  combine_pieces g142 g43 g143 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg43) (by exact @boundg143) (by decide) (by decide)

def g138p0 : Rule (edge g138) :=
  labelled_rule g138 g4 g142 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg142) (by decide) (by decide)

theorem targetg138at28 : Universal (edge g138) 28 :=
  ScoreSeed.by_scores ([g138p1, g138p0] : List (Rule (edge g138))).get 28 12 16 (by decide) (PortOrder.turn_middle (D:=edge g138) (E:=edge g139) (by decide) targetg138at28mid (by decide))

theorem fixed34s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 0 false) 28 :=
  SingleCatalog.placed _ g138 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg138at28) (by decide)

def cell34s1 : ShortWindow.Cell := ⟨34,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 2 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site034Labels ForkSavingsGroup1.site034Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed34s0)⟩

theorem fixed35s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup1.g88) 1 0 false) 28 :=
  SingleCatalog.placed _ g138 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg138at28) (by decide)

def cell35s1 : ShortWindow.Cell := ⟨35,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup1.g87) 6 false (edge ForkSavingsGroup1.g88) 1
    ForkSavingsGroup1.site035Labels ForkSavingsGroup1.site035Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed35s0)⟩

def g144 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (14,13), (15,13)]

def g145 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,13), (13,14), (13,15)]

def targetg144at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg144at28mid : PortOrder.Middle (edge g145) 28 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g145) targetg144at28grade 28 12 16 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (13,12,true,0), (14,13,true,0), (15,13,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g145) (edge g2) targetg144at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g146 : Edges 15 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (13,12), (14,12)]

def g147 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g148 : Edges 9 := [(2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g149 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg149 : Universal (edge g149) 9 :=
  LeafCertificates.relabel g149 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg148 : Universal (edge g148) 10 :=
  combine_pieces g148 g149 g11 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg149) (by exact @boundg11) (by decide) (by decide)

def g147p1 : Rule (edge g147) :=
  labelled_rule g147 g4 g148 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg148) (by decide) (by decide)

def g150 : Edges 4 := []

def g151 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

theorem boundg150 : Universal (edge g150) 4 :=
  LeafCertificates.relabel g150 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg151 : Universal (edge g151) 8 :=
  LeafCertificates.relabel g151 PortBatch.g33 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

def g147p5 : Rule (edge g147) :=
  labelled_rule g147 g150 g151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg150) (by exact @boundg151) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 16 :=
  by_window ([g147p1, g147p5] : List (Rule (edge g147))).get 16 0 8 (by decide) (by decide)

theorem boundg146 : Universal (edge g146) 16 :=
  combine_pieces g146 g147 g40 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @boundg147) (by exact @boundg40) (by decide) (by decide)

def g144p1 : Rule (edge g144) :=
  labelled_rule g144 g4 g146 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg4) (by exact @boundg146) (by decide) (by decide)

def g152 : Edges 15 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (13,12), (14,12)]

def g153 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g154 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,6), (8,7), (9,7)]

theorem boundg153 : Universal (edge g153) 8 :=
  LeafCertificates.relabel g153 g92 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg92) (by decide)

theorem boundg154 : Universal (edge g154) 12 :=
  combine_pieces g154 g36 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg36) (by exact @boundg5) (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 17 :=
  combine_pieces g152 g153 g154 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg153) (by exact @boundg154) (by decide) (by decide)

def g144p0 : Rule (edge g144) :=
  labelled_rule g144 g152 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg152) (by exact @boundg4) (by decide) (by decide)

theorem targetg144at28 : Universal (edge g144) 28 :=
  ScoreSeed.by_scores ([g144p1, g144p0] : List (Rule (edge g144))).get 28 11 15 (by decide) (PortOrder.turn_middle (D:=edge g144) (E:=edge g145) (by decide) targetg144at28mid (by decide))

theorem fixed38s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g19) 2 0 false) 28 :=
  SingleCatalog.placed _ g144 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg144at28) (by decide)

def cell38s0 : ShortWindow.Cell := ⟨38,0,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g18) 3 true (edge ForkSavingsGroup2.g19) 2
    ForkSavingsGroup2.site038Labels ForkSavingsGroup2.site038Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 0 28
    (by exact @fixed38s0)⟩

def g155 : Edges 16 := [(1,0), (1,2), (3,0), (3,4), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (13,12), (13,14), (13,15)]

def g156 : Edges 16 := [(0,1), (0,3), (0,7), (2,1), (2,12), (4,3), (4,5), (4,6), (7,8), (7,9), (7,10), (7,11), (12,13), (14,13), (15,13)]

def targetg155at28grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg155at28mid : PortOrder.Middle (edge g156) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g156) targetg155at28grade 28 11 16 {7}
    [(0,7,false,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,false,0), (12,2,true,0), (5,4,true,0), (6,4,true,0), (13,12,true,0), (14,13,false,0), (15,13,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g156) (edge g2) targetg155at28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g157 : Edges 15 := [(0,1), (2,3), (4,3), (5,3), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

def g158 : Edges 10 := [(0,1), (2,3), (4,3), (5,3), (6,1), (7,6), (7,8), (7,9)]

theorem boundg158 : Universal (edge g158) 12 :=
  combine_pieces g158 g67 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg67) (by exact @boundg5) (by decide) (by decide)

theorem boundg157 : Universal (edge g157) 17 :=
  combine_pieces g157 g153 g158 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg153) (by exact @boundg158) (by decide) (by decide)

def g155p0 : Rule (edge g155) :=
  labelled_rule g155 g157 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg157) (by exact @boundg4) (by decide) (by decide)

def g159 : Edges 15 := [(2,0), (2,3), (4,3), (5,3), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (12,11), (12,13), (12,14)]

theorem boundg159 : Universal (edge g159) 17 :=
  combine_pieces g159 g147 g21 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 7 (by exact @boundg147) (by exact @boundg21) (by decide) (by decide)

def g155p1 : Rule (edge g155) :=
  labelled_rule g155 g4 g159 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg4) (by exact @boundg159) (by decide) (by decide)

theorem targetg155at28 : Universal (edge g155) 28 :=
  ScoreSeed.by_scores ([g155p0, g155p1] : List (Rule (edge g155))).get 28 11 16 (by decide) (PortOrder.turn_middle (D:=edge g155) (E:=edge g156) (by decide) targetg155at28mid (by decide))

theorem fixed38s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g19) 2 0 true) 28 :=
  SingleCatalog.placed _ g155 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) ([13, 14, 15]).get) false
    (by decide) (by decide) (by exact @targetg155at28) (by decide)

def cell38s1 : ShortWindow.Cell := ⟨38,0,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g18) 3 true (edge ForkSavingsGroup2.g19) 2
    ForkSavingsGroup2.site038Labels ForkSavingsGroup2.site038Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 0 28
    (by exact @fixed38s1)⟩

def cells : List ShortWindow.Cell := [cell20s1, cell21s1, cell26s0, cell27s0, cell26s1, cell27s1, cell28s1, cell29s1, cell28s0, cell29s0, cell31s0, cell32s0, cell33s0, cell32s1, cell33s1, cell34s1, cell35s1, cell38s0, cell38s1]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT0Group1
