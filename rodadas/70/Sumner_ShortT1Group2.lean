import Sumner_ShortWindow

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group2
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (15,14), (16,14)]

def g1 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,14), (13,12), (14,15), (14,16)]

def targetg0at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g2 : Edges 1 := []

theorem boundg2 : Universal (edge g2) 1 :=
  LeafCertificates.relabel g2 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem targetg0at30mid : PortOrder.Middle (edge g1) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1) targetg0at30grade 30 12 16 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (14,12,true,0), (15,14,true,0), (16,14,true,0), (13,12,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1) (edge g2) targetg0at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g3 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g4 : Edges 0 := []

def g5 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g6 : Edges 11 := [(0,1), (3,2), (3,4), (3,5), (6,1), (6,7), (8,6), (9,8), (10,8)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

def g7 : Edges 4 := [(1,0), (1,2), (1,3)]

def g8 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (5,4), (6,4)]

theorem boundg7 : Universal (edge g7) 6 :=
  LeafCertificates.relabel g7 PortPilot.g40 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g9 : Edges 2 := []

def g10 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg9 : Universal (edge g9) 2 :=
  LeafCertificates.relabel g9 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg10 : Universal (edge g10) 4 :=
  LeafCertificates.relabel g10 PortBatch.g8 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

def g8p4 : Rule (edge g8) :=
  labelled_rule g8 g9 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 6 := [(0,1), (2,1), (2,3), (4,2), (5,4)]

theorem boundg4 : Universal (edge g4) 0 :=
  LeafCertificates.relabel g4 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g12 : Edges 2 := [(1,0)]

def g13 : Edges 3 := [(0,1)]

theorem boundg12 : Universal (edge g12) 2 :=
  LeafCertificates.relabel g12 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

theorem boundg13 : Universal (edge g13) 3 :=
  LeafCertificates.relabel g13 PortBatch.g117 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg117) (by decide)

def g11p2 : Rule (edge g11) :=
  labelled_rule g11 g12 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg12) (by exact @boundg13) (by decide) (by decide)

def g11p4 : Rule (edge g11) :=
  labelled_rule g11 g2 g10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg10) (by decide) (by decide)

def g14 : Edges 5 := [(0,1), (2,1), (2,3), (4,2)]

theorem boundg14 : Universal (edge g14) 5 :=
  LeafCertificates.relabel g14 PortBatch.g314 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def g11p5 : Rule (edge g11) :=
  labelled_rule g11 g4 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg14) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 6 :=
  by_window ([g11p2, g11p4, g11p5] : List (Rule (edge g11))).get 6 0 3 (by decide) (by decide)

def g8p5 : Rule (edge g8) :=
  labelled_rule g8 g4 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 8 :=
  by_window ([g8p4, g8p5] : List (Rule (edge g8))).get 8 0 4 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 12 :=
  combine_pieces g6 g7 g8 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 17 :=
  combine_pieces g3 g5 g6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g3 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g15 : Edges 16 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g16 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g17 : Edges 6 := [(1,0), (1,2), (3,1), (4,3), (5,3)]

def g18 : Edges 9 := [(1,0), (4,0), (5,4), (6,4), (7,4), (8,4)]

def g19 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,2)]

theorem boundg19 : Universal (edge g19) 10 :=
  LeafCertificates.relabel g19 PendantCorners09.g54 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg54) (by decide)

theorem boundg18 : Universal (edge g18) 10 :=
  combine_pieces g18 g19 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @boundg19) (by exact @boundg9) (by decide) (by decide)

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g4 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

def g20 : Edges 4 := []

def g21 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg20 : Universal (edge g20) 4 :=
  LeafCertificates.relabel g20 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg21 : Universal (edge g21) 7 :=
  LeafCertificates.relabel g21 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def g16p5 : Rule (edge g16) :=
  labelled_rule g16 g20 g21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 14 :=
  by_window ([g16p2, g16p5] : List (Rule (edge g16))).get 14 0 7 (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 PortBatch.g847 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg847) (by decide)

theorem boundg15 : Universal (edge g15) 18 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 8 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g4 g15 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg15) (by decide) (by decide)

theorem targetg0at30 : Universal (edge g0) 30 :=
  ScoreSeed.by_scores ([g0p0, g0p1] : List (Rule (edge g0))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g0) (E:=edge g1) (by decide) targetg0at30mid (by decide))

theorem fixed40s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g35) 2 1 false) 30 :=
  SingleCatalog.placed _ g0 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg0at30) (by decide)

def cell40s0 : ShortWindow.Cell := ⟨40,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g34) 3 true (edge ForkSavingsGroup2.g35) 2
    ForkSavingsGroup2.site040Labels ForkSavingsGroup2.site040Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed40s0)⟩

def g22 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (4,5), (4,6), (7,0), (8,7), (9,7), (10,7), (11,7), (12,2), (12,13), (14,12), (14,15), (14,16)]

def g23 : Edges 17 := [(0,1), (0,3), (0,7), (2,1), (2,12), (3,4), (5,4), (6,4), (7,8), (7,9), (7,10), (7,11), (12,14), (13,12), (15,14), (16,14)]

def targetg22at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg22at30mid : PortOrder.Middle (edge g23) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g23) targetg22at30grade 30 12 17 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (12,2,true,0), (5,4,false,0), (6,4,false,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g23) (edge g2) targetg22at30grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g24 : Edges 16 := [(0,1), (3,2), (3,4), (3,5), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g25 : Edges 7 := [(0,1), (2,1), (2,3), (4,2), (4,5), (4,6)]

def g26 : Edges 9 := [(1,0), (1,2), (1,3), (5,4), (6,4), (7,4), (8,4)]

def g27 : Edges 6 := [(0,1), (2,1), (2,3)]

theorem boundg27 : Universal (edge g27) 6 :=
  LeafCertificates.relabel g27 PortBatch.g15 ([5, 2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg15) (by decide)

def g25p4 : Rule (edge g25) :=
  labelled_rule g25 g4 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg27) (by decide) (by decide)

def g28 : Edges 3 := [(0,1), (0,2)]

theorem boundg28 : Universal (edge g28) 4 :=
  LeafCertificates.relabel g28 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g28 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg28) (by exact @boundg13) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 10 :=
  by_window ([g25p4, g25p2] : List (Rule (edge g25))).get 10 0 3 (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 11 :=
  LeafCertificates.relabel g26 PendantCorners06.g112 ([6, 0, 7, 8, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg112) (by decide)

theorem boundg24 : Universal (edge g24) 18 :=
  combine_pieces g24 g25 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 11 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

def g22p0 : Rule (edge g22) :=
  labelled_rule g22 g24 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg24) (by exact @boundg4) (by decide) (by decide)

def g29 : Edges 16 := [(2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g30 : Edges 6 := [(1,0), (1,2), (3,1), (3,4), (3,5)]

theorem boundg30 : Universal (edge g30) 8 :=
  LeafCertificates.relabel g30 PortBatch.g810 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem boundg29 : Universal (edge g29) 18 :=
  combine_pieces g29 g16 g30 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 8 (by exact @boundg16) (by exact @boundg30) (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g4 g29 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg29) (by decide) (by decide)

theorem targetg22at30 : Universal (edge g22) 30 :=
  ScoreSeed.by_scores ([g22p0, g22p1] : List (Rule (edge g22))).get 30 12 17 (by decide) (PortOrder.turn_middle (D:=edge g22) (E:=edge g23) (by decide) targetg22at30mid (by decide))

theorem fixed40s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g35) 2 1 true) 30 :=
  SingleCatalog.placed _ g22 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg22at30) (by decide)

def cell40s1 : ShortWindow.Cell := ⟨40,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g34) 3 true (edge ForkSavingsGroup2.g35) 2
    ForkSavingsGroup2.site040Labels ForkSavingsGroup2.site040Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed40s1)⟩

def g31 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (15,14), (16,14)]

def targetg31at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg31at30mid : PortOrder.Middle (edge g31) 30 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) targetg31at30grade 30 13 15 {12}
    [(2,12,true,0), (14,12,false,0), (1,2,false,0), (15,14,false,0), (16,14,false,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0), (5,4,false,0), (6,4,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g2) targetg31at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g32 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (11,2), (11,12), (13,11), (14,13), (15,13)]

def g33 : Edges 12 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,2), (7,8), (9,7), (10,9), (11,9)]

def g34 : Edges 11 := [(2,0), (3,2), (4,3), (5,3), (6,1), (6,7), (8,6), (9,8), (10,8)]

def g35 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

theorem boundg35 : Universal (edge g35) 6 :=
  LeafCertificates.relabel g35 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem boundg34 : Universal (edge g34) 12 :=
  combine_pieces g34 g17 g35 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg17) (by exact @boundg35) (by decide) (by decide)

def g33p1 : Rule (edge g33) :=
  labelled_rule g33 g4 g34 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

def g36 : Edges 3 := [(1,0), (2,0)]

def g37 : Edges 8 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4)]

theorem boundg36 : Universal (edge g36) 4 :=
  LeafCertificates.relabel g36 g28 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg28) (by decide)

def g38 : Edges 7 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4)]

def g39 : Edges 6 := [(2,0), (3,2), (4,3), (5,3)]

theorem boundg39 : Universal (edge g39) 6 :=
  LeafCertificates.relabel g39 PortBatch.g306 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def g38p1 : Rule (edge g38) :=
  labelled_rule g38 g4 g39 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg39) (by decide) (by decide)

def g40 : Edges 4 := [(1,0), (1,2), (3,0)]

theorem boundg40 : Universal (edge g40) 4 :=
  LeafCertificates.relabel g40 g10 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @boundg10) (by decide)

def g38p4 : Rule (edge g38) :=
  labelled_rule g38 g9 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg40) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 8 :=
  by_window ([g38p1, g38p4] : List (Rule (edge g38))).get 8 0 4 (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 8 :=
  combine_pieces g37 g38 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @boundg38) (by exact @boundg2) (by decide) (by decide)

def g33p7 : Rule (edge g33) :=
  labelled_rule g33 g36 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 16 :=
  by_window ([g33p1, g33p7] : List (Rule (edge g33))).get 16 0 8 (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 16 :=
  combine_pieces g32 g33 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg33) (by exact @boundg20) (by decide) (by decide)

def g31p7 : Rule (edge g31) :=
  labelled_rule g31 g4 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg4) (by exact @boundg32) (by decide) (by decide)

def g41 : Edges 16 := [(0,1), (3,2), (4,3), (5,3), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g42 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g43 : Edges 11 := [(0,1), (3,2), (4,3), (5,3), (6,1), (6,7), (8,6), (9,8), (10,8)]

theorem boundg42 : Universal (edge g42) 8 :=
  LeafCertificates.relabel g42 g5 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg5) (by decide)

def g44 : Edges 4 := [(1,0), (2,1), (3,1)]

theorem boundg44 : Universal (edge g44) 5 :=
  LeafCertificates.relabel g44 PortPilot.g16 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  combine_pieces g43 g8 g44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 5 (by exact @boundg8) (by exact @boundg44) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 17 :=
  combine_pieces g41 g42 g43 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg42) (by exact @boundg43) (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g41 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg41) (by exact @boundg4) (by decide) (by decide)

theorem targetg31at30 : Universal (edge g31) 30 :=
  ScoreSeed.by_scores ([g31p7, g31p0] : List (Rule (edge g31))).get 30 13 15 (by decide) targetg31at30mid

theorem fixed41s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g42) 2 1 false) 30 :=
  SingleCatalog.placed _ g31 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg31at30) (by decide)

def cell41s0 : ShortWindow.Cell := ⟨41,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g41) 3 true (edge ForkSavingsGroup2.g42) 2
    ForkSavingsGroup2.site041Labels ForkSavingsGroup2.site041Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed41s0)⟩

def g45 : Edges 17 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,0), (7,8), (7,9), (7,10), (7,11), (12,2), (12,13), (14,12), (14,15), (14,16)]

def targetg45at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg45at30mid : PortOrder.Middle (edge g45) 30 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g45) targetg45at30grade 30 13 15 {12}
    [(2,12,true,0), (14,12,false,0), (1,2,false,0), (15,14,true,0), (16,14,true,0), (0,1,true,0), (3,0,false,0), (7,0,false,0), (4,3,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,7,true,0), (5,4,false,0), (6,4,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g45) (edge g2) targetg45at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g46 : Edges 16 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (11,2), (11,12), (13,11), (13,14), (13,15)]

def g47 : Edges 12 := [(1,0), (1,2), (3,0), (4,3), (5,4), (6,4), (7,2), (7,8), (9,7), (9,10), (9,11)]

def g48 : Edges 11 := [(2,0), (3,2), (4,3), (5,3), (6,1), (6,7), (8,6), (8,9), (8,10)]

theorem boundg48 : Universal (edge g48) 12 :=
  combine_pieces g48 g30 g35 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg30) (by exact @boundg35) (by decide) (by decide)

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g4 g48 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg48) (by decide) (by decide)

def g47p7 : Rule (edge g47) :=
  labelled_rule g47 g28 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg28) (by exact @boundg37) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 16 :=
  by_window ([g47p1, g47p7] : List (Rule (edge g47))).get 16 0 8 (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 16 :=
  combine_pieces g46 g47 g20 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg47) (by exact @boundg20) (by decide) (by decide)

def g45p7 : Rule (edge g45) :=
  labelled_rule g45 g4 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg4) (by exact @boundg46) (by decide) (by decide)

def g49 : Edges 16 := [(0,1), (3,2), (4,3), (5,3), (6,7), (6,8), (6,9), (6,10), (11,1), (11,12), (13,11), (13,14), (13,15)]

def g50 : Edges 9 := [(1,0), (2,1), (3,1), (4,5), (4,6), (4,7), (4,8)]

theorem boundg50 : Universal (edge g50) 10 :=
  LeafCertificates.relabel g50 PortBatch.g865 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg865) (by decide)

theorem boundg49 : Universal (edge g49) 17 :=
  combine_pieces g49 g25 g50 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @boundg25) (by exact @boundg50) (by decide) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g49 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg49) (by exact @boundg4) (by decide) (by decide)

theorem targetg45at30 : Universal (edge g45) 30 :=
  ScoreSeed.by_scores ([g45p7, g45p0] : List (Rule (edge g45))).get 30 13 15 (by decide) targetg45at30mid

theorem fixed41s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g42) 2 1 true) 30 :=
  SingleCatalog.placed _ g45 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg45at30) (by decide)

def cell41s1 : ShortWindow.Cell := ⟨41,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g41) 3 true (edge ForkSavingsGroup2.g42) 2
    ForkSavingsGroup2.site041Labels ForkSavingsGroup2.site041Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed41s1)⟩

def g51 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg51at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg51at30mid : PortOrder.Middle (edge g51) 30 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g51) targetg51at30grade 30 13 15 {12}
    [(11,12,true,0), (14,12,false,0), (0,11,true,0), (15,14,false,0), (16,14,false,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (10,8,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g51) (edge g2) targetg51at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52 : Edges 16 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g53 : Edges 5 := [(0,1), (1,2), (3,2), (4,2)]

def g54 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg53 : Universal (edge g53) 7 :=
  LeafCertificates.relabel g53 g21 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg21) (by decide)

theorem boundg54 : Universal (edge g54) 12 :=
  LeafCertificates.relabel g54 g34 ([0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg34) (by decide)

theorem boundg52 : Universal (edge g52) 17 :=
  combine_pieces g52 g53 g54 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    7 12 (by exact @boundg53) (by exact @boundg54) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g52 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg52) (by exact @boundg4) (by decide) (by decide)

def g55 : Edges 16 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g56 : Edges 12 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g57 : Edges 4 := [(0,1), (2,1), (3,1)]

def g58 : Edges 9 := [(1,0), (2,1), (3,0), (4,3), (4,5), (6,4), (7,6), (8,6)]

def g59 : Edges 6 := [(1,0), (2,1), (3,0), (4,3), (4,5)]

def g60 : Edges 4 := [(1,0), (2,1), (2,3)]

theorem boundg60 : Universal (edge g60) 4 :=
  LeafCertificates.relabel g60 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g2 g60 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg60) (by decide) (by decide)

def g61 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg61 : Universal (edge g61) 5 :=
  PortSmall.certified g61 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 4, 3, 0]).get, ([2, 4, 1, 0, 3]).get, ([1, 0, 4, 2, 3]).get, ([3, 0, 2, 1, 4]).get, ([0, 2, 3, 1, 4]).get, ([2, 1, 0, 3, 4]).get] (by decide) (by decide) (by decide)

def g59p2 : Rule (edge g59) :=
  labelled_rule g59 g4 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg61) (by decide) (by decide)

def g62 : Edges 2 := [(0,1)]

def g63 : Edges 3 := [(1,0), (2,1)]

theorem boundg62 : Universal (edge g62) 2 :=
  LeafCertificates.relabel g62 g12 ([1, 0]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg63 : Universal (edge g63) 3 :=
  LeafCertificates.relabel g63 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g62 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 3 (by exact @boundg62) (by exact @boundg63) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 6 :=
  by_window ([g59p1, g59p2, g59p3] : List (Rule (edge g59))).get 6 0 3 (by decide) (by decide)

def g58p6 : Rule (edge g58) :=
  labelled_rule g58 g9 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 6 (by exact @boundg9) (by exact @boundg59) (by decide) (by decide)

def g64 : Edges 7 := [(1,0), (2,1), (2,3), (4,2), (5,4), (6,4)]

def g64p4 : Rule (edge g64) :=
  labelled_rule g64 g9 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg60) (by decide) (by decide)

def g65 : Edges 6 := [(1,0), (2,1), (2,3), (4,2), (5,4)]

def g66 : Edges 3 := [(1,0)]

theorem boundg66 : Universal (edge g66) 3 :=
  LeafCertificates.relabel g66 g13 ([1, 0, 2]).get false (by decide) (by decide) (by exact @boundg13) (by decide)

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g12 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg12) (by exact @boundg66) (by decide) (by decide)

def g65p4 : Rule (edge g65) :=
  labelled_rule g65 g2 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg60) (by decide) (by decide)

def g67 : Edges 5 := [(1,0), (2,1), (2,3), (4,2)]

theorem boundg67 : Universal (edge g67) 5 :=
  LeafCertificates.relabel g67 PortPilot.g20 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def g65p5 : Rule (edge g65) :=
  labelled_rule g65 g4 g67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg4) (by exact @boundg67) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 6 :=
  by_window ([g65p2, g65p4, g65p5] : List (Rule (edge g65))).get 6 0 3 (by decide) (by decide)

def g64p5 : Rule (edge g64) :=
  labelled_rule g64 g4 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg65) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 8 :=
  by_window ([g64p4, g64p5] : List (Rule (edge g64))).get 8 0 4 (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g2 g64 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @boundg2) (by exact @boundg64) (by decide) (by decide)

def g68 : Edges 5 := [(1,0), (2,1), (3,0)]

theorem boundg68 : Universal (edge g68) 5 :=
  LeafCertificates.relabel g68 PortBatch.g518 ([1, 0, 3, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g58p4 : Rule (edge g58) :=
  labelled_rule g58 g36 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg36) (by exact @boundg68) (by decide) (by decide)

def g69 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (4,5), (6,4), (7,6)]

def g70 : Edges 4 := [(0,1), (2,0), (3,2)]

theorem boundg70 : Universal (edge g70) 4 :=
  LeafCertificates.relabel g70 PortPilot.g12 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

def g69p3 : Rule (edge g69) :=
  labelled_rule g69 g70 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg70) (by exact @boundg63) (by decide) (by decide)

def g69p4 : Rule (edge g69) :=
  labelled_rule g69 g12 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg12) (by exact @boundg68) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 9 :=
  by_window ([g69p3, g69p4] : List (Rule (edge g69))).get 9 2 3 (by decide) (by decide)

def g58p7 : Rule (edge g58) :=
  labelled_rule g58 g4 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg4) (by exact @boundg69) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 10 :=
  by_window ([g58p6, g58p1, g58p4, g58p7] : List (Rule (edge g58))).get 10 0 5 (by decide) (by decide)

def g56p3 : Rule (edge g56) :=
  labelled_rule g56 g9 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 10 (by exact @boundg9) (by exact @boundg58) (by decide) (by decide)

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g44 g64 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @boundg44) (by exact @boundg64) (by decide) (by decide)

def g71 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g72 : Edges 8 := [(1,0), (2,1), (3,2), (4,3), (5,0), (6,5), (6,7)]

def g72p1 : Rule (edge g72) :=
  labelled_rule g72 g63 g60 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @boundg63) (by exact @boundg60) (by decide) (by decide)

def g72p2 : Rule (edge g72) :=
  labelled_rule g72 g12 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg12) (by exact @boundg61) (by decide) (by decide)

def g72p3 : Rule (edge g72) :=
  labelled_rule g72 g2 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg59) (by decide) (by decide)

def g73 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,0)]

def g74 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,0)]

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g63 g12 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg63) (by exact @boundg12) (by decide) (by decide)

def g75 : Edges 4 := [(1,0), (2,1), (3,0)]

theorem boundg75 : Universal (edge g75) 4 :=
  LeafCertificates.relabel g75 g60 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @boundg60) (by decide)

def g74p3 : Rule (edge g74) :=
  labelled_rule g74 g2 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg75) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 7 :=
  by_window ([g74p1, g74p3] : List (Rule (edge g74))).get 7 1 2 (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 7 :=
  combine_pieces g73 g74 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg74) (by exact @boundg2) (by decide) (by decide)

def g72p6 : Rule (edge g72) :=
  labelled_rule g72 g4 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg73) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 8 :=
  by_window ([g72p1, g72p2, g72p3, g72p6] : List (Rule (edge g72))).get 8 0 4 (by decide) (by decide)

def g71p8 : Rule (edge g71) :=
  labelled_rule g71 g9 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @boundg9) (by exact @boundg72) (by decide) (by decide)

def g76 : Edges 5 := [(0,1), (2,0), (3,2), (4,2)]

def g77 : Edges 5 := [(1,0), (2,1), (3,2), (4,3)]

theorem boundg76 : Universal (edge g76) 6 :=
  LeafCertificates.relabel g76 g35 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg35) (by decide)

theorem boundg77 : Universal (edge g77) 5 :=
  LeafCertificates.relabel g77 PortBatch.g585 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

def g71p5 : Rule (edge g71) :=
  labelled_rule g71 g76 g77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg76) (by exact @boundg77) (by decide) (by decide)

def g71p6 : Rule (edge g71) :=
  labelled_rule g71 g36 g73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg36) (by exact @boundg73) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 13 :=
  by_window ([g71p8, g71p5, g71p6] : List (Rule (edge g71))).get 13 2 5 (by decide) (by decide)

def g56p4 : Rule (edge g56) :=
  labelled_rule g56 g4 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg71) (by decide) (by decide)

def g78 : Edges 6 := [(1,0), (2,1), (3,2), (4,3), (5,3)]

theorem boundg78 : Universal (edge g78) 7 :=
  LeafCertificates.relabel g78 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

def g56p6 : Rule (edge g56) :=
  labelled_rule g56 g76 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 7 (by exact @boundg76) (by exact @boundg78) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 15 :=
  by_window ([g56p3, g56p1, g56p4, g56p6] : List (Rule (edge g56))).get 15 0 7 (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 6 :=
  LeafCertificates.relabel g57 g7 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg55 : Universal (edge g55) 18 :=
  combine_pieces g55 g56 g57 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 6 (by exact @boundg56) (by exact @boundg57) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g4 g55 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg55) (by decide) (by decide)

def g79 : Edges 12 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g80 : Edges 11 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg80 : Universal (edge g80) 12 :=
  combine_pieces g80 g57 g64 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg57) (by exact @boundg64) (by decide) (by decide)

def g79p1 : Rule (edge g79) :=
  labelled_rule g79 g4 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg80) (by decide) (by decide)

def g81 : Edges 6 := [(1,0), (1,2), (2,3), (4,3), (5,3)]

def g82 : Edges 5 := [(1,0), (1,2), (2,3), (4,3)]

theorem boundg82 : Universal (edge g82) 5 :=
  LeafCertificates.relabel g82 g61 ([4, 3, 2, 0, 1]).get false (by decide) (by decide) (by exact @boundg61) (by decide)

def g81p4 : Rule (edge g81) :=
  labelled_rule g81 g4 g82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg82) (by decide) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g12 g36 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg12) (by exact @boundg36) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 8 :=
  by_window ([g81p4, g81p2] : List (Rule (edge g81))).get 8 0 4 (by decide) (by decide)

def g79p6 : Rule (edge g79) :=
  labelled_rule g79 g76 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 8 (by exact @boundg76) (by exact @boundg81) (by decide) (by decide)

def g83 : Edges 8 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g84 : Edges 7 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0)]

def g85 : Edges 6 := [(1,2), (3,2), (4,2), (5,0)]

theorem boundg85 : Universal (edge g85) 6 :=
  LeafCertificates.relabel g85 PortPilot.g39 ([5, 2, 1, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g84p1 : Rule (edge g84) :=
  labelled_rule g84 g4 g85 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg85) (by decide) (by decide)

def g84p2 : Rule (edge g84) :=
  labelled_rule g84 g36 g36 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2]).get
    4 4 (by exact @boundg36) (by exact @boundg36) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 10 :=
  by_window ([g84p1, g84p2] : List (Rule (edge g84))).get 10 0 4 (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 10 :=
  combine_pieces g83 g84 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @boundg84) (by exact @boundg2) (by decide) (by decide)

def g79p7 : Rule (edge g79) :=
  labelled_rule g79 g36 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 10 (by exact @boundg36) (by exact @boundg83) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 16 :=
  by_window ([g79p1, g79p6, g79p7] : List (Rule (edge g79))).get 16 0 8 (by decide) (by decide)

def g51p6 : Rule (edge g51) :=
  labelled_rule g51 g44 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 16 (by exact @boundg44) (by exact @boundg79) (by decide) (by decide)

theorem targetg51at30 : Universal (edge g51) 30 :=
  ScoreSeed.by_scores ([g51p0, g51p1, g51p6] : List (Rule (edge g51))).get 30 13 15 (by decide) targetg51at30mid

theorem fixed42s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g50) 11 1 false) 30 :=
  SingleCatalog.placed _ g51 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg51at30) (by decide)

def cell42s0 : ShortWindow.Cell := ⟨42,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g49) 12 true (edge ForkSavingsGroup2.g50) 11
    ForkSavingsGroup2.site042Labels ForkSavingsGroup2.site042Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed42s0)⟩

def g86 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def targetg86at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg86at30mid : PortOrder.Middle (edge g86) 30 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g86) targetg86at30grade 30 13 15 {12}
    [(11,12,true,0), (14,12,false,0), (0,11,true,0), (15,14,true,0), (16,14,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (10,8,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g86) (edge g2) targetg86at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g87 : Edges 16 := [(0,1), (1,2), (3,2), (4,2), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g88 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (6,5), (6,7), (8,6), (8,9), (8,10)]

theorem boundg88 : Universal (edge g88) 12 :=
  LeafCertificates.relabel g88 g48 ([0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg87 : Universal (edge g87) 17 :=
  combine_pieces g87 g53 g88 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    7 12 (by exact @boundg53) (by exact @boundg88) (by decide) (by decide)

def g86p0 : Rule (edge g86) :=
  labelled_rule g86 g87 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg87) (by exact @boundg4) (by decide) (by decide)

def g89 : Edges 16 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (13,11), (13,14), (13,15)]

def g90 : Edges 12 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8), (9,7), (9,10), (9,11)]

def g91 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8)]

def g92 : Edges 9 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (7,6), (7,8)]

def g92p3 : Rule (edge g92) :=
  labelled_rule g92 g9 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg9) (by exact @boundg59) (by decide) (by decide)

def g92p4 : Rule (edge g92) :=
  labelled_rule g92 g4 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg72) (by decide) (by decide)

def g92p2 : Rule (edge g92) :=
  labelled_rule g92 g36 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg36) (by exact @boundg61) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 10 :=
  by_window ([g92p3, g92p4, g92p2] : List (Rule (edge g92))).get 10 0 5 (by decide) (by decide)

theorem boundg91 : Universal (edge g91) 11 :=
  combine_pieces g91 g92 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    10 2 (by exact @boundg92) (by exact @boundg9) (by decide) (by decide)

def g90p9 : Rule (edge g90) :=
  labelled_rule g90 g4 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg91) (by decide) (by decide)

def g93 : Edges 5 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg93 : Universal (edge g93) 7 :=
  LeafCertificates.relabel g93 g53 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg53) (by decide)

def g90p6 : Rule (edge g90) :=
  labelled_rule g90 g93 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 7 (by exact @boundg93) (by exact @boundg78) (by decide) (by decide)

def g94 : Edges 8 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0)]

def g95 : Edges 7 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0)]

def g95p3 : Rule (edge g95) :=
  labelled_rule g95 g9 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3)]).get
    2 4 (by exact @boundg9) (by exact @boundg75) (by decide) (by decide)

def g95p4 : Rule (edge g95) :=
  labelled_rule g95 g4 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg4) (by exact @boundg74) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 9 :=
  by_window ([g95p3, g95p4] : List (Rule (edge g95))).get 9 0 4 (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 9 :=
  combine_pieces g94 g95 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg95) (by exact @boundg2) (by decide) (by decide)

def g90p7 : Rule (edge g90) :=
  labelled_rule g90 g28 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @boundg28) (by exact @boundg94) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 16 :=
  by_window ([g90p9, g90p6, g90p7] : List (Rule (edge g90))).get 16 0 7 (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 18 :=
  combine_pieces g89 g90 g57 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg90) (by exact @boundg57) (by decide) (by decide)

def g86p1 : Rule (edge g86) :=
  labelled_rule g86 g4 g89 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg89) (by decide) (by decide)

def g96 : Edges 11 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (8,7), (9,8), (10,8)]

def g97 : Edges 10 := [(1,2), (3,2), (4,2), (5,0), (6,5), (7,6), (8,7), (9,7)]

theorem boundg97 : Universal (edge g97) 11 :=
  combine_pieces g97 g57 g78 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 7 (by exact @boundg57) (by exact @boundg78) (by decide) (by decide)

def g96p1 : Rule (edge g96) :=
  labelled_rule g96 g4 g97 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg97) (by decide) (by decide)

def g96p6 : Rule (edge g96) :=
  labelled_rule g96 g44 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @boundg44) (by exact @boundg81) (by decide) (by decide)

theorem boundg96 : Universal (edge g96) 16 :=
  by_window ([g96p1, g96p6] : List (Rule (edge g96))).get 16 0 8 (by decide) (by decide)

def g86p11 : Rule (edge g86) :=
  labelled_rule g86 g93 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 16 (by exact @boundg93) (by exact @boundg96) (by decide) (by decide)

theorem targetg86at30 : Universal (edge g86) 30 :=
  ScoreSeed.by_scores ([g86p0, g86p1, g86p11] : List (Rule (edge g86))).get 30 13 15 (by decide) targetg86at30mid

theorem fixed42s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g50) 11 1 true) 30 :=
  SingleCatalog.placed _ g86 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg86at30) (by decide)

def cell42s1 : ShortWindow.Cell := ⟨42,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g49) 12 true (edge ForkSavingsGroup2.g50) 11
    ForkSavingsGroup2.site042Labels ForkSavingsGroup2.site042Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed42s1)⟩

def g98 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g99 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (2,3), (4,3), (5,3), (6,7), (7,8), (8,9), (8,10), (11,12), (12,14), (13,12), (14,15), (14,16)]

def targetg98at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg98at30mid : PortOrder.Middle (edge g99) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g99) targetg98at30grade 30 12 16 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,true,0), (3,2,true,0), (14,12,true,0), (4,3,false,0), (5,3,false,0), (15,14,true,0), (16,14,true,0), (13,12,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g99) (edge g2) targetg98at30grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g100 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g101 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

theorem boundg101 : Universal (edge g101) 8 :=
  LeafCertificates.relabel g101 PortBatch.g33 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg33) (by decide)

theorem boundg100 : Universal (edge g100) 17 :=
  combine_pieces g100 g101 g54 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg101) (by exact @boundg54) (by decide) (by decide)

def g98p0 : Rule (edge g98) :=
  labelled_rule g98 g100 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg100) (by exact @boundg4) (by decide) (by decide)

def g102 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg102 : Universal (edge g102) 18 :=
  combine_pieces g102 g56 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 6 (by exact @boundg56) (by exact @boundg7) (by decide) (by decide)

def g98p1 : Rule (edge g98) :=
  labelled_rule g98 g4 g102 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg102) (by decide) (by decide)

theorem targetg98at30 : Universal (edge g98) 30 :=
  ScoreSeed.by_scores ([g98p0, g98p1] : List (Rule (edge g98))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g98) (E:=edge g99) (by decide) targetg98at30mid (by decide))

theorem fixed43s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g61) 11 1 false) 30 :=
  SingleCatalog.placed _ g98 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg98at30) (by decide)

def cell43s0 : ShortWindow.Cell := ⟨43,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g60) 12 true (edge ForkSavingsGroup2.g61) 11
    ForkSavingsGroup2.site043Labels ForkSavingsGroup2.site043Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed43s0)⟩

def g103 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (12,11), (12,13), (14,12), (14,15), (14,16)]

def g104 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (2,3), (4,3), (5,3), (6,7), (7,8), (8,9), (8,10), (11,12), (12,14), (13,12), (15,14), (16,14)]

def targetg103at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg103at30mid : PortOrder.Middle (edge g104) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g104) targetg103at30grade 30 12 16 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (12,11,true,0), (3,2,true,0), (14,12,true,0), (4,3,false,0), (5,3,false,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g104) (edge g2) targetg103at30grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g105 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7), (11,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg105 : Universal (edge g105) 17 :=
  combine_pieces g105 g101 g88 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg101) (by exact @boundg88) (by decide) (by decide)

def g103p0 : Rule (edge g103) :=
  labelled_rule g103 g105 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg105) (by exact @boundg4) (by decide) (by decide)

def g106 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (8,7), (9,7), (10,0), (11,10), (11,12), (13,11), (13,14), (13,15)]

theorem boundg106 : Universal (edge g106) 18 :=
  combine_pieces g106 g90 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg90) (by exact @boundg7) (by decide) (by decide)

def g103p1 : Rule (edge g103) :=
  labelled_rule g103 g4 g106 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg106) (by decide) (by decide)

theorem targetg103at30 : Universal (edge g103) 30 :=
  ScoreSeed.by_scores ([g103p0, g103p1] : List (Rule (edge g103))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g103) (E:=edge g104) (by decide) targetg103at30mid (by decide))

theorem fixed43s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g61) 11 1 true) 30 :=
  SingleCatalog.placed _ g103 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg103at30) (by decide)

def cell43s1 : ShortWindow.Cell := ⟨43,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g60) 12 true (edge ForkSavingsGroup2.g61) 11
    ForkSavingsGroup2.site043Labels ForkSavingsGroup2.site043Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed43s1)⟩

def g107 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg107at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg107at30mid : PortOrder.Middle (edge g107) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g107) targetg107at30grade 30 12 15 {12}
    [(11,12,true,0), (14,12,false,0), (0,11,true,0), (15,14,false,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (9,8,true,0), (4,3,false,0), (5,3,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g107) (edge g2) targetg107at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g108 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (7,6), (7,8), (9,6), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg108 : Universal (edge g108) 16 :=
  combine_pieces g108 g79 g40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg79) (by exact @boundg40) (by decide) (by decide)

def g107p6 : Rule (edge g107) :=
  labelled_rule g107 g4 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg4) (by exact @boundg108) (by decide) (by decide)

def g109 : Edges 16 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (7,8), (9,6), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g110 : Edges 5 := [(0,1), (2,1), (2,3), (4,1)]

def g111 : Edges 11 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg110 : Universal (edge g110) 8 :=
  LeafCertificates.relabel g110 g101 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @boundg101) (by decide)

theorem boundg111 : Universal (edge g111) 13 :=
  combine_pieces g111 g53 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 8 (by exact @boundg53) (by exact @boundg17) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 18 :=
  combine_pieces g109 g110 g111 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg110) (by exact @boundg111) (by decide) (by decide)

def g107p0 : Rule (edge g107) :=
  labelled_rule g107 g109 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg109) (by exact @boundg4) (by decide) (by decide)

theorem targetg107at30 : Universal (edge g107) 30 :=
  ScoreSeed.by_scores ([g107p6, g107p0] : List (Rule (edge g107))).get 30 12 15 (by decide) targetg107at30mid

theorem fixed44s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g72) 11 1 false) 30 :=
  SingleCatalog.placed _ g107 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg107at30) (by decide)

def cell44s0 : ShortWindow.Cell := ⟨44,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g71) 12 true (edge ForkSavingsGroup2.g72) 11
    ForkSavingsGroup2.site044Labels ForkSavingsGroup2.site044Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed44s0)⟩

def g112 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg112at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg112at30mid : PortOrder.Middle (edge g112) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g112) targetg112at30grade 30 12 15 {12}
    [(11,12,true,0), (14,12,false,0), (0,11,true,0), (15,14,false,0), (16,14,false,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g112) (edge g2) targetg112at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113 : Edges 16 := [(1,0), (1,2), (2,3), (4,3), (5,3), (7,6), (8,7), (9,6), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg113 : Universal (edge g113) 16 :=
  combine_pieces g113 g79 g75 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg79) (by exact @boundg75) (by decide) (by decide)

def g112p6 : Rule (edge g112) :=
  labelled_rule g112 g4 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg4) (by exact @boundg113) (by decide) (by decide)

def g114 : Edges 16 := [(0,1), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g115 : Edges 11 := [(0,1), (2,1), (3,2), (4,1), (6,5), (6,7), (8,6), (9,8), (10,8)]

theorem boundg115 : Universal (edge g115) 13 :=
  LeafCertificates.relabel g115 g111 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg111) (by decide)

theorem boundg114 : Universal (edge g114) 18 :=
  combine_pieces g114 g53 g115 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    7 13 (by exact @boundg53) (by exact @boundg115) (by decide) (by decide)

def g112p0 : Rule (edge g112) :=
  labelled_rule g112 g114 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg114) (by exact @boundg4) (by decide) (by decide)

theorem targetg112at30 : Universal (edge g112) 30 :=
  ScoreSeed.by_scores ([g112p6, g112p0] : List (Rule (edge g112))).get 30 12 15 (by decide) targetg112at30mid

theorem fixed45s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g75) 11 1 false) 30 :=
  SingleCatalog.placed _ g112 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg112at30) (by decide)

def cell45s0 : ShortWindow.Cell := ⟨45,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g74) 12 true (edge ForkSavingsGroup2.g75) 11
    ForkSavingsGroup2.site045Labels ForkSavingsGroup2.site045Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed45s0)⟩

def g116 : Edges 17 := [(1,0), (1,2), (2,3), (4,3), (5,3), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def targetg116at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0]).get

theorem targetg116at30mid : PortOrder.Middle (edge g116) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g116) targetg116at30grade 30 12 15 {12}
    [(11,12,true,0), (14,12,false,0), (0,11,true,0), (15,14,false,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (10,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (16,14,false,0), (13,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g116) (edge g2) targetg116at30grade {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g117 : Edges 16 := [(0,1), (1,2), (3,2), (4,2), (6,5), (6,7), (6,9), (8,7), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g118 : Edges 5 := [(1,0), (1,2), (1,4), (3,2)]

theorem boundg118 : Universal (edge g118) 8 :=
  LeafCertificates.relabel g118 g110 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg110) (by decide)

theorem boundg117 : Universal (edge g117) 18 :=
  combine_pieces g117 g118 g111 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg118) (by exact @boundg111) (by decide) (by decide)

def g116p0 : Rule (edge g116) :=
  labelled_rule g116 g117 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg117) (by exact @boundg4) (by decide) (by decide)

def g119 : Edges 16 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g120 : Edges 12 := [(1,0), (2,1), (2,3), (2,5), (4,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g121 : Edges 11 := [(1,0), (3,2), (5,0), (6,5), (6,7), (8,6), (9,8), (10,8)]

def g122 : Edges 8 := [(1,0), (2,0), (3,2), (3,4), (5,3), (6,5), (7,5)]

def g122p5 : Rule (edge g122) :=
  labelled_rule g122 g9 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg61) (by decide) (by decide)

def g122p1 : Rule (edge g122) :=
  labelled_rule g122 g4 g64 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg64) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 10 :=
  by_window ([g122p5, g122p1] : List (Rule (edge g122))).get 10 0 5 (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 11 :=
  combine_pieces g121 g122 g66 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg122) (by exact @boundg66) (by decide) (by decide)

def g120p2 : Rule (edge g120) :=
  labelled_rule g120 g4 g121 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg4) (by exact @boundg121) (by decide) (by decide)

def g123 : Edges 4 := [(0,1), (0,3), (2,1)]

theorem boundg123 : Universal (edge g123) 4 :=
  LeafCertificates.relabel g123 g40 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @boundg40) (by decide)

def g120p1 : Rule (edge g120) :=
  labelled_rule g120 g123 g64 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg123) (by exact @boundg64) (by decide) (by decide)

theorem boundg120 : Universal (edge g120) 16 :=
  by_window ([g120p2, g120p1] : List (Rule (edge g120))).get 16 0 8 (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 18 :=
  combine_pieces g119 g120 g57 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg120) (by exact @boundg57) (by decide) (by decide)

def g116p1 : Rule (edge g116) :=
  labelled_rule g116 g4 g119 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg119) (by decide) (by decide)

def g116p6 : Rule (edge g116) :=
  labelled_rule g116 g123 g79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 16 (by exact @boundg123) (by exact @boundg79) (by decide) (by decide)

theorem targetg116at30 : Universal (edge g116) 30 :=
  ScoreSeed.by_scores ([g116p0, g116p1, g116p6] : List (Rule (edge g116))).get 30 12 15 (by decide) targetg116at30mid

theorem fixed46s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g82) 11 1 false) 30 :=
  SingleCatalog.placed _ g116 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg116at30) (by decide)

def cell46s0 : ShortWindow.Cell := ⟨46,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g81) 12 true (edge ForkSavingsGroup2.g82) 11
    ForkSavingsGroup2.site046Labels ForkSavingsGroup2.site046Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed46s0)⟩

def g124 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (12,11), (12,13), (14,12), (15,14), (16,14)]

def g125 : Edges 17 := [(0,1), (0,6), (0,11), (2,1), (2,3), (4,3), (5,3), (6,7), (8,7), (8,9), (10,7), (11,12), (12,14), (13,12), (14,15), (14,16)]

def targetg124at30grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem targetg124at30mid : PortOrder.Middle (edge g125) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g125) targetg124at30grade 30 12 16 {14}
    [(12,14,false,0), (11,12,false,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (9,8,true,0), (5,3,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g125) (edge g2) targetg124at30grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g126 : Edges 16 := [(1,0), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

def g127 : Edges 13 := [(1,0), (2,0), (3,2), (3,4), (3,6), (5,4), (7,0), (8,7), (8,9), (10,8), (11,10), (12,10)]

def g128 : Edges 12 := [(1,0), (2,0), (4,3), (6,0), (7,6), (7,8), (9,7), (10,9), (11,9)]

def g129 : Edges 9 := [(1,0), (2,0), (3,0), (4,3), (4,5), (6,4), (7,6), (8,6)]

def g130 : Edges 8 := [(3,2), (3,4), (5,3), (6,5), (7,5)]

theorem boundg130 : Universal (edge g130) 8 :=
  combine_pieces g130 g17 g9 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg17) (by exact @boundg9) (by decide) (by decide)

def g129p0 : Rule (edge g129) :=
  labelled_rule g129 g130 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg130) (by exact @boundg4) (by decide) (by decide)

def g129p3 : Rule (edge g129) :=
  labelled_rule g129 g76 g36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg76) (by exact @boundg36) (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 12 :=
  by_window ([g129p0, g129p3] : List (Rule (edge g129))).get 12 6 0 (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 12 :=
  combine_pieces g128 g129 g66 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg129) (by exact @boundg66) (by decide) (by decide)

def g127p3 : Rule (edge g127) :=
  labelled_rule g127 g4 g128 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg4) (by exact @boundg128) (by decide) (by decide)

def g127p2 : Rule (edge g127) :=
  labelled_rule g127 g123 g122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @boundg123) (by exact @boundg122) (by decide) (by decide)

def g131 : Edges 7 := [(1,0), (2,0), (3,2), (3,4), (3,6), (5,4)]

def g131p2 : Rule (edge g131) :=
  labelled_rule g131 g123 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg123) (by exact @boundg12) (by decide) (by decide)

def g132 : Edges 6 := [(1,0), (2,0), (3,2), (3,5)]

theorem boundg132 : Universal (edge g132) 6 :=
  combine_pieces g132 g61 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4]).get
    5 1 (by exact @boundg61) (by exact @boundg2) (by decide) (by decide)

def g131p4 : Rule (edge g131) :=
  labelled_rule g131 g132 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg132) (by exact @boundg4) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 8 :=
  by_window ([g131p2, g131p4] : List (Rule (edge g131))).get 8 4 0 (by decide) (by decide)

def g127p7 : Rule (edge g127) :=
  labelled_rule g127 g76 g131 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 8 (by exact @boundg76) (by exact @boundg131) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 16 :=
  by_window ([g127p3, g127p2, g127p7] : List (Rule (edge g127))).get 16 0 8 (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 17 :=
  combine_pieces g126 g127 g28 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 4 (by exact @boundg127) (by exact @boundg28) (by decide) (by decide)

def g124p2 : Rule (edge g124) :=
  labelled_rule g124 g126 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg126) (by exact @boundg4) (by decide) (by decide)

def g133 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,9), (8,7), (10,0), (11,10), (11,12), (13,11), (14,13), (15,13)]

theorem boundg133 : Universal (edge g133) 18 :=
  combine_pieces g133 g120 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @boundg120) (by exact @boundg7) (by decide) (by decide)

def g124p1 : Rule (edge g124) :=
  labelled_rule g124 g4 g133 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg4) (by exact @boundg133) (by decide) (by decide)

theorem targetg124at30 : Universal (edge g124) 30 :=
  ScoreSeed.by_scores ([g124p2, g124p1] : List (Rule (edge g124))).get 30 13 17 (by decide) (PortOrder.turn_middle (D:=edge g124) (E:=edge g125) (by decide) targetg124at30mid (by decide))

theorem fixed49s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g97) 11 1 false) 30 :=
  SingleCatalog.placed _ g124 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg124at30) (by decide)

def cell49s0 : ShortWindow.Cell := ⟨49,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g96) 12 true (edge ForkSavingsGroup2.g97) 11
    ForkSavingsGroup2.site049Labels ForkSavingsGroup2.site049Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed49s0)⟩

def g134 : Edges 17 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (12,13), (14,12), (15,14), (16,14)]

def g135 : Edges 5 := []

def g136 : Edges 11 := [(0,1), (3,0), (3,4), (3,5), (6,3), (6,7), (8,6), (9,8), (10,8)]

theorem boundg135 : Universal (edge g135) 5 :=
  LeafCertificates.relabel g135 PendantCases.g98 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg98) (by decide)

def g137 : Edges 10 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (7,5), (8,7), (9,7)]

def g138 : Edges 4 := [(0,1)]

theorem boundg138 : Universal (edge g138) 4 :=
  LeafCertificates.relabel g138 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

def g137p2 : Rule (edge g137) :=
  labelled_rule g137 g76 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @boundg76) (by exact @boundg138) (by decide) (by decide)

def g139 : Edges 6 := [(0,1), (2,0), (2,3), (2,4)]

theorem boundg139 : Universal (edge g139) 7 :=
  LeafCertificates.relabel g139 PendantCases.g656 ([1, 2, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg656) (by decide)

def g137p5 : Rule (edge g137) :=
  labelled_rule g137 g36 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg36) (by exact @boundg139) (by decide) (by decide)

def g140 : Edges 7 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6)]

theorem boundg140 : Universal (edge g140) 9 :=
  LeafCertificates.relabel g140 PortBatch.g759 ([3, 4, 2, 5, 6, 1, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg759) (by decide)

def g137p7 : Rule (edge g137) :=
  labelled_rule g137 g9 g140 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg140) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 13 :=
  by_window ([g137p2, g137p5, g137p7] : List (Rule (edge g137))).get 13 2 4 (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 13 :=
  combine_pieces g136 g137 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg137) (by exact @boundg2) (by decide) (by decide)

def g134p2 : Rule (edge g134) :=
  labelled_rule g134 g135 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 13 (by exact @boundg135) (by exact @boundg136) (by decide) (by decide)

def g141 : Edges 14 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (12,13)]

def g142 : Edges 8 := [(0,1), (3,0), (3,4), (3,5), (6,3), (6,7)]

theorem boundg142 : Universal (edge g142) 9 :=
  combine_pieces g142 g140 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @boundg140) (by exact @boundg2) (by decide) (by decide)

def g141p2 : Rule (edge g141) :=
  labelled_rule g141 g135 g142 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 9 (by exact @boundg135) (by exact @boundg142) (by decide) (by decide)

def g143 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2)]

theorem boundg143 : Universal (edge g143) 14 :=
  LeafCertificates.relabel g143 PendantCases.g772 ([10, 0, 1, 7, 2, 3, 4, 5, 6, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg772) (by decide)

def g141p9 : Rule (edge g141) :=
  labelled_rule g141 g62 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 14 (by exact @boundg62) (by exact @boundg143) (by decide) (by decide)

def g144 : Edges 13 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (8,10), (11,8), (11,12)]

def g144p2 : Rule (edge g144) :=
  labelled_rule g144 g20 g142 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 9 (by exact @boundg20) (by exact @boundg142) (by decide) (by decide)

def g145 : Edges 10 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2)]

theorem boundg145 : Universal (edge g145) 12 :=
  LeafCertificates.relabel g145 PendantCases.g777 ([9, 0, 1, 6, 2, 3, 4, 5, 7, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg777) (by decide)

def g144p8 : Rule (edge g144) :=
  labelled_rule g144 g62 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 12 (by exact @boundg62) (by exact @boundg145) (by decide) (by decide)

def g146 : Edges 12 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (8,10)]

def g147 : Edges 11 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,0), (8,9), (8,10)]

def g148 : Edges 6 := [(0,1), (3,0), (3,4), (3,5)]

theorem boundg148 : Universal (edge g148) 7 :=
  LeafCertificates.relabel g148 g139 ([0, 1, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg139) (by decide)

def g147p2 : Rule (edge g147) :=
  labelled_rule g147 g20 g148 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg20) (by exact @boundg148) (by decide) (by decide)

def g147p8 : Rule (edge g147) :=
  labelled_rule g147 g4 g145 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg145) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 16 :=
  by_window ([g147p2, g147p8] : List (Rule (edge g147))).get 16 0 7 (by decide) (by decide)

theorem boundg146 : Universal (edge g146) 16 :=
  combine_pieces g146 g147 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    16 1 (by exact @boundg147) (by exact @boundg2) (by decide) (by decide)

def g144p11 : Rule (edge g144) :=
  labelled_rule g144 g4 g146 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg146) (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 18 :=
  by_window ([g144p2, g144p8, g144p11] : List (Rule (edge g144))).get 18 0 9 (by decide) (by decide)

def g141p4 : Rule (edge g141) :=
  labelled_rule g141 g4 g144 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg144) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 20 :=
  by_window ([g141p2, g141p9, g141p4] : List (Rule (edge g141))).get 20 0 9 (by decide) (by decide)

def g134p14 : Rule (edge g134) :=
  labelled_rule g134 g9 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg9) (by exact @boundg141) (by decide) (by decide)

theorem targetg134at30 : Universal (edge g134) 30 :=
  by_window ([g134p2, g134p14] : List (Rule (edge g134))).get 30 2 13 (by decide) (by decide)

theorem fixed50s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g101) 9 1 false) 30 :=
  SingleCatalog.placed _ g134 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg134at30) (by decide)

def cell50s0 : ShortWindow.Cell := ⟨50,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g100) 10 true (edge ForkSavingsGroup2.g101) 9
    ForkSavingsGroup2.site050Labels ForkSavingsGroup2.site050Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed50s0)⟩

def g149 : Edges 17 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (12,13), (14,12), (14,15), (14,16)]

def g150 : Edges 11 := [(0,1), (3,0), (3,4), (3,5), (6,3), (6,7), (8,6), (8,9), (8,10)]

def g151 : Edges 10 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6), (7,5), (7,8), (7,9)]

def g152 : Edges 9 := [(0,1), (2,0), (2,3), (2,4), (5,2), (5,6)]

theorem boundg152 : Universal (edge g152) 9 :=
  combine_pieces g152 g140 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @boundg140) (by exact @boundg9) (by decide) (by decide)

def g151p7 : Rule (edge g151) :=
  labelled_rule g151 g4 g152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg152) (by decide) (by decide)

def g151p5 : Rule (edge g151) :=
  labelled_rule g151 g28 g139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg28) (by exact @boundg139) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 14 :=
  by_window ([g151p7, g151p5] : List (Rule (edge g151))).get 14 0 7 (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 14 :=
  combine_pieces g150 g151 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg151) (by exact @boundg2) (by decide) (by decide)

def g149p2 : Rule (edge g149) :=
  labelled_rule g149 g135 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 14 (by exact @boundg135) (by exact @boundg150) (by decide) (by decide)

def g153 : Edges 16 := [(0,1), (2,1), (2,3), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (9,10), (9,11), (12,9), (12,13)]

theorem boundg153 : Universal (edge g153) 20 :=
  combine_pieces g153 g141 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg141) (by exact @boundg9) (by decide) (by decide)

def g149p14 : Rule (edge g149) :=
  labelled_rule g149 g4 g153 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg153) (by decide) (by decide)

theorem targetg149at30 : Universal (edge g149) 30 :=
  by_window ([g149p2, g149p14] : List (Rule (edge g149))).get 30 0 14 (by decide) (by decide)

theorem fixed50s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g101) 9 1 true) 30 :=
  SingleCatalog.placed _ g149 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg149at30) (by decide)

def cell50s1 : ShortWindow.Cell := ⟨50,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g100) 10 true (edge ForkSavingsGroup2.g101) 9
    ForkSavingsGroup2.site050Labels ForkSavingsGroup2.site050Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed50s1)⟩

def g154 : Edges 17 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (12,13), (14,12), (15,14), (16,14)]

def g155 : Edges 11 := [(0,1), (0,4), (0,5), (3,0), (6,3), (6,7), (8,6), (9,8), (10,8)]

def g156 : Edges 10 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (7,5), (8,7), (9,7)]

def g157 : Edges 6 := [(0,1), (0,3), (0,4), (2,0)]

theorem boundg157 : Universal (edge g157) 7 :=
  LeafCertificates.relabel g157 PortBatch.g373 ([1, 2, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g156p5 : Rule (edge g156) :=
  labelled_rule g156 g36 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg36) (by exact @boundg157) (by decide) (by decide)

def g158 : Edges 7 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6)]

def g159 : Edges 3 := [(1,0), (1,2)]

def g160 : Edges 3 := []

theorem boundg159 : Universal (edge g159) 4 :=
  LeafCertificates.relabel g159 g36 ([1, 0, 2]).get true (by decide) (by decide) (by exact @boundg36) (by decide)

theorem boundg160 : Universal (edge g160) 3 :=
  LeafCertificates.relabel g160 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g158p0 : Rule (edge g158) :=
  labelled_rule g158 g159 g160 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2]).get
    4 3 (by exact @boundg159) (by exact @boundg160) (by decide) (by decide)

def g161 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg161 : Universal (edge g161) 6 :=
  LeafCertificates.relabel g161 g57 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg57) (by decide)

def g158p2 : Rule (edge g158) :=
  labelled_rule g158 g62 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 6 (by exact @boundg62) (by exact @boundg161) (by decide) (by decide)

theorem boundg158 : Universal (edge g158) 10 :=
  by_window ([g158p0, g158p2] : List (Rule (edge g158))).get 10 2 3 (by decide) (by decide)

def g156p7 : Rule (edge g156) :=
  labelled_rule g156 g9 g158 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg158) (by decide) (by decide)

def g162 : Edges 9 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (7,5), (8,7)]

def g163 : Edges 5 := [(1,0), (1,2), (3,1), (4,3)]

theorem boundg163 : Universal (edge g163) 6 :=
  LeafCertificates.relabel g163 g76 ([3, 2, 4, 0, 1]).get true (by decide) (by decide) (by exact @boundg76) (by decide)

def g162p0 : Rule (edge g162) :=
  labelled_rule g162 g163 g160 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @boundg163) (by exact @boundg160) (by decide) (by decide)

def g162p5 : Rule (edge g162) :=
  labelled_rule g162 g12 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1]).get
    2 7 (by exact @boundg12) (by exact @boundg157) (by decide) (by decide)

def g162p2 : Rule (edge g162) :=
  labelled_rule g162 g70 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @boundg70) (by exact @boundg161) (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 12 :=
  by_window ([g162p0, g162p5, g162p2] : List (Rule (edge g162))).get 12 2 3 (by decide) (by decide)

def g156p8 : Rule (edge g156) :=
  labelled_rule g156 g4 g162 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg162) (by decide) (by decide)

theorem boundg156 : Universal (edge g156) 14 :=
  by_window ([g156p5, g156p7, g156p8] : List (Rule (edge g156))).get 14 0 7 (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 14 :=
  combine_pieces g155 g156 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg156) (by exact @boundg2) (by decide) (by decide)

def g154p2 : Rule (edge g154) :=
  labelled_rule g154 g135 g155 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 14 (by exact @boundg135) (by exact @boundg155) (by decide) (by decide)

def g164 : Edges 14 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (12,13)]

def g165 : Edges 8 := [(0,1), (0,4), (0,5), (3,0), (6,3), (6,7)]

theorem boundg165 : Universal (edge g165) 10 :=
  combine_pieces g165 g158 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg158) (by exact @boundg2) (by decide) (by decide)

def g164p2 : Rule (edge g164) :=
  labelled_rule g164 g135 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 10 (by exact @boundg135) (by exact @boundg165) (by decide) (by decide)

def g166 : Edges 11 := [(0,1), (0,9), (0,10), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2)]

def g167 : Edges 11 := [(1,0), (1,2), (2,3), (2,4), (2,5), (2,6), (2,7), (8,2), (9,0), (10,0)]

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g167) 16 3 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g167) middle0grade 16 3 10 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (9,0,false,0), (10,0,false,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (7,2,true,0), (8,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g167) (edge g2) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g168 : Edges 10 := [(0,8), (0,9), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1)]

def g169 : Edges 7 := [(0,6), (1,0), (2,0), (3,0), (4,0), (5,0)]

theorem boundg169 : Universal (edge g169) 11 :=
  LeafCertificates.relabel g169 PendantCases.g669 ([1, 2, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PendantCases.boundg669) (by decide)

theorem boundg168 : Universal (edge g168) 11 :=
  combine_pieces g168 g169 g28 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2]).get
    11 4 (by exact @boundg169) (by exact @boundg28) (by decide) (by decide)

def g166p1 : Rule (edge g166) :=
  labelled_rule g166 g168 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @boundg168) (by exact @boundg4) (by decide) (by decide)

def g170 : Edges 10 := [(1,0), (1,7), (2,1), (3,1), (4,1), (5,1), (6,1)]

theorem boundg170 : Universal (edge g170) 13 :=
  LeafCertificates.relabel g170 PendantCases.g760 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg760) (by decide)

def g166p0 : Rule (edge g166) :=
  labelled_rule g166 g4 g170 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg170) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 16 :=
  ScoreSeed.by_scores ([g166p1, g166p0] : List (Rule (edge g166))).get 16 5 12 (by decide) (PortOrder.turn_middle (D:=edge g166) (E:=edge g167) (by decide) middle0 (by decide))

def g164p9 : Rule (edge g164) :=
  labelled_rule g164 g62 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 16 (by exact @boundg62) (by exact @boundg166) (by decide) (by decide)

def g171 : Edges 13 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0)]

def g172 : Edges 12 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0)]

def g173 : Edges 6 := [(0,1), (0,4), (0,5), (3,0)]

theorem boundg173 : Universal (edge g173) 7 :=
  LeafCertificates.relabel g173 g157 ([0, 1, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg157) (by decide)

def g172p2 : Rule (edge g172) :=
  labelled_rule g172 g135 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @boundg135) (by exact @boundg173) (by decide) (by decide)

def g172p0 : Rule (edge g172) :=
  labelled_rule g172 g2 g170 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @boundg2) (by exact @boundg170) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 18 :=
  by_window ([g172p2, g172p0] : List (Rule (edge g172))).get 18 1 7 (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 18 :=
  combine_pieces g171 g172 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @boundg172) (by exact @boundg2) (by decide) (by decide)

def g164p12 : Rule (edge g164) :=
  labelled_rule g164 g4 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg171) (by decide) (by decide)

def g164p0 : Rule (edge g164) :=
  labelled_rule g164 g159 g170 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inl 1, .inl 2]).get
    4 13 (by exact @boundg159) (by exact @boundg170) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 20 :=
  by_window ([g164p2, g164p9, g164p12, g164p0] : List (Rule (edge g164))).get 20 0 10 (by decide) (by decide)

def g154p14 : Rule (edge g154) :=
  labelled_rule g154 g9 g164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg9) (by exact @boundg164) (by decide) (by decide)

def g154p0 : Rule (edge g154) :=
  labelled_rule g154 g17 g170 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 13 (by exact @boundg17) (by exact @boundg170) (by decide) (by decide)

theorem targetg154at30 : Universal (edge g154) 30 :=
  by_window ([g154p2, g154p14, g154p0] : List (Rule (edge g154))).get 30 2 13 (by decide) (by decide)

theorem fixed51s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g114) 9 1 false) 30 :=
  SingleCatalog.placed _ g154 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg154at30) (by decide)

def cell51s1 : ShortWindow.Cell := ⟨51,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g113) 10 false (edge ForkSavingsGroup2.g114) 9
    ForkSavingsGroup2.site051Labels ForkSavingsGroup2.site051Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed51s0)⟩

def g174 : Edges 17 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (12,13), (14,12), (14,15), (14,16)]

def g175 : Edges 11 := [(0,1), (0,4), (0,5), (3,0), (6,3), (6,7), (8,6), (8,9), (8,10)]

def g176 : Edges 10 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6), (7,5), (7,8), (7,9)]

def g177 : Edges 9 := [(0,1), (0,3), (0,4), (2,0), (5,2), (5,6)]

theorem boundg177 : Universal (edge g177) 10 :=
  combine_pieces g177 g158 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg158) (by exact @boundg9) (by decide) (by decide)

def g176p7 : Rule (edge g176) :=
  labelled_rule g176 g4 g177 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg4) (by exact @boundg177) (by decide) (by decide)

def g176p5 : Rule (edge g176) :=
  labelled_rule g176 g28 g157 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg28) (by exact @boundg157) (by decide) (by decide)

theorem boundg176 : Universal (edge g176) 14 :=
  by_window ([g176p7, g176p5] : List (Rule (edge g176))).get 14 0 7 (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 14 :=
  combine_pieces g175 g176 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg176) (by exact @boundg2) (by decide) (by decide)

def g174p2 : Rule (edge g174) :=
  labelled_rule g174 g135 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 14 (by exact @boundg135) (by exact @boundg175) (by decide) (by decide)

def g178 : Edges 16 := [(0,1), (0,10), (0,11), (2,1), (2,8), (3,2), (4,2), (5,2), (6,2), (7,2), (9,0), (12,9), (12,13)]

theorem boundg178 : Universal (edge g178) 20 :=
  combine_pieces g178 g164 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    20 2 (by exact @boundg164) (by exact @boundg9) (by decide) (by decide)

def g174p14 : Rule (edge g174) :=
  labelled_rule g174 g4 g178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg178) (by decide) (by decide)

theorem targetg174at30 : Universal (edge g174) 30 :=
  by_window ([g174p2, g174p14] : List (Rule (edge g174))).get 30 0 14 (by decide) (by decide)

theorem fixed51s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g114) 9 1 true) 30 :=
  SingleCatalog.placed _ g174 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg174at30) (by decide)

def cell51s0 : ShortWindow.Cell := ⟨51,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g113) 10 false (edge ForkSavingsGroup2.g114) 9
    ForkSavingsGroup2.site051Labels ForkSavingsGroup2.site051Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed51s1)⟩

def g179 : Edges 17 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13), (14,12), (15,14), (16,14)]

noncomputable def middle1grade : Fin 17 → ℕ := ([15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g179) 30 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g179) middle1grade 30 13 15 {0}
    [(1,0,true,0), (7,0,true,0), (9,0,false,0), (10,0,false,0), (2,1,false,0), (12,1,false,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (13,12,true,0), (14,12,false,0), (15,14,false,0), (16,14,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g179) (edge g2) middle1grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g180 : Edges 16 := [(0,6), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,0), (10,0), (11,12), (13,11), (14,13), (15,13)]

def g181 : Edges 11 := [(0,1), (1,2), (3,0), (4,0), (5,0), (6,7), (8,6), (9,8), (10,8)]

def g182 : Edges 6 := [(0,1), (1,2), (3,0), (4,0), (5,0)]

theorem boundg182 : Universal (edge g182) 8 :=
  LeafCertificates.relabel g182 PortBatch.g119 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg181 : Universal (edge g181) 12 :=
  combine_pieces g181 g182 g76 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg182) (by exact @boundg76) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 17 :=
  combine_pieces g180 g5 g181 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @boundg5) (by exact @boundg181) (by decide) (by decide)

def g179p1 : Rule (edge g179) :=
  labelled_rule g179 g180 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg180) (by exact @boundg4) (by decide) (by decide)

def g183 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g184 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g184p1 : Rule (edge g184) :=
  labelled_rule g184 g20 g17 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg20) (by exact @boundg17) (by decide) (by decide)

def g185 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g185p1 : Rule (edge g185) :=
  labelled_rule g185 g160 g17 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @boundg160) (by exact @boundg17) (by decide) (by decide)

def g186 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g187 : Edges 5 := [(1,0), (2,1), (3,1)]

theorem boundg187 : Universal (edge g187) 5 :=
  LeafCertificates.relabel g187 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def g186p4 : Rule (edge g186) :=
  labelled_rule g186 g36 g187 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg36) (by exact @boundg187) (by decide) (by decide)

def g186p1 : Rule (edge g186) :=
  labelled_rule g186 g9 g17 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @boundg9) (by exact @boundg17) (by decide) (by decide)

def g188 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g189 : Edges 5 := [(1,0), (2,1), (3,0), (3,4)]

theorem boundg189 : Universal (edge g189) 5 :=
  PortSmall.certified g189 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([4, 3, 2, 0, 1]).get, ([0, 2, 1, 3, 4]).get, ([1, 4, 3, 0, 2]).get, ([4, 3, 0, 1, 2]).get, ([2, 0, 3, 1, 4]).get, ([1, 0, 2, 3, 4]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

def g188p5 : Rule (edge g188) :=
  labelled_rule g188 g9 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg189) (by decide) (by decide)

def g190 : Edges 7 := [(1,0), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg190 : Universal (edge g190) 8 :=
  LeafCertificates.relabel g190 g8 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg8) (by decide)

def g188p2 : Rule (edge g188) :=
  labelled_rule g188 g4 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg190) (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 10 :=
  by_window ([g188p5, g188p2] : List (Rule (edge g188))).get 10 0 5 (by decide) (by decide)

def g186p2 : Rule (edge g186) :=
  labelled_rule g186 g4 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg4) (by exact @boundg188) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 12 :=
  by_window ([g186p4, g186p1, g186p2] : List (Rule (edge g186))).get 12 0 5 (by decide) (by decide)

def g185p2 : Rule (edge g185) :=
  labelled_rule g185 g4 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg186) (by decide) (by decide)

def g191 : Edges 6 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg191 : Universal (edge g191) 7 :=
  LeafCertificates.relabel g191 g173 ([3, 0, 1, 4, 5, 2]).get true (by decide) (by decide) (by exact @boundg173) (by decide)

def g185p5 : Rule (edge g185) :=
  labelled_rule g185 g36 g191 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg36) (by exact @boundg191) (by decide) (by decide)

def g192 : Edges 7 := [(1,0), (2,1), (3,1), (4,1), (5,0), (5,6)]

theorem boundg192 : Universal (edge g192) 10 :=
  LeafCertificates.relabel g192 PendantCases.g35 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

def g185p7 : Rule (edge g185) :=
  labelled_rule g185 g9 g192 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @boundg9) (by exact @boundg192) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 14 :=
  by_window ([g185p1, g185p2, g185p5, g185p7] : List (Rule (edge g185))).get 14 0 7 (by decide) (by decide)

def g184p2 : Rule (edge g184) :=
  labelled_rule g184 g4 g185 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg4) (by exact @boundg185) (by decide) (by decide)

def g193 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7)]

def g194 : Edges 7 := [(1,0), (2,0), (3,0), (4,0), (5,6)]

theorem boundg194 : Universal (edge g194) 8 :=
  LeafCertificates.relabel g194 PortBatch.g130 ([1, 2, 3, 4, 5, 0, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

def g193p0 : Rule (edge g193) :=
  labelled_rule g193 g194 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg194) (by exact @boundg4) (by decide) (by decide)

def g193p1 : Rule (edge g193) :=
  labelled_rule g193 g20 g159 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @boundg20) (by exact @boundg159) (by decide) (by decide)

theorem boundg193 : Universal (edge g193) 12 :=
  by_window ([g193p0, g193p1] : List (Rule (edge g193))).get 12 4 0 (by decide) (by decide)

def g184p8 : Rule (edge g184) :=
  labelled_rule g184 g9 g193 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg193) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 16 :=
  by_window ([g184p1, g184p2, g184p8] : List (Rule (edge g184))).get 16 0 8 (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 16 :=
  combine_pieces g183 g184 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg184) (by exact @boundg62) (by decide) (by decide)

def g179p0 : Rule (edge g179) :=
  labelled_rule g179 g160 g183 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @boundg160) (by exact @boundg183) (by decide) (by decide)

def g195 : Edges 16 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0), (11,1), (11,12), (13,11), (14,13), (15,13)]

def g196 : Edges 16 := [(0,8), (0,9), (0,10), (1,0), (1,2), (1,11), (2,3), (2,4), (2,5), (6,0), (7,6), (11,13), (12,11), (13,14), (13,15)]

noncomputable def middle2grade : Fin 16 → ℕ := ([13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g196) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g196) middle2grade 26 12 15 {0}
    [(8,0,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (11,1,true,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,11,true,0), (12,11,false,0), (14,13,true,0), (15,13,true,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g196) (edge g2) middle2grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g197 : Edges 15 := [(0,5), (2,1), (3,1), (4,1), (5,6), (7,0), (8,0), (9,0), (10,11), (12,10), (13,12), (14,12)]

def g198 : Edges 9 := [(1,0), (2,0), (3,0), (4,5), (6,4), (7,6), (8,6)]

def g199 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg199 : Universal (edge g199) 6 :=
  LeafCertificates.relabel g199 g161 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg161) (by decide)

theorem boundg198 : Universal (edge g198) 10 :=
  combine_pieces g198 g199 g76 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 6 (by exact @boundg199) (by exact @boundg76) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 16 :=
  combine_pieces g197 g182 g198 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 10 (by exact @boundg182) (by exact @boundg198) (by decide) (by decide)

def g195p1 : Rule (edge g195) :=
  labelled_rule g195 g197 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg197) (by exact @boundg4) (by decide) (by decide)

def g200 : Edges 12 := [(1,0), (2,1), (3,1), (4,1), (5,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg200 : Universal (edge g200) 14 :=
  combine_pieces g200 g185 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg185) (by exact @boundg62) (by decide) (by decide)

def g195p0 : Rule (edge g195) :=
  labelled_rule g195 g160 g200 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 14 (by exact @boundg160) (by exact @boundg200) (by decide) (by decide)

def g201 : Edges 15 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,0), (10,1), (10,11), (12,10), (13,12), (14,12)]

def g202 : Edges 11 := [(1,0), (2,1), (3,1), (4,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

theorem boundg202 : Universal (edge g202) 12 :=
  combine_pieces g202 g186 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg186) (by exact @boundg62) (by decide) (by decide)

def g201p0 : Rule (edge g201) :=
  labelled_rule g201 g160 g202 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 12 (by exact @boundg160) (by exact @boundg202) (by decide) (by decide)

def g203 : Edges 14 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,0), (9,1), (9,10), (11,9), (12,11), (13,11)]

def g204 : Edges 10 := [(1,0), (2,1), (3,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

theorem boundg204 : Universal (edge g204) 10 :=
  combine_pieces g204 g188 g62 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg188) (by exact @boundg62) (by decide) (by decide)

def g203p0 : Rule (edge g203) :=
  labelled_rule g203 g160 g204 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @boundg160) (by exact @boundg204) (by decide) (by decide)

def g205 : Edges 12 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (7,8), (9,7), (10,9), (11,9)]

def g206 : Edges 8 := [(1,2), (3,0), (3,4), (5,3), (6,5), (7,5)]

theorem boundg206 : Universal (edge g206) 8 :=
  combine_pieces g206 g17 g62 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg17) (by exact @boundg62) (by decide) (by decide)

def g205p0 : Rule (edge g205) :=
  labelled_rule g205 g160 g206 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg160) (by exact @boundg206) (by decide) (by decide)

def g207 : Edges 11 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (7,8), (9,7), (10,9)]

def g208 : Edges 7 := [(1,2), (3,0), (3,4), (5,3), (6,5)]

theorem boundg208 : Universal (edge g208) 7 :=
  LeafCertificates.relabel g208 PortBatch.g257 ([2, 6, 5, 1, 3, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

def g207p0 : Rule (edge g207) :=
  labelled_rule g207 g160 g208 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @boundg160) (by exact @boundg208) (by decide) (by decide)

def g209 : Edges 8 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0)]

theorem boundg209 : Universal (edge g209) 9 :=
  LeafCertificates.relabel g209 PortBatch.g232 ([2, 3, 1, 7, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg232) (by decide)

def g207p7 : Rule (edge g207) :=
  labelled_rule g207 g12 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg12) (by exact @boundg209) (by decide) (by decide)

def g210 : Edges 9 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (7,8)]

def g211 : Edges 5 := [(1,2), (3,0), (3,4)]

theorem boundg211 : Universal (edge g211) 5 :=
  LeafCertificates.relabel g211 PortPilot.g35 ([2, 4, 0, 1, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg35) (by decide)

def g210p0 : Rule (edge g210) :=
  labelled_rule g210 g160 g211 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg160) (by exact @boundg211) (by decide) (by decide)

def g210p7 : Rule (edge g210) :=
  labelled_rule g210 g4 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 9 (by exact @boundg4) (by exact @boundg209) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 12 :=
  by_window ([g210p0, g210p7] : List (Rule (edge g210))).get 12 0 5 (by decide) (by decide)

def g207p9 : Rule (edge g207) :=
  labelled_rule g207 g2 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0]).get
    1 12 (by exact @boundg2) (by exact @boundg210) (by decide) (by decide)

def g212 : Edges 10 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0), (7,1), (7,8), (9,7)]

def g213 : Edges 6 := [(1,2), (3,0), (3,4), (5,3)]

theorem boundg213 : Universal (edge g213) 6 :=
  LeafCertificates.relabel g213 PortPilot.g15 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

def g212p0 : Rule (edge g212) :=
  labelled_rule g212 g160 g213 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg160) (by exact @boundg213) (by decide) (by decide)

def g212p7 : Rule (edge g212) :=
  labelled_rule g212 g2 g209 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg2) (by exact @boundg209) (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 13 :=
  by_window ([g212p0, g212p7] : List (Rule (edge g212))).get 13 1 6 (by decide) (by decide)

def g207p10 : Rule (edge g207) :=
  labelled_rule g207 g4 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ())]).get
    0 13 (by exact @boundg4) (by exact @boundg212) (by decide) (by decide)

theorem boundg207 : Universal (edge g207) 14 :=
  by_window ([g207p0, g207p7, g207p9, g207p10] : List (Rule (edge g207))).get 14 0 7 (by decide) (by decide)

def g205p10 : Rule (edge g205) :=
  labelled_rule g205 g4 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg207) (by decide) (by decide)

def g205p9 : Rule (edge g205) :=
  labelled_rule g205 g9 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1]).get
    2 12 (by exact @boundg9) (by exact @boundg210) (by decide) (by decide)

theorem boundg205 : Universal (edge g205) 16 :=
  by_window ([g205p0, g205p10, g205p9] : List (Rule (edge g205))).get 16 0 8 (by decide) (by decide)

def g203p2 : Rule (edge g203) :=
  labelled_rule g203 g2 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 16 (by exact @boundg2) (by exact @boundg205) (by decide) (by decide)

def g214 : Edges 13 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0), (7,0), (8,1), (8,9), (10,8), (11,10), (12,10)]

def g215 : Edges 9 := [(1,0), (2,3), (4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg215 : Universal (edge g215) 9 :=
  combine_pieces g215 g190 g62 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg190) (by exact @boundg62) (by decide) (by decide)

def g214p0 : Rule (edge g214) :=
  labelled_rule g214 g160 g215 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @boundg160) (by exact @boundg215) (by decide) (by decide)

def g214p2 : Rule (edge g214) :=
  labelled_rule g214 g4 g205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg205) (by decide) (by decide)

def g216 : Edges 10 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0), (7,0), (8,1), (8,9)]

def g217 : Edges 6 := [(1,0), (2,3), (4,0), (4,5)]

theorem boundg217 : Universal (edge g217) 6 :=
  LeafCertificates.relabel g217 PortBatch.g6 ([2, 5, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg6) (by decide)

def g216p0 : Rule (edge g216) :=
  labelled_rule g216 g160 g217 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @boundg160) (by exact @boundg217) (by decide) (by decide)

def g218 : Edges 9 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0), (7,0)]

def g219 : Edges 8 := [(0,1), (0,3), (2,1), (3,4), (5,0), (6,0), (7,0)]

def g220 : Edges 8 := [(0,5), (0,6), (0,7), (1,0), (1,2), (3,0), (4,3)]

noncomputable def middle3grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g220) 11 2 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g220) middle3grade 11 2 7 {0}
    [(1,0,false,0), (2,1,true,0), (3,0,false,0), (4,3,false,0), (5,0,true,0), (6,0,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g220) (edge g2) middle3grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g221 : Edges 7 := [(0,2), (2,3), (4,0), (5,0), (6,0)]

theorem boundg221 : Universal (edge g221) 8 :=
  LeafCertificates.relabel g221 PortBatch.g304 ([1, 6, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

def g219p1 : Rule (edge g219) :=
  labelled_rule g219 g221 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg221) (by exact @boundg4) (by decide) (by decide)

def g222 : Edges 7 := [(0,1), (0,2), (2,3), (4,0), (5,0), (6,0)]

theorem boundg222 : Universal (edge g222) 9 :=
  LeafCertificates.relabel g222 PortBatch.g114 ([1, 2, 0, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

def g219p2 : Rule (edge g219) :=
  labelled_rule g219 g4 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg4) (by exact @boundg222) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 11 :=
  ScoreSeed.by_scores ([g219p1, g219p2] : List (Rule (edge g219))).get 11 3 8 (by decide) (PortOrder.turn_middle (D:=edge g219) (E:=edge g220) (by decide) middle3 (by decide))

theorem boundg218 : Universal (edge g218) 11 :=
  combine_pieces g218 g219 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg219) (by exact @boundg2) (by decide) (by decide)

def g216p8 : Rule (edge g216) :=
  labelled_rule g216 g4 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg218) (by decide) (by decide)

theorem boundg216 : Universal (edge g216) 14 :=
  by_window ([g216p0, g216p8] : List (Rule (edge g216))).get 14 0 6 (by decide) (by decide)

def g214p10 : Rule (edge g214) :=
  labelled_rule g214 g9 g216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @boundg9) (by exact @boundg216) (by decide) (by decide)

theorem boundg214 : Universal (edge g214) 18 :=
  by_window ([g214p0, g214p2, g214p10] : List (Rule (edge g214))).get 18 0 9 (by decide) (by decide)

def g203p3 : Rule (edge g203) :=
  labelled_rule g203 g4 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg214) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 20 :=
  by_window ([g203p0, g203p2, g203p3] : List (Rule (edge g203))).get 20 0 10 (by decide) (by decide)

def g201p3 : Rule (edge g201) :=
  labelled_rule g201 g4 g203 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg4) (by exact @boundg203) (by decide) (by decide)

theorem boundg201 : Universal (edge g201) 24 :=
  by_window ([g201p0, g201p3] : List (Rule (edge g201))).get 24 0 12 (by decide) (by decide)

def g195p3 : Rule (edge g195) :=
  labelled_rule g195 g4 g201 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg4) (by exact @boundg201) (by decide) (by decide)

def g223 : Edges 13 := [(0,1), (0,6), (2,1), (3,2), (4,2), (5,2), (6,7), (8,0), (9,0), (10,0), (11,1), (11,12)]

def g224 : Edges 9 := [(1,0), (2,1), (3,1), (4,1), (5,6), (7,0), (7,8)]

theorem boundg224 : Universal (edge g224) 10 :=
  combine_pieces g224 g192 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    10 2 (by exact @boundg192) (by exact @boundg62) (by decide) (by decide)

def g223p0 : Rule (edge g223) :=
  labelled_rule g223 g160 g224 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @boundg160) (by exact @boundg224) (by decide) (by decide)

def g225 : Edges 12 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,0), (10,1), (10,11)]

def g226 : Edges 8 := [(1,0), (2,1), (3,1), (4,5), (6,0), (6,7)]

def g227 : Edges 6 := [(1,0), (2,1), (3,1), (4,0), (4,5)]

def g227p2 : Rule (edge g227) :=
  labelled_rule g227 g4 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg4) (by exact @boundg189) (by decide) (by decide)

def g227p1 : Rule (edge g227) :=
  labelled_rule g227 g9 g159 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2)]).get
    2 4 (by exact @boundg9) (by exact @boundg159) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 8 :=
  by_window ([g227p2, g227p1] : List (Rule (edge g227))).get 8 0 4 (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 8 :=
  combine_pieces g226 g227 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    8 2 (by exact @boundg227) (by exact @boundg62) (by decide) (by decide)

def g225p0 : Rule (edge g225) :=
  labelled_rule g225 g160 g226 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @boundg160) (by exact @boundg226) (by decide) (by decide)

def g228 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,0)]

def g229 : Edges 10 := [(0,1), (0,5), (2,1), (3,2), (4,2), (5,6), (7,0), (8,0), (9,0)]

def g230 : Edges 6 := [(1,0), (2,1), (3,1), (4,5)]

theorem boundg230 : Universal (edge g230) 6 :=
  LeafCertificates.relabel g230 g213 ([5, 3, 0, 4, 2, 1]).get true (by decide) (by decide) (by exact @boundg213) (by decide)

def g229p0 : Rule (edge g229) :=
  labelled_rule g229 g160 g230 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @boundg160) (by exact @boundg230) (by decide) (by decide)

def g231 : Edges 9 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,0), (8,0)]

def g232 : Edges 5 := [(1,0), (2,1), (3,4)]

theorem boundg232 : Universal (edge g232) 5 :=
  LeafCertificates.relabel g232 PortPilot.g21 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g231p0 : Rule (edge g231) :=
  labelled_rule g231 g160 g232 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @boundg160) (by exact @boundg232) (by decide) (by decide)

def g231p2 : Rule (edge g231) :=
  labelled_rule g231 g2 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 9 (by exact @boundg2) (by exact @boundg222) (by decide) (by decide)

theorem boundg231 : Universal (edge g231) 12 :=
  by_window ([g231p0, g231p2] : List (Rule (edge g231))).get 12 1 5 (by decide) (by decide)

def g229p3 : Rule (edge g229) :=
  labelled_rule g229 g4 g231 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg4) (by exact @boundg231) (by decide) (by decide)

def g229p2 : Rule (edge g229) :=
  labelled_rule g229 g9 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 9 (by exact @boundg9) (by exact @boundg222) (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 14 :=
  by_window ([g229p0, g229p3, g229p2] : List (Rule (edge g229))).get 14 0 6 (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 14 :=
  combine_pieces g228 g229 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0]).get
    14 1 (by exact @boundg229) (by exact @boundg2) (by decide) (by decide)

def g225p10 : Rule (edge g225) :=
  labelled_rule g225 g4 g228 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10)]).get
    0 14 (by exact @boundg4) (by exact @boundg228) (by decide) (by decide)

def g225p2 : Rule (edge g225) :=
  labelled_rule g225 g9 g210 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 12 (by exact @boundg9) (by exact @boundg210) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 16 :=
  by_window ([g225p0, g225p10, g225p2] : List (Rule (edge g225))).get 16 0 8 (by decide) (by decide)

def g223p3 : Rule (edge g223) :=
  labelled_rule g223 g4 g225 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg4) (by exact @boundg225) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 20 :=
  by_window ([g223p0, g223p3] : List (Rule (edge g223))).get 20 0 10 (by decide) (by decide)

def g195p13 : Rule (edge g195) :=
  labelled_rule g195 g9 g223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inl 0, .inl 1]).get
    2 20 (by exact @boundg9) (by exact @boundg223) (by decide) (by decide)

theorem boundg195 : Universal (edge g195) 26 :=
  ScoreSeed.by_scores ([g195p1, g195p0, g195p3, g195p13] : List (Rule (edge g195))).get 26 10 13 (by decide) (PortOrder.turn_middle (D:=edge g195) (E:=edge g196) (by decide) middle2 (by decide))

def g179p3 : Rule (edge g179) :=
  labelled_rule g179 g4 g195 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @boundg4) (by exact @boundg195) (by decide) (by decide)

theorem proofr52s0 : Universal (edge g179) 30 :=
  ScoreSeed.by_scores ([g179p1, g179p0, g179p3] : List (Rule (edge g179))).get 30 13 15 (by decide) middle1

theorem fixed52s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g122) 1 1 false) 30 :=
  SingleCatalog.placed _ g179 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr52s0) (by decide)

def cell52s0 : ShortWindow.Cell := ⟨52,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g121) 7 true (edge ForkSavingsGroup2.g122) 1
    ForkSavingsGroup2.site052Labels ForkSavingsGroup2.site052Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed52s0)⟩

def g233 : Edges 17 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13), (14,12), (14,15), (14,16)]

def targetg233at30grade : Fin 17 → ℕ := ([15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg233at30mid : PortOrder.Middle (edge g233) 30 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g233) targetg233at30grade 30 12 15 {0}
    [(1,0,true,0), (7,0,true,0), (9,0,false,0), (10,0,false,0), (2,1,false,0), (12,1,false,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (14,12,false,0), (15,14,true,0), (16,14,true,0), (13,12,true,0), (5,2,false,0), (6,2,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g233) (edge g2) targetg233at30grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g234 : Edges 16 := [(0,6), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,0), (10,0), (11,12), (13,11), (13,14), (13,15)]

def g235 : Edges 11 := [(0,1), (1,2), (3,0), (4,0), (5,0), (6,7), (8,6), (8,9), (8,10)]

theorem boundg235 : Universal (edge g235) 13 :=
  combine_pieces g235 g182 g93 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg182) (by exact @boundg93) (by decide) (by decide)

theorem boundg234 : Universal (edge g234) 18 :=
  combine_pieces g234 g5 g235 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @boundg5) (by exact @boundg235) (by decide) (by decide)

def g233p1 : Rule (edge g233) :=
  labelled_rule g233 g234 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg234) (by exact @boundg4) (by decide) (by decide)

def g236 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (8,9), (10,8), (10,11), (10,12)]

def g237 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g237p1 : Rule (edge g237) :=
  labelled_rule g237 g20 g30 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @boundg20) (by exact @boundg30) (by decide) (by decide)

def g238 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7)]

theorem boundg238 : Universal (edge g238) 12 :=
  combine_pieces g238 g193 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @boundg193) (by exact @boundg9) (by decide) (by decide)

def g237p8 : Rule (edge g237) :=
  labelled_rule g237 g4 g238 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @boundg4) (by exact @boundg238) (by decide) (by decide)

theorem boundg237 : Universal (edge g237) 16 :=
  by_window ([g237p1, g237p8] : List (Rule (edge g237))).get 16 0 8 (by decide) (by decide)

theorem boundg236 : Universal (edge g236) 16 :=
  combine_pieces g236 g237 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg237) (by exact @boundg62) (by decide) (by decide)

def g233p0 : Rule (edge g233) :=
  labelled_rule g233 g160 g236 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @boundg160) (by exact @boundg236) (by decide) (by decide)

def g239 : Edges 16 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13)]

def g240 : Edges 14 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0), (12,1), (12,13)]

def g241 : Edges 14 := [(0,9), (0,10), (0,11), (1,0), (1,2), (1,12), (2,3), (2,4), (2,5), (2,6), (7,0), (8,7), (13,12)]

noncomputable def middle4grade : Fin 14 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g241) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g241) middle4grade 22 10 12 {0}
    [(9,0,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (12,1,true,0), (8,7,false,0), (3,2,true,0), (4,2,true,0), (13,12,false,0), (5,2,true,0), (6,2,true,0), (10,0,true,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g241) (edge g2) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g242 : Edges 13 := [(0,6), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (9,0), (10,0), (11,12)]

def g243 : Edges 8 := [(0,1), (1,2), (3,0), (4,0), (5,0), (6,7)]

theorem boundg243 : Universal (edge g243) 8 :=
  combine_pieces g243 g182 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg182) (by exact @boundg62) (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 13 :=
  combine_pieces g242 g5 g243 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 8 (by exact @boundg5) (by exact @boundg243) (by decide) (by decide)

def g240p1 : Rule (edge g240) :=
  labelled_rule g240 g242 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg242) (by exact @boundg4) (by decide) (by decide)

def g244 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (8,0), (8,9)]

theorem boundg244 : Universal (edge g244) 12 :=
  combine_pieces g244 g193 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    12 2 (by exact @boundg193) (by exact @boundg62) (by decide) (by decide)

def g240p0 : Rule (edge g240) :=
  labelled_rule g240 g160 g244 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @boundg160) (by exact @boundg244) (by decide) (by decide)

def g245 : Edges 13 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0)]

def g246 : Edges 12 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0), (11,0)]

def g247 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7)]

def g248 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg248 : Universal (edge g248) 9 :=
  LeafCertificates.relabel g248 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg247 : Universal (edge g247) 9 :=
  combine_pieces g247 g248 g62 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg248) (by exact @boundg62) (by decide) (by decide)

def g246p0 : Rule (edge g246) :=
  labelled_rule g246 g160 g247 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    3 9 (by exact @boundg160) (by exact @boundg247) (by decide) (by decide)

def g249 : Edges 11 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0), (10,0)]

def g249p0 : Rule (edge g249) :=
  labelled_rule g249 g9 g247 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg9) (by exact @boundg247) (by decide) (by decide)

def g250 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (5,0)]

theorem boundg250 : Universal (edge g250) 7 :=
  LeafCertificates.relabel g250 PortBatch.g116 ([1, 2, 0, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

def g249p2 : Rule (edge g249) :=
  labelled_rule g249 g20 g250 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @boundg20) (by exact @boundg250) (by decide) (by decide)

def g251 : Edges 10 := [(0,1), (0,7), (2,1), (3,2), (4,2), (5,2), (6,2), (7,8), (9,0)]

def g252 : Edges 5 := [(0,1), (0,2), (2,3), (4,0)]

theorem boundg252 : Universal (edge g252) 5 :=
  LeafCertificates.relabel g252 g67 ([2, 3, 1, 0, 4]).get false (by decide) (by decide) (by exact @boundg67) (by decide)

def g251p2 : Rule (edge g251) :=
  labelled_rule g251 g20 g252 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg20) (by exact @boundg252) (by decide) (by decide)

def g251p0 : Rule (edge g251) :=
  labelled_rule g251 g2 g247 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @boundg2) (by exact @boundg247) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 13 :=
  by_window ([g251p2, g251p0] : List (Rule (edge g251))).get 13 1 5 (by decide) (by decide)

def g249p9 : Rule (edge g249) :=
  labelled_rule g249 g4 g251 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg251) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 15 :=
  by_window ([g249p0, g249p2, g249p9] : List (Rule (edge g249))).get 15 0 7 (by decide) (by decide)

def g246p9 : Rule (edge g246) :=
  labelled_rule g246 g4 g249 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg4) (by exact @boundg249) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 18 :=
  by_window ([g246p0, g246p9] : List (Rule (edge g246))).get 18 0 9 (by decide) (by decide)

theorem boundg245 : Universal (edge g245) 18 :=
  combine_pieces g245 g246 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @boundg246) (by exact @boundg2) (by decide) (by decide)

def g240p12 : Rule (edge g240) :=
  labelled_rule g240 g4 g245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12)]).get
    0 18 (by exact @boundg4) (by exact @boundg245) (by decide) (by decide)

theorem boundg240 : Universal (edge g240) 22 :=
  ScoreSeed.by_scores ([g240p1, g240p0, g240p12] : List (Rule (edge g240))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge g240) (E:=edge g241) (by decide) middle4 (by decide))

theorem boundg239 : Universal (edge g239) 22 :=
  combine_pieces g239 g240 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0, .inr 1]).get
    22 2 (by exact @boundg240) (by exact @boundg9) (by decide) (by decide)

def g233p14 : Rule (edge g233) :=
  labelled_rule g233 g4 g239 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inr ()), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg4) (by exact @boundg239) (by decide) (by decide)

theorem targetg233at30 : Universal (edge g233) 30 :=
  ScoreSeed.by_scores ([g233p1, g233p0, g233p14] : List (Rule (edge g233))).get 30 12 15 (by decide) targetg233at30mid

theorem fixed52s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g122) 1 1 true) 30 :=
  SingleCatalog.placed _ g233 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg233at30) (by decide)

def cell52s1 : ShortWindow.Cell := ⟨52,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g121) 7 true (edge ForkSavingsGroup2.g122) 1
    ForkSavingsGroup2.site052Labels ForkSavingsGroup2.site052Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed52s1)⟩

def g253 : Edges 17 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g254 : Edges 17 := [(0,1), (0,6), (0,12), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,14), (13,12), (14,15), (14,16)]

def targetg253at30grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem targetg253at30mid : PortOrder.Middle (edge g254) 30 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g254) targetg253at30grade 30 10 15 {2}
    [(1,2,true,0), (0,1,false,0), (6,0,true,0), (12,0,true,0), (7,6,false,0), (14,12,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (15,14,true,0), (16,14,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,12,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g254) (edge g2) targetg253at30grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g255 : Edges 15 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (10,11), (12,10), (13,12), (14,12)]

def g256 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g257 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,5), (8,7), (9,7)]

theorem boundg256 : Universal (edge g256) 8 :=
  LeafCertificates.relabel g256 g42 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg42) (by decide)

theorem boundg257 : Universal (edge g257) 11 :=
  combine_pieces g257 g256 g76 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 6 (by exact @boundg256) (by exact @boundg76) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 16 :=
  combine_pieces g255 g256 g257 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @boundg256) (by exact @boundg257) (by decide) (by decide)

def g253p0 : Rule (edge g253) :=
  labelled_rule g253 g255 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 1 (by exact @boundg255) (by exact @boundg2) (by decide) (by decide)

def g258 : Edges 16 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g259 : Edges 12 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2), (7,0), (7,8), (9,7), (10,9), (11,9)]

noncomputable def middle5grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g259) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g259) middle5grade 20 9 10 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,7,false,0), (10,9,false,0), (11,9,false,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g259) (edge g2) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g260 : Edges 11 := [(0,5), (1,0), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g261 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g262 : Edges 5 := [(0,2), (1,0), (3,0), (3,4)]

theorem boundg262 : Universal (edge g262) 5 :=
  LeafCertificates.relabel g262 g14 ([2, 3, 4, 1, 0]).get true (by decide) (by decide) (by exact @boundg14) (by decide)

def g261p5 : Rule (edge g261) :=
  labelled_rule g261 g9 g262 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg262) (by decide) (by decide)

def g263 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (5,4), (6,4)]

theorem boundg263 : Universal (edge g263) 8 :=
  LeafCertificates.relabel g263 g64 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg64) (by decide)

def g261p1 : Rule (edge g261) :=
  labelled_rule g261 g4 g263 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg4) (by exact @boundg263) (by decide) (by decide)

theorem boundg261 : Universal (edge g261) 10 :=
  by_window ([g261p5, g261p1] : List (Rule (edge g261))).get 10 0 5 (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 11 :=
  combine_pieces g260 g261 g160 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg261) (by exact @boundg160) (by decide) (by decide)

def g259p2 : Rule (edge g259) :=
  labelled_rule g259 g260 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg260) (by exact @boundg4) (by decide) (by decide)

def g264 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,0), (6,7), (8,6), (9,8), (10,8)]

theorem boundg264 : Universal (edge g264) 12 :=
  LeafCertificates.relabel g264 g80 ([5, 2, 1, 3, 4, 0, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @boundg80) (by decide)

def g259p1 : Rule (edge g259) :=
  labelled_rule g259 g4 g264 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg4) (by exact @boundg264) (by decide) (by decide)

def g265 : Edges 8 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2)]

def g266 : Edges 7 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2)]

theorem boundg266 : Universal (edge g266) 11 :=
  LeafCertificates.relabel g266 PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem boundg265 : Universal (edge g265) 11 :=
  combine_pieces g265 g266 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    11 1 (by exact @boundg266) (by exact @boundg2) (by decide) (by decide)

def g259p7 : Rule (edge g259) :=
  labelled_rule g259 g36 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg36) (by exact @boundg265) (by decide) (by decide)

theorem boundg259 : Universal (edge g259) 20 :=
  ScoreSeed.by_scores ([g259p2, g259p1, g259p7] : List (Rule (edge g259))).get 20 9 10 (by decide) middle5

theorem boundg258 : Universal (edge g258) 20 :=
  combine_pieces g258 g259 g199 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @boundg259) (by exact @boundg199) (by decide) (by decide)

def g253p1 : Rule (edge g253) :=
  labelled_rule g253 g4 g258 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg258) (by decide) (by decide)

def g267 : Edges 16 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g268 : Edges 13 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g269 : Edges 13 := [(0,1), (0,2), (0,8), (3,2), (3,4), (3,5), (3,6), (7,0), (8,10), (9,8), (10,11), (10,12)]

noncomputable def middle6grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g269) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g269) middle6grade 20 8 10 {10}
    [(8,10,false,0), (0,8,false,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (11,10,true,0), (9,8,false,0), (12,10,true,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g269) (edge g2) middle6grade {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g270 : Edges 11 := [(1,2), (3,2), (4,2), (5,2), (6,7), (8,6), (9,8), (10,8)]

def g271 : Edges 6 := [(1,2), (3,1), (4,3), (5,3)]

theorem boundg271 : Universal (edge g271) 6 :=
  LeafCertificates.relabel g271 g39 ([1, 2, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg39) (by decide)

theorem boundg270 : Universal (edge g270) 11 :=
  combine_pieces g270 g256 g271 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @boundg256) (by exact @boundg271) (by decide) (by decide)

def g268p0 : Rule (edge g268) :=
  labelled_rule g268 g270 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg270) (by exact @boundg2) (by decide) (by decide)

def g272 : Edges 12 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg272 : Universal (edge g272) 14 :=
  combine_pieces g272 g261 g199 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 6 (by exact @boundg261) (by exact @boundg199) (by decide) (by decide)

def g268p2 : Rule (edge g268) :=
  labelled_rule g268 g4 g272 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg272) (by decide) (by decide)

def g273 : Edges 9 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

def g274 : Edges 8 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3)]

theorem boundg274 : Universal (edge g274) 12 :=
  LeafCertificates.relabel g274 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

theorem boundg273 : Universal (edge g273) 12 :=
  combine_pieces g273 g274 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    12 1 (by exact @boundg274) (by exact @boundg2) (by decide) (by decide)

def g268p8 : Rule (edge g268) :=
  labelled_rule g268 g36 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg36) (by exact @boundg273) (by decide) (by decide)

def g275 : Edges 12 := [(0,6), (1,0), (2,0), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g276 : Edges 9 := [(0,3), (1,0), (2,0), (4,0), (4,5), (6,4), (7,6), (8,6)]

def g277 : Edges 7 := [(2,3), (4,2), (5,4), (6,4)]

theorem boundg277 : Universal (edge g277) 7 :=
  LeafCertificates.relabel g277 PendantCorners06.g63 ([2, 3, 1, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg63) (by decide)

def g276p0 : Rule (edge g276) :=
  labelled_rule g276 g277 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg277) (by exact @boundg2) (by decide) (by decide)

def g278 : Edges 5 := [(0,3), (1,0), (2,0)]

theorem boundg278 : Universal (edge g278) 5 :=
  LeafCertificates.relabel g278 g187 ([1, 2, 3, 0, 4]).get false (by decide) (by decide) (by exact @boundg187) (by decide)

def g276p4 : Rule (edge g276) :=
  labelled_rule g276 g36 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg36) (by exact @boundg278) (by decide) (by decide)

theorem boundg276 : Universal (edge g276) 12 :=
  by_window ([g276p0, g276p4] : List (Rule (edge g276))).get 12 4 1 (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 12 :=
  combine_pieces g275 g276 g160 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg276) (by exact @boundg160) (by decide) (by decide)

def g268p3 : Rule (edge g268) :=
  labelled_rule g268 g275 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg275) (by exact @boundg4) (by decide) (by decide)

theorem boundg268 : Universal (edge g268) 20 :=
  ScoreSeed.by_scores ([g268p0, g268p2, g268p8, g268p3] : List (Rule (edge g268))).get 20 9 11 (by decide) (PortOrder.turn_middle (D:=edge g268) (E:=edge g269) (by decide) middle6 (by decide))

theorem boundg267 : Universal (edge g267) 20 :=
  combine_pieces g267 g268 g160 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @boundg268) (by exact @boundg160) (by decide) (by decide)

def g253p2 : Rule (edge g253) :=
  labelled_rule g253 g267 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg267) (by exact @boundg4) (by decide) (by decide)

theorem targetg253at30 : Universal (edge g253) 30 :=
  ScoreSeed.by_scores ([g253p0, g253p1, g253p2] : List (Rule (edge g253))).get 30 14 19 (by decide) (PortOrder.turn_middle (D:=edge g253) (E:=edge g254) (by decide) targetg253at30mid (by decide))

theorem fixed53s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g132) 0 1 false) 30 :=
  SingleCatalog.placed _ g253 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @targetg253at30) (by decide)

def cell53s1 : ShortWindow.Cell := ⟨53,1,true,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g131) 11 false (edge ForkSavingsGroup2.g132) 0
    ForkSavingsGroup2.site053Labels ForkSavingsGroup2.site053Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q true 1 30
    (by exact @fixed53s0)⟩

def g279 : Edges 17 := [(0,11), (1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (6,7), (8,7), (9,7), (10,7), (12,0), (12,13), (14,12), (14,15), (14,16)]

def g280 : Edges 17 := [(0,1), (0,6), (0,12), (2,1), (2,3), (2,4), (2,5), (7,6), (7,8), (7,9), (7,10), (11,0), (12,14), (13,12), (15,14), (16,14)]

noncomputable def middle7grade : Fin 17 → ℕ := ([0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g280) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g280) middle7grade 30 10 16 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (6,0,true,0), (12,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,12,true,0), (15,14,false,0), (16,14,false,0), (13,12,false,0), (5,2,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g280) (edge g2) middle7grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g281 : Edges 15 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,6), (8,6), (9,6), (10,11), (12,10), (12,13), (12,14)]

def g282 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (5,6), (7,5), (7,8), (7,9)]

theorem boundg282 : Universal (edge g282) 12 :=
  combine_pieces g282 g256 g93 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg256) (by exact @boundg93) (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 17 :=
  combine_pieces g281 g256 g282 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg256) (by exact @boundg282) (by decide) (by decide)

def g279p0 : Rule (edge g279) :=
  labelled_rule g279 g281 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg281) (by exact @boundg2) (by decide) (by decide)

def g283 : Edges 16 := [(0,10), (2,1), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g284 : Edges 12 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,2), (7,0), (7,8), (9,7), (9,10), (9,11)]

noncomputable def middle8grade : Fin 12 → ℕ := ([0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g284) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g284) middle8grade 20 9 10 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (7,0,false,0), (9,7,false,0), (10,9,true,0), (11,9,true,0), (8,7,true,0), (6,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g284) (edge g2) middle8grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g285 : Edges 11 := [(0,5), (1,0), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g286 : Edges 8 := [(0,2), (1,0), (3,0), (3,4), (5,3), (5,6), (5,7)]

def g287 : Edges 7 := [(0,2), (1,0), (3,0), (3,4)]

theorem boundg287 : Universal (edge g287) 7 :=
  LeafCertificates.relabel g287 PortBatch.g421 ([0, 3, 6, 1, 2, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg421) (by decide)

def g286p5 : Rule (edge g286) :=
  labelled_rule g286 g4 g287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg287) (by decide) (by decide)

def g288 : Edges 4 := [(0,2), (1,0)]

theorem boundg288 : Universal (edge g288) 4 :=
  LeafCertificates.relabel g288 PortBatch.g312 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

def g286p3 : Rule (edge g286) :=
  labelled_rule g286 g28 g288 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg28) (by exact @boundg288) (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 11 :=
  by_window ([g286p5, g286p3] : List (Rule (edge g286))).get 11 0 4 (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 11 :=
  combine_pieces g285 g286 g160 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg286) (by exact @boundg160) (by decide) (by decide)

def g284p2 : Rule (edge g284) :=
  labelled_rule g284 g285 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg285) (by exact @boundg4) (by decide) (by decide)

def g289 : Edges 11 := [(0,5), (2,1), (3,1), (4,1), (6,0), (6,7), (8,6), (8,9), (8,10)]

def g290 : Edges 7 := [(0,1), (2,0), (2,3), (4,2), (4,5), (4,6)]

def g291 : Edges 6 := [(0,1), (2,0), (2,3)]

theorem boundg291 : Universal (edge g291) 6 :=
  LeafCertificates.relabel g291 PortBatch.g111 ([2, 5, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

def g290p4 : Rule (edge g290) :=
  labelled_rule g290 g4 g291 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg4) (by exact @boundg291) (by decide) (by decide)

def g290p2 : Rule (edge g290) :=
  labelled_rule g290 g28 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @boundg28) (by exact @boundg13) (by decide) (by decide)

theorem boundg290 : Universal (edge g290) 10 :=
  by_window ([g290p4, g290p2] : List (Rule (edge g290))).get 10 0 3 (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 13 :=
  combine_pieces g289 g290 g199 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @boundg290) (by exact @boundg199) (by decide) (by decide)

def g284p1 : Rule (edge g284) :=
  labelled_rule g284 g4 g289 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg4) (by exact @boundg289) (by decide) (by decide)

def g284p7 : Rule (edge g284) :=
  labelled_rule g284 g28 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg28) (by exact @boundg265) (by decide) (by decide)

theorem boundg284 : Universal (edge g284) 20 :=
  ScoreSeed.by_scores ([g284p2, g284p1, g284p7] : List (Rule (edge g284))).get 20 9 10 (by decide) middle8

theorem boundg283 : Universal (edge g283) 20 :=
  combine_pieces g283 g284 g199 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @boundg284) (by exact @boundg199) (by decide) (by decide)

def g279p1 : Rule (edge g279) :=
  labelled_rule g279 g4 g283 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg4) (by exact @boundg283) (by decide) (by decide)

def g292 : Edges 16 := [(0,10), (1,0), (5,0), (5,6), (7,6), (8,6), (9,6), (11,0), (11,12), (13,11), (13,14), (13,15)]

def g293 : Edges 13 := [(0,7), (1,0), (2,0), (2,3), (4,3), (5,3), (6,3), (8,0), (8,9), (10,8), (10,11), (10,12)]

noncomputable def middle9grade : Fin 13 → ℕ := ([11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g293) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g293) middle9grade 22 10 11 {0}
    [(1,0,false,0), (2,0,false,0), (8,0,false,0), (3,2,true,0), (10,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (11,10,true,0), (12,10,true,0), (9,8,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g293) (edge g2) middle9grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g294 : Edges 12 := [(0,6), (1,0), (2,0), (7,0), (7,8), (9,7), (9,10), (9,11)]

def g295 : Edges 9 := [(0,3), (1,0), (2,0), (4,0), (4,5), (6,4), (6,7), (6,8)]

def g296 : Edges 8 := [(0,3), (1,0), (2,0), (4,0), (4,5)]

theorem boundg296 : Universal (edge g296) 8 :=
  LeafCertificates.relabel g296 PendantCases.g879 ([1, 3, 4, 2, 0, 7, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg879) (by decide)

def g295p6 : Rule (edge g295) :=
  labelled_rule g295 g4 g296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg296) (by decide) (by decide)

def g295p4 : Rule (edge g295) :=
  labelled_rule g295 g28 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @boundg28) (by exact @boundg278) (by decide) (by decide)

theorem boundg295 : Universal (edge g295) 12 :=
  by_window ([g295p6, g295p4] : List (Rule (edge g295))).get 12 0 5 (by decide) (by decide)

theorem boundg294 : Universal (edge g294) 12 :=
  combine_pieces g294 g295 g160 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg295) (by exact @boundg160) (by decide) (by decide)

def g293p3 : Rule (edge g293) :=
  labelled_rule g293 g294 g4 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg294) (by exact @boundg4) (by decide) (by decide)

def g297 : Edges 12 := [(0,6), (1,0), (3,2), (4,2), (5,2), (7,0), (7,8), (9,7), (9,10), (9,11)]

theorem boundg297 : Universal (edge g297) 14 :=
  combine_pieces g297 g286 g199 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg286) (by exact @boundg199) (by decide) (by decide)

def g293p2 : Rule (edge g293) :=
  labelled_rule g293 g4 g297 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg297) (by decide) (by decide)

def g293p8 : Rule (edge g293) :=
  labelled_rule g293 g28 g273 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg28) (by exact @boundg273) (by decide) (by decide)

theorem boundg293 : Universal (edge g293) 22 :=
  ScoreSeed.by_scores ([g293p3, g293p2, g293p8] : List (Rule (edge g293))).get 22 10 11 (by decide) middle9

theorem boundg292 : Universal (edge g292) 22 :=
  combine_pieces g292 g293 g160 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @boundg293) (by exact @boundg160) (by decide) (by decide)

def g279p2 : Rule (edge g279) :=
  labelled_rule g279 g292 g4 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    22 0 (by exact @boundg292) (by exact @boundg4) (by decide) (by decide)

theorem proofr53s1 : Universal (edge g279) 30 :=
  ScoreSeed.by_scores ([g279p0, g279p1, g279p2] : List (Rule (edge g279))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge g279) (E:=edge g280) (by decide) middle7 (by decide))

theorem fixed53s1 : Universal (ForkSavings.Tree (edge ForkSavingsGroup2.g132) 0 1 true) 30 :=
  SingleCatalog.placed _ g279 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr53s1) (by decide)

def cell53s0 : ShortWindow.Cell := ⟨53,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup2.g131) 11 false (edge ForkSavingsGroup2.g132) 0
    ForkSavingsGroup2.site053Labels ForkSavingsGroup2.site053Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed53s1)⟩

def g298 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (9,10), (11,10), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g299 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (10,9), (10,11), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle10grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g299) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g299) middle10grade 30 8 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (10,9,false,0), (11,10,true,0), (6,5,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g299) (edge g2) middle10grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g300 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (8,9), (10,9), (11,12), (13,11), (14,13), (15,13)]

def g301 : Edges 12 := [(1,0), (1,2), (1,3), (4,5), (6,5), (7,8), (9,7), (10,9), (11,9)]

def g302 : Edges 8 := [(0,1), (2,1), (3,4), (5,3), (6,5), (7,5)]

def g303 : Edges 3 := [(0,1), (2,1)]

theorem boundg303 : Universal (edge g303) 4 :=
  LeafCertificates.relabel g303 g159 ([0, 1, 2]).get true (by decide) (by decide) (by exact @boundg159) (by decide)

theorem boundg302 : Universal (edge g302) 9 :=
  combine_pieces g302 g303 g76 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg303) (by exact @boundg76) (by decide) (by decide)

theorem boundg301 : Universal (edge g301) 13 :=
  combine_pieces g301 g7 g302 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg7) (by exact @boundg302) (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 17 :=
  combine_pieces g300 g7 g301 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg7) (by exact @boundg301) (by decide) (by decide)

def g298p0 : Rule (edge g298) :=
  labelled_rule g298 g300 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg300) (by exact @boundg4) (by decide) (by decide)

def g304 : Edges 16 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (10,9), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g305 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g306 : Edges 14 := [(0,1), (0,2), (0,6), (0,9), (2,3), (4,3), (5,3), (7,6), (7,8), (9,11), (10,9), (11,12), (11,13)]

noncomputable def middle11grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g306) 24 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g306) middle11grade 24 8 12 {11}
    [(9,11,false,0), (12,11,true,0), (0,9,false,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (10,9,false,0), (13,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g306) (edge g2) middle11grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g307 : Edges 13 := [(2,1), (2,3), (2,4), (5,6), (7,6), (8,9), (10,8), (11,10), (12,10)]

def g308 : Edges 9 := [(1,2), (3,2), (4,5), (6,4), (7,6), (8,6)]

theorem boundg308 : Universal (edge g308) 9 :=
  combine_pieces g308 g303 g271 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    4 6 (by exact @boundg303) (by exact @boundg271) (by decide) (by decide)

theorem boundg307 : Universal (edge g307) 13 :=
  combine_pieces g307 g7 g308 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @boundg7) (by exact @boundg308) (by decide) (by decide)

def g305p0 : Rule (edge g305) :=
  labelled_rule g305 g307 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @boundg307) (by exact @boundg4) (by decide) (by decide)

def g309 : Edges 13 := [(1,0), (2,0), (3,2), (3,4), (3,5), (7,6), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g310 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g311 : Edges 10 := [(1,0), (2,0), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g312 : Edges 8 := [(1,0), (2,0), (3,0), (3,4), (5,3), (6,5), (7,5)]

def g312p0 : Rule (edge g312) :=
  labelled_rule g312 g277 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg277) (by exact @boundg4) (by decide) (by decide)

def g313 : Edges 4 := [(1,0), (2,0)]

theorem boundg313 : Universal (edge g313) 4 :=
  LeafCertificates.relabel g313 PortBatch.g550 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

def g312p3 : Rule (edge g312) :=
  labelled_rule g312 g36 g313 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @boundg36) (by exact @boundg313) (by decide) (by decide)

theorem boundg312 : Universal (edge g312) 11 :=
  by_window ([g312p0, g312p3] : List (Rule (edge g312))).get 11 4 0 (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 11 :=
  combine_pieces g311 g312 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg312) (by exact @boundg9) (by decide) (by decide)

def g310p3 : Rule (edge g310) :=
  labelled_rule g310 g4 g311 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg4) (by exact @boundg311) (by decide) (by decide)

def g310p2 : Rule (edge g310) :=
  labelled_rule g310 g28 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @boundg28) (by exact @boundg190) (by decide) (by decide)

theorem boundg310 : Universal (edge g310) 16 :=
  by_window ([g310p3, g310p2] : List (Rule (edge g310))).get 16 0 8 (by decide) (by decide)

theorem boundg309 : Universal (edge g309) 16 :=
  combine_pieces g309 g310 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg310) (by exact @boundg12) (by decide) (by decide)

def g305p6 : Rule (edge g305) :=
  labelled_rule g305 g4 g309 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg309) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 24 :=
  ScoreSeed.by_scores ([g305p0, g305p6] : List (Rule (edge g305))).get 24 11 15 (by decide) (PortOrder.turn_middle (D:=edge g305) (E:=edge g306) (by decide) middle11 (by decide))

theorem boundg304 : Universal (edge g304) 24 :=
  combine_pieces g304 g305 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg305) (by exact @boundg9) (by decide) (by decide)

def g298p2 : Rule (edge g298) :=
  labelled_rule g298 g4 g304 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg304) (by decide) (by decide)

def g314 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g315 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (6,5), (7,0), (7,8), (9,7), (10,9), (11,9)]

def g316 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g317 : Edges 9 := [(1,0), (4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg317 : Universal (edge g317) 9 :=
  combine_pieces g317 g190 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg190) (by exact @boundg9) (by decide) (by decide)

def g316p2 : Rule (edge g316) :=
  labelled_rule g316 g4 g317 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg4) (by exact @boundg317) (by decide) (by decide)

def g318 : Edges 6 := [(1,0), (2,1), (2,3), (2,4)]

theorem boundg318 : Universal (edge g318) 7 :=
  LeafCertificates.relabel g318 g148 ([1, 0, 3, 4, 5, 2]).get false (by decide) (by decide) (by exact @boundg148) (by decide)

def g316p5 : Rule (edge g316) :=
  labelled_rule g316 g36 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @boundg36) (by exact @boundg318) (by decide) (by decide)

theorem boundg316 : Universal (edge g316) 14 :=
  by_window ([g316p2, g316p5] : List (Rule (edge g316))).get 14 0 7 (by decide) (by decide)

theorem boundg315 : Universal (edge g315) 14 :=
  combine_pieces g315 g316 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg316) (by exact @boundg12) (by decide) (by decide)

def g314p5 : Rule (edge g314) :=
  labelled_rule g314 g4 g315 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg4) (by exact @boundg315) (by decide) (by decide)

def g319 : Edges 9 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g320 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (5,6), (7,6)]

def g321 : Edges 7 := [(1,0), (2,1), (2,3), (2,4), (6,5)]

theorem boundg321 : Universal (edge g321) 7 :=
  LeafCertificates.relabel g321 PortPilot.g86 ([4, 0, 1, 2, 3, 6, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g320p5 : Rule (edge g320) :=
  labelled_rule g320 g4 g321 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg321) (by decide) (by decide)

def g322 : Edges 4 := [(1,0), (1,2), (3,2)]

theorem boundg322 : Universal (edge g322) 4 :=
  LeafCertificates.relabel g322 g123 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @boundg123) (by decide)

def g320p1 : Rule (edge g320) :=
  labelled_rule g320 g28 g322 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg28) (by exact @boundg322) (by decide) (by decide)

theorem boundg320 : Universal (edge g320) 11 :=
  by_window ([g320p5, g320p1] : List (Rule (edge g320))).get 11 0 4 (by decide) (by decide)

theorem boundg319 : Universal (edge g319) 11 :=
  combine_pieces g319 g320 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg320) (by exact @boundg2) (by decide) (by decide)

def g314p8 : Rule (edge g314) :=
  labelled_rule g314 g36 g319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg36) (by exact @boundg319) (by decide) (by decide)

theorem boundg314 : Universal (edge g314) 22 :=
  by_window ([g314p5, g314p8] : List (Rule (edge g314))).get 22 0 11 (by decide) (by decide)

def g298p1 : Rule (edge g298) :=
  labelled_rule g298 g28 g314 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 22 (by exact @boundg28) (by exact @boundg314) (by decide) (by decide)

theorem proofr58s0 : Universal (edge g298) 30 :=
  ScoreSeed.by_scores ([g298p0, g298p2, g298p1] : List (Rule (edge g298))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g298) (E:=edge g299) (by decide) middle10 (by decide))

theorem fixed58s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g35) 0 1 false) 30 :=
  SingleCatalog.placed _ g298 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr58s0) (by decide)

def cell58s0 : ShortWindow.Cell := ⟨58,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g34) 12 true (edge ForkSavingsGroup3.g35) 0
    ForkSavingsGroup3.site058Labels ForkSavingsGroup3.site058Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed58s0)⟩

def g323 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (6,8), (9,0), (10,9), (10,11), (12,0), (12,13), (14,12), (15,14), (16,14)]

def g324 : Edges 17 := [(0,1), (0,5), (0,9), (0,12), (1,2), (3,2), (4,2), (5,6), (7,6), (8,6), (9,10), (11,10), (12,14), (13,12), (14,15), (14,16)]

noncomputable def middle12grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g324) 30 8 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g324) middle12grade 30 8 16 {14}
    [(12,14,false,0), (0,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (13,12,false,0), (15,14,true,0), (16,14,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g324) (edge g2) middle12grade {14} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g325 : Edges 16 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7), (9,8), (9,10), (11,12), (13,11), (14,13), (15,13)]

def g326 : Edges 12 := [(1,0), (1,2), (1,3), (5,4), (5,6), (7,8), (9,7), (10,9), (11,9)]

def g327 : Edges 8 := [(1,0), (1,2), (3,4), (5,3), (6,5), (7,5)]

theorem boundg327 : Universal (edge g327) 9 :=
  combine_pieces g327 g159 g76 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 6 (by exact @boundg159) (by exact @boundg76) (by decide) (by decide)

theorem boundg326 : Universal (edge g326) 13 :=
  combine_pieces g326 g7 g327 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @boundg7) (by exact @boundg327) (by decide) (by decide)

theorem boundg325 : Universal (edge g325) 17 :=
  combine_pieces g325 g7 g326 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @boundg7) (by exact @boundg326) (by decide) (by decide)

def g323p0 : Rule (edge g323) :=
  labelled_rule g323 g325 g4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg325) (by exact @boundg4) (by decide) (by decide)

def g328 : Edges 16 := [(1,0), (4,0), (5,4), (5,6), (5,7), (8,0), (9,8), (9,10), (11,0), (11,12), (13,11), (14,13), (15,13)]

def g329 : Edges 14 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,0), (9,10), (11,9), (12,11), (13,11)]

def g330 : Edges 13 := [(1,0), (2,0), (5,0), (6,5), (6,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g331 : Edges 11 := [(1,0), (2,0), (3,0), (4,3), (4,5), (6,0), (6,7), (8,6), (9,8), (10,8)]

def g332 : Edges 7 := [(1,0), (2,0), (3,0), (4,3), (4,5)]

def g333 : Edges 6 := [(1,0), (2,0), (3,0), (4,3), (4,5)]

theorem boundg333 : Universal (edge g333) 8 :=
  LeafCertificates.relabel g333 g81 ([3, 4, 5, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg81) (by decide)

theorem boundg332 : Universal (edge g332) 8 :=
  combine_pieces g332 g333 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @boundg333) (by exact @boundg2) (by decide) (by decide)

def g331p6 : Rule (edge g331) :=
  labelled_rule g331 g36 g332 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @boundg36) (by exact @boundg332) (by decide) (by decide)

def g334 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (5,0), (5,6), (7,5), (8,7), (9,7)]

def g334p2 : Rule (edge g334) :=
  labelled_rule g334 g62 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @boundg62) (by exact @boundg190) (by decide) (by decide)

def g335 : Edges 9 := [(1,0), (2,0), (4,0), (4,5), (6,4), (7,6), (8,6)]

theorem boundg335 : Universal (edge g335) 11 :=
  combine_pieces g335 g312 g2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg312) (by exact @boundg2) (by decide) (by decide)

def g334p3 : Rule (edge g334) :=
  labelled_rule g334 g4 g335 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg4) (by exact @boundg335) (by decide) (by decide)

def g336 : Edges 6 := [(1,0), (2,0), (3,2), (3,4)]

theorem boundg336 : Universal (edge g336) 6 :=
  LeafCertificates.relabel g336 g132 ([0, 1, 2, 3, 5, 4]).get false (by decide) (by decide) (by exact @boundg132) (by decide)

def g334p5 : Rule (edge g334) :=
  labelled_rule g334 g36 g336 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @boundg36) (by exact @boundg336) (by decide) (by decide)

theorem boundg334 : Universal (edge g334) 13 :=
  by_window ([g334p2, g334p3, g334p5] : List (Rule (edge g334))).get 13 0 6 (by decide) (by decide)

def g331p1 : Rule (edge g331) :=
  labelled_rule g331 g4 g334 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg4) (by exact @boundg334) (by decide) (by decide)

def g331p3 : Rule (edge g331) :=
  labelled_rule g331 g62 g312 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 11 (by exact @boundg62) (by exact @boundg312) (by decide) (by decide)

theorem boundg331 : Universal (edge g331) 16 :=
  by_window ([g331p6, g331p1, g331p3] : List (Rule (edge g331))).get 16 0 8 (by decide) (by decide)

theorem boundg330 : Universal (edge g330) 16 :=
  combine_pieces g330 g331 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg331) (by exact @boundg9) (by decide) (by decide)

def g329p3 : Rule (edge g329) :=
  labelled_rule g329 g4 g330 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @boundg4) (by exact @boundg330) (by decide) (by decide)

def g337 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8)]

def g338 : Edges 9 := [(1,0), (2,0), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8)]

def g339 : Edges 8 := [(1,0), (2,0), (5,0), (6,5), (6,7)]

theorem boundg339 : Universal (edge g339) 8 :=
  combine_pieces g339 g333 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg333) (by exact @boundg9) (by decide) (by decide)

def g338p3 : Rule (edge g338) :=
  labelled_rule g338 g4 g339 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg4) (by exact @boundg339) (by decide) (by decide)

def g338p2 : Rule (edge g338) :=
  labelled_rule g338 g28 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @boundg28) (by exact @boundg61) (by decide) (by decide)

theorem boundg338 : Universal (edge g338) 12 :=
  by_window ([g338p3, g338p2] : List (Rule (edge g338))).get 12 0 5 (by decide) (by decide)

theorem boundg337 : Universal (edge g337) 12 :=
  combine_pieces g337 g338 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @boundg338) (by exact @boundg2) (by decide) (by decide)

def g329p9 : Rule (edge g329) :=
  labelled_rule g329 g36 g337 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @boundg36) (by exact @boundg337) (by decide) (by decide)

theorem boundg329 : Universal (edge g329) 24 :=
  by_window ([g329p3, g329p9] : List (Rule (edge g329))).get 24 0 12 (by decide) (by decide)

theorem boundg328 : Universal (edge g328) 24 :=
  combine_pieces g328 g329 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @boundg329) (by exact @boundg9) (by decide) (by decide)

def g323p2 : Rule (edge g323) :=
  labelled_rule g323 g4 g328 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @boundg4) (by exact @boundg328) (by decide) (by decide)

def g340 : Edges 13 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (10,8), (11,10), (12,10)]

def g341 : Edges 12 := [(1,0), (4,0), (5,4), (5,6), (7,0), (7,8), (9,7), (10,9), (11,9)]

theorem boundg341 : Universal (edge g341) 13 :=
  combine_pieces g341 g334 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg334) (by exact @boundg9) (by decide) (by decide)

def g340p2 : Rule (edge g340) :=
  labelled_rule g340 g4 g341 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg4) (by exact @boundg341) (by decide) (by decide)

def g342 : Edges 9 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g343 : Edges 8 := [(1,0), (2,1), (2,3), (2,4), (5,0), (6,5), (6,7)]

def g344 : Edges 7 := [(1,0), (4,0), (5,4), (5,6)]

theorem boundg344 : Universal (edge g344) 7 :=
  combine_pieces g344 g61 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg61) (by exact @boundg9) (by decide) (by decide)

def g343p2 : Rule (edge g343) :=
  labelled_rule g343 g4 g344 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg4) (by exact @boundg344) (by decide) (by decide)

def g343p1 : Rule (edge g343) :=
  labelled_rule g343 g28 g60 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @boundg28) (by exact @boundg60) (by decide) (by decide)

theorem boundg343 : Universal (edge g343) 11 :=
  by_window ([g343p2, g343p1] : List (Rule (edge g343))).get 11 0 4 (by decide) (by decide)

theorem boundg342 : Universal (edge g342) 11 :=
  combine_pieces g342 g343 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @boundg343) (by exact @boundg2) (by decide) (by decide)

def g340p8 : Rule (edge g340) :=
  labelled_rule g340 g36 g342 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @boundg36) (by exact @boundg342) (by decide) (by decide)

theorem boundg340 : Universal (edge g340) 22 :=
  by_window ([g340p2, g340p8] : List (Rule (edge g340))).get 22 0 11 (by decide) (by decide)

def g323p1 : Rule (edge g323) :=
  labelled_rule g323 g28 g340 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 22 (by exact @boundg28) (by exact @boundg340) (by decide) (by decide)

theorem proofr59s0 : Universal (edge g323) 30 :=
  ScoreSeed.by_scores ([g323p0, g323p2, g323p1] : List (Rule (edge g323))).get 30 13 21 (by decide) (PortOrder.turn_middle (D:=edge g323) (E:=edge g324) (by decide) middle12 (by decide))

theorem fixed59s0 : Universal (ForkSavings.Tree (edge ForkSavingsGroup3.g42) 0 1 false) 30 :=
  SingleCatalog.placed _ g323 (Sum.elim (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13]).get) ([14, 15, 16]).get) false
    (by decide) (by decide) (by exact @proofr59s0) (by decide)

def cell59s0 : ShortWindow.Cell := ⟨59,1,false,fun q =>
  ForkSavings.catalogue_map (edge ForkSavingsGroup3.g41) 12 true (edge ForkSavingsGroup3.g42) 0
    ForkSavingsGroup3.site059Labels ForkSavingsGroup3.site059Leaves (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q false 1 30
    (by exact @fixed59s0)⟩

def cells : List ShortWindow.Cell := [cell40s0, cell40s1, cell41s0, cell41s1, cell42s0, cell42s1, cell43s0, cell43s1, cell44s0, cell45s0, cell46s0, cell49s0, cell50s0, cell50s1, cell51s1, cell51s0, cell52s0, cell52s1, cell53s1, cell53s0, cell58s0, cell59s0]

end SumnerLocal.ThreeArmBounds.Pivot.ShortT1Group2
