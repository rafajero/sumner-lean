import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners09
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g1 : Edges 15 := [(0,2), (0,3), (0,4), (1,0), (6,5), (7,5), (8,5), (9,5), (11,10), (12,10), (13,10), (14,10)]

def g2 : Edges 0 := []

def g3 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g4 : Edges 10 := [(0,2), (0,3), (0,4), (1,0), (6,5), (7,5), (8,5), (9,5)]

theorem boundg3 : Universal (edge g3) 8 :=
  LeafCertificates.relabel g3 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  LeafCertificates.relabel g4 PortBatch.g878 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg878) (by decide)

theorem boundg1 : Universal (edge g1) 17 :=
  combine_pieces g1 g3 g4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g5 : Edges 1 := []

def g6 : Edges 14 := [(4,0), (5,4), (6,4), (7,4), (8,4), (9,0), (10,9), (11,9), (12,9), (13,9)]

theorem boundg5 : Universal (edge g5) 1 :=
  LeafCertificates.relabel g5 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

def g7 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g8 : Edges 3 := []

def g9 : Edges 4 := []

def g10 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg10 : Universal (edge g10) 9 :=
  LeafCertificates.relabel g10 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

def g7p1 : Rule (edge g7) :=
  labelled_rule g7 g9 g10 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 9 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g11 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g12 : Edges 5 := [(1,0), (2,1), (3,1), (4,1)]

theorem boundg12 : Universal (edge g12) 7 :=
  LeafCertificates.relabel g12 PortPilot.g3 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

def g11p5 : Rule (edge g11) :=
  labelled_rule g11 g9 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg9) (by exact @boundg12) (by decide) (by decide)

def g13 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4)]

theorem boundg13 : Universal (edge g13) 13 :=
  LeafCertificates.relabel g13 PortBatch.g890 ([1, 0, 7, 8, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg890) (by decide)

def g11p2 : Rule (edge g11) :=
  labelled_rule g11 g2 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg2) (by exact @boundg13) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 3 :=
  LeafCertificates.relabel g8 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g11p1 : Rule (edge g11) :=
  labelled_rule g11 g8 g10 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 9 (by exact @boundg8) (by exact @boundg10) (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 16 :=
  by_window ([g11p5, g11p2, g11p1] : List (Rule (edge g11))).get 16 0 7 (by decide) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g2 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg2) (by exact @boundg11) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 20 :=
  by_window ([g7p1, g7p2] : List (Rule (edge g7))).get 20 0 9 (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 20 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 3 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g5 g6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 20 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g14 : Edges 11 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g14) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g14) middle0grade 17 5 8 {1}
    [(0,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (6,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g14) (edge g5) middle0grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g15 : Edges 9 := [(4,0), (5,4), (6,4), (7,4), (8,4)]

theorem boundg15 : Universal (edge g15) 9 :=
  combine_pieces g15 g10 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg10) (by exact @boundg8) (by decide) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g5 g15 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg5) (by exact @boundg15) (by decide) (by decide)

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g4 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

def g16 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g16p1 : Rule (edge g16) :=
  labelled_rule g16 g2 g15 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg2) (by exact @boundg15) (by decide) (by decide)

def g17 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 g3 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

def g16p5 : Rule (edge g16) :=
  labelled_rule g16 g9 g17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg9) (by exact @boundg17) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 16 :=
  by_window ([g16p1, g16p5] : List (Rule (edge g16))).get 16 0 8 (by decide) (by decide)

def g14p2 : Rule (edge g14) :=
  labelled_rule g14 g2 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg2) (by exact @boundg16) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 17 :=
  ScoreSeed.by_scores ([g14p1, g14p0, g14p2] : List (Rule (edge g14))).get 17 5 8 (by decide) middle0

def g0p6 : Rule (edge g0) :=
  labelled_rule g0 g9 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 17 (by exact @boundg9) (by exact @boundg14) (by decide) (by decide)

def g18 : Edges 15 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,5), (10,0), (11,10), (12,10), (13,10), (14,10)]

def g19 : Edges 15 := [(0,1), (0,5), (0,10), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (5,9), (10,11), (10,12), (10,13), (10,14)]

noncomputable def middle1grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g19) 26 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g19) middle1grade 26 10 15 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (10,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (11,10,true,0), (12,10,true,0), (13,10,true,0), (14,10,true,0), (7,5,true,0), (8,5,true,0), (9,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g19) (edge g5) middle1grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 14 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,4), (10,9), (11,9), (12,9), (13,9)]

def g21 : Edges 9 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,4)]

def g22 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg22 : Universal (edge g22) 6 :=
  LeafCertificates.relabel g22 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg21 : Universal (edge g21) 11 :=
  combine_pieces g21 g3 g22 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 16 :=
  combine_pieces g20 g3 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 11 (by exact @boundg3) (by exact @boundg21) (by decide) (by decide)

def g18p0 : Rule (edge g18) :=
  labelled_rule g18 g20 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg20) (by exact @boundg2) (by decide) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g2 g6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg2) (by exact @boundg6) (by decide) (by decide)

def g18p5 : Rule (edge g18) :=
  labelled_rule g18 g9 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 16 (by exact @boundg9) (by exact @boundg16) (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 26 :=
  ScoreSeed.by_scores ([g18p0, g18p1, g18p5] : List (Rule (edge g18))).get 26 10 15 (by decide) (PortOrder.turn_middle (D:=edge g18) (E:=edge g19) (by decide) middle1 (by decide))

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g2 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 26 (by exact @boundg2) (by exact @boundg18) (by decide) (by decide)

def g23 : Edges 10 := [(1,0), (2,0), (3,0), (4,0), (6,5), (7,5), (8,5), (9,5)]

theorem boundg23 : Universal (edge g23) 13 :=
  combine_pieces g23 g3 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg3) (by exact @boundg3) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 3 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 1 3 10 0) (PortOrder.four 1 3 13 0) (PortOrder.four 11 14 13 0)
    (PortOrder.forests g5 g8 g23 g2) (PortOrder.four_bounds g5 g8 g23 g2 (by exact @boundg5) (by exact @boundg8) (by exact @boundg23) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g5 g8 g23 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 3 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 1 3 10 0) (PortOrder.four 1 3 13 0) (PortOrder.four 14 13 13 0)
    (PortOrder.forests g5 g8 g23 g2) (PortOrder.four_bounds g5 g8 g23 g2 (by exact @boundg5) (by exact @boundg8) (by exact @boundg23) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g5 g8 g23 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed9r0t0e0 : Universal (edge g0) 29 :=
  PortOrder.by_crossing ([g0p0, g0p1, g0p6, g0p2] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 29 14 (by decide) (by decide) (by decide)

theorem corner9r0t0e0 : Universal (PendantPivot.Growth (edge g0) 1 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed9r0t0e0)

def g24 : Edges 17 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,0), (12,11), (13,11), (14,11), (15,11), (16,1)]

def g25 : Edges 16 := [(0,2), (0,3), (0,4), (1,0), (6,5), (7,5), (8,5), (9,5), (11,10), (12,10), (13,10), (14,10), (15,0)]

def g26 : Edges 6 := [(0,2), (0,3), (0,4), (1,0), (5,0)]

theorem boundg26 : Universal (edge g26) 9 :=
  LeafCertificates.relabel g26 PortBatch.g379 ([1, 4, 0, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg25 : Universal (edge g25) 19 :=
  combine_pieces g25 g26 g23 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5]).get
    9 13 (by exact @boundg26) (by exact @boundg23) (by decide) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g25 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg25) (by exact @boundg2) (by decide) (by decide)

def g27 : Edges 2 := []

theorem boundg27 : Universal (edge g27) 2 :=
  LeafCertificates.relabel g27 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g27 g6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 1]).get
    2 20 (by exact @boundg27) (by exact @boundg6) (by decide) (by decide)

def g28 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,5), (10,0), (11,10), (12,10), (13,10), (14,10), (15,1)]

noncomputable def middle2grade : Fin 16 → ℕ := ([0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g28) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge g28) middle2grade 28 11 16 {1}
    [(0,1,true,0), (2,1,true,0), (5,0,false,0), (10,0,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,5,false,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,10,false,0), (3,1,true,0), (4,1,true,0), (15,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g28) (edge g5) middle2grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g29 : Edges 15 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,4), (10,9), (11,9), (12,9), (13,9), (14,0)]

theorem boundg29 : Universal (edge g29) 17 :=
  LeafCertificates.relabel g29 g1 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 1]).get false (by decide) (by decide) (by exact @boundg1) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g29 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @boundg29) (by exact @boundg2) (by decide) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g5 g6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 20 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g30 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,5), (10,1)]

theorem boundg30 : Universal (edge g30) 17 :=
  LeafCertificates.relabel g30 g14 ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 2]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

def g28p5 : Rule (edge g28) :=
  labelled_rule g28 g9 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 17 (by exact @boundg9) (by exact @boundg30) (by decide) (by decide)

def g31 : Edges 15 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,0), (10,9), (11,9), (12,9), (13,9), (14,1)]

def g32 : Edges 15 := [(0,1), (0,5), (0,9), (1,14), (2,1), (3,1), (4,1), (5,6), (5,7), (5,8), (9,10), (9,11), (9,12), (9,13)]

noncomputable def middle3grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g32) 25 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g32) middle3grade 25 10 15 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (12,9,true,0), (13,9,true,0), (14,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g32) (edge g5) middle3grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g33 : Edges 14 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (9,8), (10,8), (11,8), (12,8), (13,0)]

def g34 : Edges 9 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,4), (8,0)]

def g35 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

def g36 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg35 : Universal (edge g35) 7 :=
  LeafCertificates.relabel g35 g12 ([1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg36 : Universal (edge g36) 6 :=
  LeafCertificates.relabel g36 g22 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg22) (by decide)

theorem boundg34 : Universal (edge g34) 11 :=
  combine_pieces g34 g35 g36 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4]).get
    7 6 (by exact @boundg35) (by exact @boundg36) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 16 :=
  combine_pieces g33 g3 g34 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 8]).get
    8 11 (by exact @boundg3) (by exact @boundg34) (by decide) (by decide)

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g33 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg33) (by exact @boundg2) (by decide) (by decide)

def g37 : Edges 13 := [(4,0), (5,4), (6,4), (7,4), (8,0), (9,8), (10,8), (11,8), (12,8)]

theorem boundg37 : Universal (edge g37) 16 :=
  combine_pieces g37 g11 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 3 (by exact @boundg11) (by exact @boundg8) (by decide) (by decide)

def g31p1 : Rule (edge g31) :=
  labelled_rule g31 g5 g37 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0]).get
    1 16 (by exact @boundg5) (by exact @boundg37) (by decide) (by decide)

def g38 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,0), (9,8), (10,8), (11,8), (12,8), (13,1)]

def g39 : Edges 14 := [(0,1), (0,5), (0,8), (1,13), (2,1), (3,1), (4,1), (5,6), (5,7), (8,9), (8,10), (8,11), (8,12)]

noncomputable def middle4grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g39) 22 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g39) middle4grade 22 9 13 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,true,0), (7,5,true,0), (11,8,true,0), (12,8,true,0), (13,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g39) (edge g5) middle4grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g40 : Edges 13 := [(0,1), (0,2), (0,3), (5,4), (6,4), (8,7), (9,7), (10,7), (11,7), (12,0)]

def g41 : Edges 8 := [(0,1), (0,2), (0,3), (5,4), (6,4), (7,0)]

theorem boundg41 : Universal (edge g41) 9 :=
  LeafCertificates.relabel g41 PortBatch.g320 ([1, 2, 3, 4, 0, 6, 7, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg320) (by decide)

theorem boundg40 : Universal (edge g40) 14 :=
  combine_pieces g40 g3 g41 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7]).get
    8 9 (by exact @boundg3) (by exact @boundg41) (by decide) (by decide)

def g38p0 : Rule (edge g38) :=
  labelled_rule g38 g40 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg40) (by exact @boundg2) (by decide) (by decide)

def g42 : Edges 12 := [(4,0), (5,4), (6,4), (7,0), (8,7), (9,7), (10,7), (11,7)]

theorem boundg42 : Universal (edge g42) 13 :=
  combine_pieces g42 g13 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @boundg13) (by exact @boundg8) (by decide) (by decide)

def g38p1 : Rule (edge g38) :=
  labelled_rule g38 g5 g42 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 13 (by exact @boundg5) (by exact @boundg42) (by decide) (by decide)

def g43 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,0), (8,7), (9,7), (10,7), (11,7), (12,1)]

def g44 : Edges 13 := [(0,1), (0,5), (0,7), (1,12), (2,1), (3,1), (4,1), (5,6), (7,8), (7,9), (7,10), (7,11)]

noncomputable def middle5grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g44) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g44) middle5grade 20 9 11 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (1,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (5,0,true,0), (6,5,true,0), (11,7,true,0), (12,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g44) (edge g5) middle5grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g45 : Edges 12 := [(0,1), (0,2), (0,3), (5,4), (7,6), (8,6), (9,6), (10,6), (11,0)]

def g46 : Edges 7 := [(0,1), (0,2), (0,3), (5,4), (6,0)]

theorem boundg46 : Universal (edge g46) 7 :=
  LeafCertificates.relabel g46 PortPilot.g9 ([1, 2, 3, 4, 0, 6, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

theorem boundg45 : Universal (edge g45) 12 :=
  combine_pieces g45 g3 g46 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6]).get
    8 7 (by exact @boundg3) (by exact @boundg46) (by decide) (by decide)

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g45 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g47 : Edges 11 := [(4,0), (5,4), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g48 : Edges 8 := [(1,0), (2,1), (3,0), (4,3), (5,3), (6,3), (7,3)]

def g49 : Edges 3 := [(1,0), (2,1)]

theorem boundg49 : Universal (edge g49) 3 :=
  LeafCertificates.relabel g49 PortPilot.g22 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

def g48p3 : Rule (edge g48) :=
  labelled_rule g48 g9 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg9) (by exact @boundg49) (by decide) (by decide)

def g50 : Edges 7 := [(1,0), (3,2), (4,2), (5,2), (6,2)]

theorem boundg50 : Universal (edge g50) 8 :=
  LeafCertificates.relabel g50 PortBatch.g130 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

def g48p0 : Rule (edge g48) :=
  labelled_rule g48 g50 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg50) (by exact @boundg2) (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 11 :=
  by_window ([g48p3, g48p0] : List (Rule (edge g48))).get 11 4 0 (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 11 :=
  combine_pieces g47 g48 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @boundg48) (by exact @boundg8) (by decide) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g5 g47 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg5) (by exact @boundg47) (by decide) (by decide)

def g51 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1)]

def g52 : Edges 12 := [(0,1), (0,5), (0,6), (1,11), (2,1), (3,1), (4,1), (6,7), (6,8), (6,9), (6,10)]

noncomputable def middle6grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g52) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g52) middle6grade 18 8 11 {6}
    [(0,6,false,0), (7,6,true,0), (1,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (8,6,true,0), (5,0,true,0), (9,6,true,0), (10,6,true,0), (11,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g52) (edge g5) middle6grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g53 : Edges 10 := [(4,0), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g54 : Edges 7 := [(1,0), (2,0), (3,2), (4,2), (5,2), (6,2)]

def g55 : Edges 2 := [(1,0)]

theorem boundg55 : Universal (edge g55) 2 :=
  LeafCertificates.relabel g55 PortPilot.g5 ([1, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg5) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g9 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg9) (by exact @boundg55) (by decide) (by decide)

def g56 : Edges 6 := [(2,1), (3,1), (4,1), (5,1)]

theorem boundg56 : Universal (edge g56) 8 :=
  LeafCertificates.relabel g56 PortBatch.g618 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

def g54p0 : Rule (edge g54) :=
  labelled_rule g54 g56 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg56) (by exact @boundg2) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  by_window ([g54p2, g54p0] : List (Rule (edge g54))).get 10 4 0 (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 10 :=
  combine_pieces g53 g54 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @boundg54) (by exact @boundg8) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g5 g53 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg5) (by exact @boundg53) (by decide) (by decide)

def g57 : Edges 11 := [(0,1), (0,2), (0,3), (6,5), (7,5), (8,5), (9,5), (10,0)]

def g58 : Edges 6 := [(0,1), (0,2), (0,3), (5,0)]

theorem boundg58 : Universal (edge g58) 7 :=
  LeafCertificates.relabel g58 PortBatch.g373 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

theorem boundg57 : Universal (edge g57) 12 :=
  combine_pieces g57 g3 g58 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    8 7 (by exact @boundg3) (by exact @boundg58) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g57 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg57) (by exact @boundg2) (by decide) (by decide)

def g51p5 : Rule (edge g51) :=
  labelled_rule g51 g2 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg2) (by exact @boundg30) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 18 :=
  ScoreSeed.by_scores ([g51p1, g51p0, g51p5] : List (Rule (edge g51))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge g51) (E:=edge g52) (by decide) middle6 (by decide))

def g43p6 : Rule (edge g43) :=
  labelled_rule g43 g2 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg2) (by exact @boundg51) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 20 :=
  ScoreSeed.by_scores ([g43p0, g43p1, g43p6] : List (Rule (edge g43))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge g43) (E:=edge g44) (by decide) middle5 (by decide))

def g38p6 : Rule (edge g38) :=
  labelled_rule g38 g2 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg2) (by exact @boundg43) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 22 :=
  ScoreSeed.by_scores ([g38p0, g38p1, g38p6] : List (Rule (edge g38))).get 22 8 12 (by decide) (PortOrder.turn_middle (D:=edge g38) (E:=edge g39) (by decide) middle4 (by decide))

def g31p6 : Rule (edge g31) :=
  labelled_rule g31 g2 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg2) (by exact @boundg38) (by decide) (by decide)

def g59 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,1)]

noncomputable def middle7grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g59) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) middle7grade 15 4 7 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (9,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g5) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g60 : Edges 8 := [(4,0), (5,4), (6,4), (7,4)]

theorem boundg60 : Universal (edge g60) 8 :=
  combine_pieces g60 g12 g8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 3 (by exact @boundg12) (by exact @boundg8) (by decide) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g5 g60 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg5) (by exact @boundg60) (by decide) (by decide)

def g59p0 : Rule (edge g59) :=
  labelled_rule g59 g34 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg34) (by exact @boundg2) (by decide) (by decide)

def g61 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,1)]

theorem boundg61 : Universal (edge g61) 13 :=
  LeafCertificates.relabel g61 PortBatch.g318 ([1, 2, 3, 4, 5, 0, 7, 8, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg318) (by decide)

def g59p6 : Rule (edge g59) :=
  labelled_rule g59 g2 g61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg2) (by exact @boundg61) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 15 :=
  ScoreSeed.by_scores ([g59p1, g59p0, g59p6] : List (Rule (edge g59))).get 15 4 7 (by decide) middle7

def g31p9 : Rule (edge g31) :=
  labelled_rule g31 g9 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9)]).get
    4 15 (by exact @boundg9) (by exact @boundg59) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 25 :=
  ScoreSeed.by_scores ([g31p0, g31p1, g31p6, g31p9] : List (Rule (edge g31))).get 25 9 14 (by decide) (PortOrder.turn_middle (D:=edge g31) (E:=edge g32) (by decide) middle3 (by decide))

def g28p6 : Rule (edge g28) :=
  labelled_rule g28 g2 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg2) (by exact @boundg31) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 28 :=
  ScoreSeed.by_scores ([g28p0, g28p1, g28p5, g28p6] : List (Rule (edge g28))).get 28 11 16 (by decide) middle2

def g24p2 : Rule (edge g24) :=
  labelled_rule g24 g2 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @boundg2) (by exact @boundg28) (by decide) (by decide)

def g62 : Edges 12 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,1)]

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g27 g15 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 1]).get
    2 9 (by exact @boundg27) (by exact @boundg15) (by decide) (by decide)

def g62p2 : Rule (edge g62) :=
  labelled_rule g62 g2 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg2) (by exact @boundg30) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 19 :=
  by_window ([g62p1, g62p2] : List (Rule (edge g62))).get 19 0 9 (by decide) (by decide)

def g24p6 : Rule (edge g24) :=
  labelled_rule g24 g9 g62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 19 (by exact @boundg9) (by exact @boundg62) (by decide) (by decide)

noncomputable def a2roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 3 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 2 3 10 0) (PortOrder.four 2 3 13 0) (PortOrder.four 12 15 13 0)
    (PortOrder.forests g27 g8 g23 g2) (PortOrder.four_bounds g27 g8 g23 g2 (by exact @boundg27) (by exact @boundg8) (by exact @boundg23) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g27 g8 g23 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 3 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 2 3 10 0) (PortOrder.four 2 3 13 0) (PortOrder.four 15 13 13 0)
    (PortOrder.forests g27 g8 g23 g2) (PortOrder.four_bounds g27 g8 g23 g2 (by exact @boundg27) (by exact @boundg8) (by exact @boundg23) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g27 g8 g23 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed9r1t0e0 : Universal (edge g24) 31 :=
  PortOrder.by_crossing ([g24p0, g24p1, g24p2, g24p6] : List (Rule (edge g24))).get ([a2, a3] : List (PortOrder.Rule (edge g24))).get 31 15 (by decide) (by decide) (by decide)

theorem corner9r1t0e0 : Universal (PendantPivot.Growth (edge g0) 1 true 1 0) 31 :=
  ForestBudget.transport (E:=edge g24) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed9r1t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners09
