import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners21
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g1 : Edges 0 := []

def g2 : Edges 15 := [(1,0), (1,2), (1,3), (4,1), (5,1), (10,0), (10,11), (10,12), (10,13), (10,14)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g3 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10)]

def g4 : Edges 4 := []

def g5 : Edges 1 := []

theorem boundg5 : Universal (edge g5) 1 :=
  LeafCertificates.relabel g5 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g3) 17 5 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g3) middle0grade 17 5 9 {6}
    [(0,6,true,0), (7,6,true,0), (1,0,false,0), (2,1,true,0), (3,1,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (4,1,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g3) (edge g5) middle0grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g6 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

def g7 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

theorem boundg7 : Universal (edge g7) 9 :=
  LeafCertificates.relabel g7 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg4 : Universal (edge g4) 4 :=
  LeafCertificates.relabel g4 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg6 : Universal (edge g6) 10 :=
  combine_pieces g6 g7 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg7) (by exact @boundg4) (by decide) (by decide)

def g3p6 : Rule (edge g3) :=
  labelled_rule g3 g1 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg6) (by decide) (by decide)

def g8 : Edges 10 := [(0,1), (0,2), (3,0), (4,0), (5,6), (5,7), (5,8), (5,9)]

def g9 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g10 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg9 : Universal (edge g9) 8 :=
  LeafCertificates.relabel g9 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg10 : Universal (edge g10) 7 :=
  LeafCertificates.relabel g10 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg8 : Universal (edge g8) 12 :=
  combine_pieces g8 g9 g10 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg9) (by exact @boundg10) (by decide) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g8 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg8) (by exact @boundg1) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 17 :=
  ScoreSeed.by_scores ([g3p6, g3p0] : List (Rule (edge g3))).get 17 5 9 (by decide) middle0

theorem boundg2 : Universal (edge g2) 17 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 4 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p6 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g11 : Edges 2 := []

def g12 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,6), (5,7), (5,8), (5,9)]

theorem boundg11 : Universal (edge g11) 2 :=
  LeafCertificates.relabel g11 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg12 : Universal (edge g12) 13 :=
  combine_pieces g12 g9 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg9) (by exact @boundg9) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 2 10 0) (PortOrder.four 2 2 13 0) (PortOrder.four 12 14 13 0)
    (PortOrder.forests g11 g11 g12 g1) (PortOrder.four_bounds g11 g11 g12 g1 (by exact @boundg11) (by exact @boundg11) (by exact @boundg12) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g11 g11 g12 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 2 10 0) (PortOrder.four 2 2 13 0) (PortOrder.four 14 12 13 0)
    (PortOrder.forests g11 g11 g12 g1) (PortOrder.four_bounds g11 g11 g12 g1 (by exact @boundg11) (by exact @boundg11) (by exact @boundg12) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g11 g11 g12 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed21r0t0e0 : Universal (edge g0) 29 :=
  PortOrder.by_crossing ([g0p6] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 29 14 (by decide) (by decide) (by decide)

theorem corner21r0t0e0 : Universal (PendantPivot.Growth (edge g0) 1 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed21r0t0e0)

def g13 : Edges 17 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (11,0), (11,12), (11,13), (11,14), (11,15), (16,1)]

def g14 : Edges 16 := [(1,0), (1,2), (1,3), (4,1), (5,1), (10,0), (10,11), (10,12), (10,13), (10,14), (15,1)]

def g15 : Edges 12 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (11,1)]

noncomputable def middle1grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g15) 18 4 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g15) middle1grade 18 4 9 {6}
    [(0,6,true,0), (1,0,false,0), (2,1,true,0), (3,1,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (4,1,false,0), (5,1,false,0), (11,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g15) (edge g5) middle1grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g16 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (10,1)]

def g17 : Edges 7 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1)]

def g18 : Edges 3 := []

theorem boundg18 : Universal (edge g18) 3 :=
  LeafCertificates.relabel g18 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g18 g18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    3 3 (by exact @boundg18) (by exact @boundg18) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 11 :=
  by_window ([g17p1] : List (Rule (edge g17))).get 11 3 3 (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 11 :=
  combine_pieces g16 g17 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    11 4 (by exact @boundg17) (by exact @boundg4) (by decide) (by decide)

def g15p6 : Rule (edge g15) :=
  labelled_rule g15 g1 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg16) (by decide) (by decide)

def g19 : Edges 11 := [(0,1), (0,2), (3,0), (4,0), (5,6), (5,7), (5,8), (5,9), (10,0)]

def g20 : Edges 6 := [(0,1), (0,2), (3,0), (4,0), (5,0)]

theorem boundg20 : Universal (edge g20) 9 :=
  LeafCertificates.relabel g20 g7 ([1, 4, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg19 : Universal (edge g19) 14 :=
  combine_pieces g19 g20 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    9 8 (by exact @boundg20) (by exact @boundg9) (by decide) (by decide)

def g15p0 : Rule (edge g15) :=
  labelled_rule g15 g19 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg19) (by exact @boundg1) (by decide) (by decide)

def g21 : Edges 8 := [(3,0), (3,4), (3,5), (3,6), (3,7)]

def g22 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (1,5)]

def g23 : Edges 5 := []

theorem boundg23 : Universal (edge g23) 5 :=
  linear g23 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g1 g23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg23) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 10 :=
  by_window ([g22p1] : List (Rule (edge g22))).get 10 0 5 (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 10 :=
  combine_pieces g21 g22 g11 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 2 (by exact @boundg22) (by exact @boundg11) (by decide) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g18 g21 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 2]).get
    3 10 (by exact @boundg18) (by exact @boundg21) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 18 :=
  ScoreSeed.by_scores ([g15p6, g15p0, g15p1] : List (Rule (edge g15))).get 18 4 9 (by decide) middle1

theorem boundg14 : Universal (edge g14) 18 :=
  combine_pieces g14 g15 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @boundg15) (by exact @boundg4) (by decide) (by decide)

def g13p6 : Rule (edge g13) :=
  labelled_rule g13 g1 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg14) (by decide) (by decide)

noncomputable def a2roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 3 2 10 0) (PortOrder.four 3 2 13 0) (PortOrder.four 13 15 13 0)
    (PortOrder.forests g18 g11 g12 g1) (PortOrder.four_bounds g18 g11 g12 g1 (by exact @boundg18) (by exact @boundg11) (by exact @boundg12) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g11 g12 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 3 2 10 0) (PortOrder.four 3 2 13 0) (PortOrder.four 15 12 13 0)
    (PortOrder.forests g18 g11 g12 g1) (PortOrder.four_bounds g18 g11 g12 g1 (by exact @boundg18) (by exact @boundg11) (by exact @boundg12) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g18 g11 g12 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed21r1t0e0 : Universal (edge g13) 31 :=
  PortOrder.by_crossing ([g13p6] : List (Rule (edge g13))).get ([a2, a3] : List (PortOrder.Rule (edge g13))).get 31 15 (by decide) (by decide) (by decide)

theorem corner21r1t0e0 : Universal (PendantPivot.Growth (edge g0) 1 true 1 0) 31 :=
  ForestBudget.transport (E:=edge g13) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed21r1t0e0)

def g24 : Edges 18 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (11,0), (11,12), (11,13), (11,14), (11,15), (16,1), (17,1)]

def g25 : Edges 17 := [(1,0), (1,2), (1,3), (4,1), (5,1), (10,0), (10,11), (10,12), (10,13), (10,14), (15,1), (16,1)]

def g26 : Edges 13 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (11,1), (12,1)]

noncomputable def middle2grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g26) 19 4 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g26) middle2grade 19 4 9 {6}
    [(0,6,true,0), (1,0,false,0), (2,1,true,0), (3,1,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (4,1,false,0), (5,1,false,0), (11,1,false,0), (12,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g26) (edge g5) middle2grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g27 : Edges 12 := [(1,0), (1,2), (1,3), (4,1), (5,1), (10,1), (11,1)]

def g28 : Edges 8 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,1), (7,1)]

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g4 g18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg4) (by exact @boundg18) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 13 :=
  by_window ([g28p1] : List (Rule (edge g28))).get 13 4 3 (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 13 :=
  combine_pieces g27 g28 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7]).get
    13 4 (by exact @boundg28) (by exact @boundg4) (by decide) (by decide)

def g26p6 : Rule (edge g26) :=
  labelled_rule g26 g1 g27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg1) (by exact @boundg27) (by decide) (by decide)

def g29 : Edges 12 := [(0,1), (0,2), (3,0), (4,0), (5,6), (5,7), (5,8), (5,9), (10,0), (11,0)]

def g30 : Edges 7 := [(0,1), (0,2), (3,0), (4,0), (5,0), (6,0)]

def g30p0 : Rule (edge g30) :=
  labelled_rule g30 g4 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 11 :=
  by_window ([g30p0] : List (Rule (edge g30))).get 11 4 2 (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 15 :=
  combine_pieces g29 g30 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 8 (by exact @boundg30) (by exact @boundg9) (by decide) (by decide)

def g26p0 : Rule (edge g26) :=
  labelled_rule g26 g29 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @boundg29) (by exact @boundg1) (by decide) (by decide)

def g26p1 : Rule (edge g26) :=
  labelled_rule g26 g4 g21 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 2, .inl 3]).get
    4 10 (by exact @boundg4) (by exact @boundg21) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 19 :=
  ScoreSeed.by_scores ([g26p6, g26p0, g26p1] : List (Rule (edge g26))).get 19 4 9 (by decide) middle2

theorem boundg25 : Universal (edge g25) 19 :=
  combine_pieces g25 g26 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 4 (by exact @boundg26) (by exact @boundg4) (by decide) (by decide)

def g24p6 : Rule (edge g24) :=
  labelled_rule g24 g1 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg1) (by exact @boundg25) (by decide) (by decide)

noncomputable def a4roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 4 2 10 0) (PortOrder.four 4 2 13 0) (PortOrder.four 14 16 13 0)
    (PortOrder.forests g4 g11 g12 g1) (PortOrder.four_bounds g4 g11 g12 g1 (by exact @boundg4) (by exact @boundg11) (by exact @boundg12) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g11 g12 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g24) :=
  PortOrder.labelled g24 (PortOrder.four 4 2 10 0) (PortOrder.four 4 2 13 0) (PortOrder.four 16 2 15 0)
    (PortOrder.forests g4 g11 g12 g1) (PortOrder.four_bounds g4 g11 g12 g1 (by exact @boundg4) (by exact @boundg11) (by exact @boundg12) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g24.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g11 g12 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed21r2t0e0 : Universal (edge g24) 33 :=
  PortOrder.by_crossing ([g24p6] : List (Rule (edge g24))).get ([a4, a5] : List (PortOrder.Rule (edge g24))).get 33 16 (by decide) (by decide) (by decide)

theorem corner21r2t0e0 : Universal (PendantPivot.Growth (edge g0) 1 true 2 0) 33 :=
  ForestBudget.transport (E:=edge g24) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get),by decide⟩ (by decide) (by exact @fixed21r2t0e0)

def g31 : Edges 17 := [(1,0), (1,2), (1,3), (1,16), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g32 : Edges 16 := [(1,0), (1,2), (1,3), (1,15), (4,1), (5,1), (10,0), (10,11), (10,12), (10,13), (10,14)]

def g33 : Edges 12 := [(1,0), (1,2), (1,3), (1,11), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10)]

noncomputable def middle3grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g33) 19 5 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g33) middle3grade 19 5 9 {6}
    [(0,6,true,0), (1,0,false,0), (2,1,true,0), (3,1,true,0), (11,1,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (4,1,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g33) (edge g5) middle3grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g34 : Edges 11 := [(1,0), (1,2), (1,3), (1,10), (4,1), (5,1)]

def g35 : Edges 7 := [(1,0), (1,2), (1,3), (1,6), (4,1), (5,1)]

theorem boundg35 : Universal (edge g35) 11 :=
  LeafCertificates.relabel g35 g30 ([3, 0, 4, 5, 1, 2, 6]).get true (by decide) (by decide) (by exact @boundg30) (by decide)

theorem boundg34 : Universal (edge g34) 11 :=
  combine_pieces g34 g35 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    11 4 (by exact @boundg35) (by exact @boundg4) (by decide) (by decide)

def g33p6 : Rule (edge g33) :=
  labelled_rule g33 g1 g34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg34) (by decide) (by decide)

def g36 : Edges 11 := [(0,1), (0,2), (0,10), (3,0), (4,0), (5,6), (5,7), (5,8), (5,9)]

def g37 : Edges 6 := [(0,1), (0,2), (0,5), (3,0), (4,0)]

theorem boundg37 : Universal (edge g37) 9 :=
  LeafCertificates.relabel g37 g20 ([0, 3, 4, 1, 2, 5]).get true (by decide) (by decide) (by exact @boundg20) (by decide)

theorem boundg36 : Universal (edge g36) 14 :=
  combine_pieces g36 g37 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    9 8 (by exact @boundg37) (by exact @boundg9) (by decide) (by decide)

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g36 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg36) (by exact @boundg1) (by decide) (by decide)

def g38 : Edges 9 := [(3,0), (3,4), (3,5), (3,6), (3,7)]

theorem boundg38 : Universal (edge g38) 10 :=
  combine_pieces g38 g22 g18 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    10 3 (by exact @boundg22) (by exact @boundg18) (by decide) (by decide)

def g33p1 : Rule (edge g33) :=
  labelled_rule g33 g11 g38 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 10 (by exact @boundg11) (by exact @boundg38) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 19 :=
  ScoreSeed.by_scores ([g33p6, g33p0, g33p1] : List (Rule (edge g33))).get 19 5 9 (by decide) middle3

theorem boundg32 : Universal (edge g32) 19 :=
  combine_pieces g32 g33 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 4 (by exact @boundg33) (by exact @boundg4) (by decide) (by decide)

def g31p6 : Rule (edge g31) :=
  labelled_rule g31 g1 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg1) (by exact @boundg32) (by decide) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 3 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 2 3 10 0) (PortOrder.four 2 3 13 0) (PortOrder.four 12 15 13 0)
    (PortOrder.forests g11 g18 g12 g1) (PortOrder.four_bounds g11 g18 g12 g1 (by exact @boundg11) (by exact @boundg18) (by exact @boundg12) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g11 g18 g12 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a7roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 3 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 2 3 10 0) (PortOrder.four 2 3 13 0) (PortOrder.four 15 13 13 0)
    (PortOrder.forests g11 g18 g12 g1) (PortOrder.four_bounds g11 g18 g12 g1 (by exact @boundg11) (by exact @boundg18) (by exact @boundg12) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g11 g18 g12 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed21r0t1e0 : Universal (edge g31) 31 :=
  PortOrder.by_crossing ([g31p6] : List (Rule (edge g31))).get ([a6, a7] : List (PortOrder.Rule (edge g31))).get 31 15 (by decide) (by decide) (by decide)

theorem corner21r0t1e0 : Universal (PendantPivot.Growth (edge g0) 1 true 0 1) 31 :=
  ForestBudget.transport (E:=edge g31) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed21r0t1e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners21
