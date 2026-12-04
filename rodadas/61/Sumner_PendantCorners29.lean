import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners29
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,6), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g1 : Edges 0 := []

def g2 : Edges 15 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,6)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g3 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,6)]

def g4 : Edges 4 := []

def g5 : Edges 1 := []

theorem boundg5 : Universal (edge g5) 1 :=
  LeafCertificates.relabel g5 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g3) 16 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g3) middle0grade 16 4 8 {1}
    [(0,1,true,0), (6,0,false,0), (7,6,true,0), (8,6,true,0), (2,1,true,0), (3,1,false,0), (4,1,false,0), (5,1,false,0), (9,6,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g3) (edge g5) middle0grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg5) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g6 : Edges 2 := []

def g7 : Edges 8 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg6 : Universal (edge g6) 2 :=
  LeafCertificates.relabel g6 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g8 : Edges 6 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

theorem boundg8 : Universal (edge g8) 9 :=
  LeafCertificates.relabel g8 PortBatch.g379 ([4, 1, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg7 : Universal (edge g7) 9 :=
  combine_pieces g7 g8 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg8) (by exact @boundg6) (by decide) (by decide)

def g3p6 : Rule (edge g3) :=
  labelled_rule g3 g6 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @boundg6) (by exact @boundg7) (by decide) (by decide)

def g9 : Edges 10 := [(0,1), (2,0), (3,0), (4,0), (5,6), (5,7), (8,5), (9,5)]

def g10 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]

def g11 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg10 : Universal (edge g10) 7 :=
  LeafCertificates.relabel g10 PortPilot.g3 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg11 : Universal (edge g11) 7 :=
  LeafCertificates.relabel g11 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg9 : Universal (edge g9) 12 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g9 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg9) (by exact @boundg1) (by decide) (by decide)

def g12 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,0), (5,6), (5,7), (8,5), (9,5)]

def g13 : Edges 7 := [(1,0), (1,2), (3,1), (4,1)]

theorem boundg13 : Universal (edge g13) 7 :=
  LeafCertificates.relabel g13 PortBatch.g442 ([1, 0, 2, 5, 6, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg442) (by decide)

def g12p5 : Rule (edge g12) :=
  labelled_rule g12 g6 g13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg6) (by exact @boundg13) (by decide) (by decide)

def g14 : Edges 9 := [(1,0), (1,2), (3,1), (4,0), (4,5), (4,6), (7,4), (8,4)]

theorem boundg14 : Universal (edge g14) 12 :=
  LeafCertificates.relabel g14 PortBatch.g423 ([2, 0, 1, 8, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg423) (by decide)

def g12p3 : Rule (edge g12) :=
  labelled_rule g12 g1 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg1) (by exact @boundg14) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 14 :=
  by_window ([g12p5, g12p3] : List (Rule (edge g12))).get 14 0 7 (by decide) (by decide)

def g3p3 : Rule (edge g3) :=
  labelled_rule g3 g1 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg1) (by exact @boundg12) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 16 :=
  ScoreSeed.by_scores ([g3p6, g3p0, g3p3] : List (Rule (edge g3))).get 16 4 8 (by decide) middle0

theorem boundg4 : Universal (edge g4) 4 :=
  LeafCertificates.relabel g4 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg2 : Universal (edge g2) 16 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 4 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p11 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g15 : Edges 3 := []

def g16 : Edges 10 := [(0,1), (0,2), (3,0), (4,0), (5,6), (5,7), (5,8), (5,9)]

theorem boundg15 : Universal (edge g15) 3 :=
  LeafCertificates.relabel g15 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g17 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg17 : Universal (edge g17) 8 :=
  LeafCertificates.relabel g17 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg16 : Universal (edge g16) 12 :=
  combine_pieces g16 g17 g11 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg17) (by exact @boundg11) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 1 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 1 10 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 1 13 0)
    (PortOrder.forests g15 g5 g16 g1) (PortOrder.four_bounds g15 g5 g16 g1 (by exact @boundg15) (by exact @boundg5) (by exact @boundg16) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g15 g5 g16 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 1 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 1 10 0) (PortOrder.four 3 1 12 0) (PortOrder.four 13 14 12 0)
    (PortOrder.forests g15 g5 g16 g1) (PortOrder.four_bounds g15 g5 g16 g1 (by exact @boundg15) (by exact @boundg5) (by exact @boundg16) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g15 g5 g16 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed29r0t0e0 : Universal (edge g0) 29 :=
  PortOrder.by_crossing ([g0p11] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 29 14 (by decide) (by decide) (by decide)

theorem corner29r0t0e0 : Universal (PendantPivot.Growth (edge g0) 6 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed29r0t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners29
