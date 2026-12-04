import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners16
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,9), (6,10), (7,6), (8,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g1 : Edges 0 := []

def g2 : Edges 4 := []

def g3 : Edges 10 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (9,5)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

def g4 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g5 : Edges 5 := [(0,3), (0,4), (1,0), (2,0)]

theorem boundg4 : Universal (edge g4) 8 :=
  LeafCertificates.relabel g4 PortBatch.g84 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg5 : Universal (edge g5) 7 :=
  LeafCertificates.relabel g5 PortBatch.g90 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  combine_pieces g3 g4 g5 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g6 : Edges 2 := []

def g7 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (6,5), (7,5), (8,5), (9,5)]

theorem boundg6 : Universal (edge g6) 2 :=
  LeafCertificates.relabel g6 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g8 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 g4 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

theorem boundg7 : Universal (edge g7) 13 :=
  combine_pieces g7 g8 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 2 2 10 0) (PortOrder.four 2 2 13 0) (PortOrder.four 14 12 13 0)
    (PortOrder.forests g6 g6 g7 g1) (PortOrder.four_bounds g6 g6 g7 g1 (by exact @boundg6) (by exact @boundg6) (by exact @boundg7) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g6 g7 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed16r0t0e0 : Universal (edge g0) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 29 14 (by decide) (by decide) (by decide)

theorem corner16r0t0e0 : Universal (PendantPivot.Growth (edge g0) 6 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed16r0t0e0)

def g9 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,9), (6,10), (7,6), (8,6), (11,0), (12,11), (13,11), (14,11), (15,11), (16,6)]

def g10 : Edges 11 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (9,5), (10,0)]

def g11 : Edges 6 := [(0,3), (0,4), (1,0), (2,0), (5,0)]

theorem boundg11 : Universal (edge g11) 9 :=
  LeafCertificates.relabel g11 PortBatch.g379 ([1, 0, 2, 4, 5, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg10 : Universal (edge g10) 14 :=
  combine_pieces g10 g11 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    9 8 (by exact @boundg11) (by exact @boundg4) (by decide) (by decide)

noncomputable def a2roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g9) :=
  PortOrder.labelled g9 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g2 g10 g1) (PortOrder.four_bounds g1 g2 g10 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg10) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g10 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g12 : Edges 3 := []

theorem boundg12 : Universal (edge g12) 3 :=
  LeafCertificates.relabel g12 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 2 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g9) :=
  PortOrder.labelled g9 (PortOrder.four 3 2 10 0) (PortOrder.four 3 2 13 0) (PortOrder.four 15 12 13 0)
    (PortOrder.forests g12 g6 g7 g1) (PortOrder.four_bounds g12 g6 g7 g1 (by exact @boundg12) (by exact @boundg6) (by exact @boundg7) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g12 g6 g7 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed16r1t0e0 : Universal (edge g9) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge g9))).get ([a2, a3] : List (PortOrder.Rule (edge g9))).get 31 15 (by decide) (by decide) (by decide)

theorem corner16r1t0e0 : Universal (PendantPivot.Growth (edge g0) 6 true 1 0) 31 :=
  ForestBudget.transport (E:=edge g9) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get),by decide⟩ (by decide) (by exact @fixed16r1t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners16
