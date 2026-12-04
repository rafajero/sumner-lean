import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCorners19
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,8), (6,9), (6,10), (7,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g1 : Edges 0 := []

def g2 : Edges 4 := []

def g3 : Edges 10 := [(0,2), (0,3), (0,4), (1,0), (6,5), (7,5), (8,5), (9,5)]

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  LeafCertificates.relabel g3 PortBatch.g878 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg878) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g4 : Edges 1 := []

def g5 : Edges 3 := []

def g6 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (6,5), (7,5), (8,5), (9,5)]

theorem boundg4 : Universal (edge g4) 1 :=
  LeafCertificates.relabel g4 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem boundg5 : Universal (edge g5) 3 :=
  LeafCertificates.relabel g5 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g7 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

def g8 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

theorem boundg7 : Universal (edge g7) 8 :=
  LeafCertificates.relabel g7 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 g7 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg6 : Universal (edge g6) 13 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 3 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 1 3 10 0) (PortOrder.four 1 3 13 0) (PortOrder.four 14 13 13 0)
    (PortOrder.forests g4 g5 g6 g1) (PortOrder.four_bounds g4 g5 g6 g1 (by exact @boundg4) (by exact @boundg5) (by exact @boundg6) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g4 g5 g6 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem fixed19r0t0e0 : Universal (edge g0) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0, a1] : List (PortOrder.Rule (edge g0))).get 29 14 (by decide) (by decide) (by decide)

theorem corner19r0t0e0 : Universal (PendantPivot.Growth (edge g0) 6 true 0 0) 29 :=
  ForestBudget.transport (E:=edge g0) ⟨(Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get),by decide⟩ (by decide) (by exact @fixed19r0t0e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCorners19
