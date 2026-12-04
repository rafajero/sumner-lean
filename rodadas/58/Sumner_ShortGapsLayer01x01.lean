import Sumner_LeafGap

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (11,12), (13,12), (13,14), (15,12), (16,1)]

def g1 : Edges 0 := []

def g2 : Edges 4 := []

def g3 : Edges 11 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6), (10,1)]

def g4 : Edges 8 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3), (7,1)]

def g5 : Edges 3 := [(0,1), (0,2)]

def g6 : Edges 1 := []

noncomputable def middle0grade : Fin 8 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0]).get

def g7 : Edges 7 := [(1,0), (3,2), (3,4), (5,2), (6,1)]

def g8 : Edges 3 := [(1,0), (2,1)]

def g9 : Edges 4 := [(1,0), (1,2), (3,0)]

def g10 : Edges 7 := [(1,0), (2,0), (3,4), (6,1)]

def g11 : Edges 4 := [(1,0), (2,0), (3,1)]

def g12 : Edges 3 := [(0,1)]

noncomputable def a0roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g13 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (11,12), (13,12), (13,14), (15,12), (16,11)]

def g14 : Edges 11 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6), (10,5)]

def g15 : Edges 8 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3), (7,2)]

def g16 : Edges 6 := [(1,0), (3,2), (3,4), (5,2)]

def g17 : Edges 7 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,1)]

def g18 : Edges 5 := [(2,1), (2,3), (4,1)]

def g19 : Edges 6 := [(1,0), (1,2), (4,2), (5,1)]

noncomputable def a1roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g20 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (11,12), (13,12), (13,14), (15,12), (16,11), (17,11)]

def g21 : Edges 12 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6), (10,5), (11,5)]

def g22 : Edges 9 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3), (7,2), (8,2)]

def g23 : Edges 2 := []

def g24 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,1), (7,1)]

def g25 : Edges 7 := [(1,0), (1,2), (4,2), (5,1), (6,1)]

noncomputable def a2roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g26 : Edges 17 := [(0,1), (0,11), (1,16), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (12,11), (12,13), (12,14), (15,11)]

def g27 : Edges 11 := [(0,1), (0,5), (1,10), (3,2), (4,2), (6,5), (6,7), (6,8), (9,5)]

def g28 : Edges 8 := [(0,1), (0,2), (1,7), (3,2), (3,4), (3,5), (6,2)]

def g29 : Edges 3 := [(1,0), (2,0)]

noncomputable def middle1grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

def g30 : Edges 7 := [(0,1), (1,6), (2,3), (2,4)]

def g31 : Edges 7 := [(0,1), (0,2), (1,6), (5,2)]

noncomputable def a3roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

def g33 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,16), (12,11), (12,13), (12,14), (15,11)]

def g34 : Edges 11 := [(0,1), (0,5), (3,2), (4,2), (5,10), (6,5), (6,7), (6,8), (9,5)]

def g35 : Edges 8 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (6,2)]

def g36 : Edges 6 := [(0,1), (2,3), (2,4)]

def g37 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,1)]

def g39 : Edges 6 := [(0,1), (1,5), (2,1), (2,3), (4,1)]

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

def g40 : Edges 17 := [(0,16), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13)]

def g41 : Edges 13 := [(0,12), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,9), (10,9), (11,9)]

def g42 : Edges 9 := [(0,8), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2)]

def g43 : Edges 4 := [(0,1), (2,1), (3,1)]

noncomputable def middle2grade : Fin 9 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0]).get

def g44 : Edges 8 := [(0,7), (1,0), (2,3), (2,4), (2,5)]

def g45 : Edges 4 := [(0,1), (0,2), (0,3)]

def g46 : Edges 4 := [(0,3), (1,0)]

def g47 : Edges 8 := [(0,7), (1,0), (1,2), (6,2)]

def g49 : Edges 3 := []

noncomputable def a5roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g50 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13), (16,1)]

def g51 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,9), (10,9), (11,9), (12,1)]

def g52 : Edges 9 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,1)]

noncomputable def middle3grade : Fin 9 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0]).get

def g53 : Edges 8 := [(1,0), (2,3), (2,4), (2,5), (7,1)]

def g54 : Edges 8 := [(1,0), (1,2), (6,2), (7,1)]

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g55 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13), (16,3)]

def g56 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,9), (10,9), (11,9), (12,3)]

def g57 : Edges 9 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,3)]

def g58 : Edges 7 := [(1,0), (1,2), (6,2)]

def g59 : Edges 8 := [(2,1), (2,3), (2,4), (2,5), (6,1), (7,2)]

def g60 : Edges 7 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,1)]

noncomputable def a7roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g61 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13), (16,3), (17,3)]

def g62 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,9), (10,9), (11,9), (12,3), (13,3)]

def g63 : Edges 10 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,3), (9,3)]

def g64 : Edges 9 := [(2,1), (2,3), (2,4), (2,5), (6,1), (7,2), (8,2)]

def g65 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,1), (7,1)]

def g66 : Edges 5 := [(4,0)]

noncomputable def a8roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g67 : Edges 17 := [(0,16), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g68 : Edges 13 := [(0,12), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11)]

def g69 : Edges 4 := [(1,0), (1,2), (1,3)]

noncomputable def a9roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g70 : Edges 18 := [(0,16), (0,17), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g71 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11)]

def g72 : Edges 10 := [(0,8), (0,9), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2)]

noncomputable def middle4grade : Fin 10 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g73 : Edges 9 := [(0,7), (0,8), (1,0), (2,3), (2,4), (2,5)]

def g74 : Edges 5 := [(0,3), (0,4), (1,0)]

def g75 : Edges 9 := [(0,7), (0,8), (1,0), (1,2), (6,2)]

noncomputable def a10roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g78 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13), (16,1)]

def g79 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11), (12,1)]

noncomputable def a11roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g80 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13), (16,3)]

def g81 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11), (12,3)]

noncomputable def a12roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g82 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13), (16,3), (17,3)]

def g83 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11), (12,3), (13,3)]

noncomputable def a13roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g84 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12), (16,1)]

def g85 : Edges 16 := [(1,0), (1,2), (4,2), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11), (15,1)]

def g86 : Edges 15 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,5), (6,7), (8,5), (9,0), (9,10), (11,10), (11,12), (13,10), (14,1)]

def g87 : Edges 15 := [(0,1), (0,4), (0,9), (1,14), (2,1), (2,3), (5,4), (5,6), (5,8), (7,6), (10,9), (10,11), (10,13), (12,11)]

noncomputable def middle5grade : Fin 15 → ℕ := ([0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g88 : Edges 14 := [(0,1), (2,1), (3,4), (5,4), (5,6), (7,4), (8,9), (10,9), (10,11), (12,9), (13,0)]

def g89 : Edges 5 := [(0,1), (2,1), (2,3), (4,1)]

def g90 : Edges 9 := [(0,1), (2,1), (3,4), (5,4), (5,6), (7,4), (8,0)]

def g92 : Edges 14 := [(1,0), (1,2), (3,2), (5,4), (5,6), (7,4), (8,0), (8,9), (10,9), (10,11), (12,9), (13,1)]

def g93 : Edges 10 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,5), (6,7), (8,5), (9,1)]

noncomputable def middle6grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0]).get

def g94 : Edges 9 := [(1,0), (1,2), (3,2), (5,4), (5,6), (7,4), (8,1)]

def g95 : Edges 5 := [(1,0), (1,2), (3,2), (4,1)]

def g96 : Edges 10 := [(0,1), (2,1), (2,3), (4,1), (5,6), (7,6), (7,8), (9,6)]

noncomputable def a14roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 4 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g97 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12), (16,1), (17,1)]

def g98 : Edges 17 := [(1,0), (1,2), (4,2), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11), (15,1), (16,1)]

def g99 : Edges 16 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,5), (6,7), (8,5), (9,0), (9,10), (11,10), (11,12), (13,10), (14,1), (15,1)]

def g100 : Edges 10 := [(0,1), (2,1), (3,4), (5,4), (5,6), (7,4), (8,0), (9,0)]

def g101 : Edges 5 := [(0,1), (2,1), (3,0), (4,0)]

noncomputable def a15roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g102 : Edges 2 := [(1,0)]

noncomputable def a16roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 2 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a17roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 4 10 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

def g103 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (10,9), (11,9), (12,0), (12,13), (14,13), (15,13), (16,1)]

noncomputable def middle7grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g104 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (9,8), (10,8), (11,12), (13,12), (14,12), (15,0)]

def g105 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,0)]

def g106 : Edges 8 := [(0,1), (2,1), (3,1), (4,5), (6,5), (7,5)]

noncomputable def middle8grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

def g107 : Edges 7 := [(1,2), (1,3), (1,4), (6,0)]

def g108 : Edges 7 := [(0,1), (5,1), (6,0)]

def g109 : Edges 15 := [(2,1), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,12)]

def g110 : Edges 16 := [(1,0), (1,2), (6,2), (7,0), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,12), (15,1)]

def g111 : Edges 13 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,5), (7,5), (8,0), (8,9), (10,9), (11,9), (12,1)]

def g112 : Edges 12 := [(1,0), (1,2), (3,2), (5,4), (6,4), (7,0), (7,8), (9,8), (10,8), (11,1)]

def g113 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,5), (7,5), (8,1)]

def g114 : Edges 9 := [(0,1), (0,4), (1,8), (2,1), (2,3), (5,4), (5,6), (5,7)]

noncomputable def middle9grade : Fin 9 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0]).get

def g115 : Edges 8 := [(0,1), (2,1), (3,4), (5,4), (6,4), (7,0)]

def g116 : Edges 8 := [(1,0), (1,2), (3,2), (5,4), (6,4), (7,1)]

noncomputable def a18roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 2 8 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a19roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 2 8 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g117 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (10,9), (11,9), (12,0), (12,13), (14,13), (15,13), (16,3)]

noncomputable def middle10grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g118 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (9,8), (10,8), (11,12), (13,12), (14,12), (15,2)]

def g119 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,2)]

def g120 : Edges 6 := [(0,1), (5,1)]

def g121 : Edges 16 := [(2,1), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,12), (15,2)]

def g122 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,6)]

def g123 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (10,9), (11,9), (12,0), (12,13), (14,13), (15,13), (16,3), (17,3)]

noncomputable def middle11grade : Fin 18 → ℕ := ([0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g124 : Edges 17 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (9,8), (10,8), (11,12), (13,12), (14,12), (15,2), (16,2)]

def g125 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,2), (8,2)]

def g126 : Edges 17 := [(2,1), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (9,8), (10,8), (11,0), (11,12), (13,12), (14,12), (15,2), (16,2)]

def g127 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (11,15), (13,12), (14,12), (16,1)]

def g128 : Edges 4 := [(1,0), (2,0)]

def g129 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,7), (9,7), (10,0)]

def g130 : Edges 6 := [(0,1), (2,1), (2,3), (2,4), (5,0)]

def g131 : Edges 5 := [(1,0), (1,2), (3,2), (4,2)]

noncomputable def a20roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g134 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (11,15), (13,12), (14,12), (16,1), (17,1)]

def g135 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,7), (9,7), (10,0), (11,0)]

def g136 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (5,0), (6,0)]

def g137 : Edges 6 := [(0,1), (4,0), (5,0)]

noncomputable def a21roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 3 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a22roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g138 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (9,8), (10,8), (11,0), (11,12), (11,15), (13,12), (14,12), (16,11)]

def g139 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,7), (9,7), (10,0), (10,11), (10,14), (12,11), (13,11), (15,10)]

def g140 : Edges 12 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (6,10), (8,7), (9,7), (11,6)]

def g141 : Edges 10 := [(1,0), (2,1), (2,3), (4,3), (5,3), (7,6), (8,6)]

def g143 : Edges 11 := [(1,0), (3,2), (4,2), (5,0), (5,6), (5,9), (7,6), (8,6), (10,5)]

def g144 : Edges 8 := [(1,0), (2,0), (2,3), (2,6), (4,3), (5,3), (7,2)]

def g145 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (8,7), (9,7)]

noncomputable def a23roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g146 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (11,15), (13,12), (14,12), (16,1)]

def g147 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9), (10,0)]

def g148 : Edges 5 := [(1,0), (2,1), (2,3), (2,4)]

noncomputable def a24roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g149 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (11,15), (13,12), (14,12), (16,1), (17,1)]

def g150 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9), (10,0), (11,0)]

noncomputable def a25roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g151 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (8,9), (8,10), (11,0), (11,12), (11,15), (13,12), (14,12), (16,11)]

def g152 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (6,5), (7,6), (7,8), (7,9), (10,0), (10,11), (10,14), (12,11), (13,11), (15,10)]

def g153 : Edges 12 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (6,10), (8,7), (9,7), (11,6)]

def g154 : Edges 10 := [(1,0), (2,1), (3,2), (3,4), (3,5), (7,6), (8,6)]

def g157 : Edges 11 := [(1,0), (2,1), (5,0), (5,6), (5,9), (7,6), (8,6), (10,5)]

def g158 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (3,7), (5,4), (6,4), (8,3)]

noncomputable def middle13grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

def g159 : Edges 8 := [(1,0), (2,3), (2,6), (4,3), (5,3), (7,2)]

def g160 : Edges 6 := [(0,1), (0,4), (2,1), (3,1), (5,0)]

def g161 : Edges 7 := [(1,0), (2,1), (4,3), (5,3)]

def g162 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (6,5), (7,6), (7,8), (7,9)]

noncomputable def a26roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g163 : Edges 17 := [(1,0), (1,2), (2,16), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (11,15), (13,12), (14,12)]

def g164 : Edges 11 := [(0,1), (1,10), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

def g165 : Edges 6 := [(0,1), (1,5), (2,1), (2,3), (2,4)]

def g166 : Edges 5 := [(1,0), (2,1), (3,2), (4,2)]

noncomputable def a27roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g167 : Edges 18 := [(1,0), (1,2), (2,16), (2,17), (3,2), (3,4), (3,5), (6,0), (7,6), (8,7), (9,8), (10,8), (11,0), (11,12), (11,15), (13,12), (14,12)]

def g168 : Edges 12 := [(0,1), (1,10), (1,11), (2,1), (2,3), (2,4), (6,5), (7,6), (8,7), (9,7)]

def g169 : Edges 7 := [(0,1), (1,5), (1,6), (2,1), (2,3), (2,4)]

noncomputable def a28roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g170 : Edges 17 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12), (16,6)]

def g171 : Edges 16 := [(1,0), (3,2), (4,2), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11), (15,5)]

def g172 : Edges 13 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3), (7,0), (7,8), (9,8), (9,10), (11,8), (12,2)]

noncomputable def middle14grade : Fin 13 → ℕ := ([0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g173 : Edges 12 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3), (8,7), (8,9), (10,7), (11,2)]

def g174 : Edges 12 := [(1,2), (3,2), (3,4), (5,2), (6,7), (8,7), (8,9), (10,7), (11,1)]

def g175 : Edges 7 := [(1,2), (3,2), (3,4), (5,2), (6,1)]

def g176 : Edges 6 := [(0,1), (2,1), (2,3), (4,1), (5,0)]

def g177 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6), (7,8), (9,6)]

noncomputable def a29roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g178 : Edges 18 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12), (16,6), (17,6)]

def g179 : Edges 17 := [(1,0), (3,2), (4,2), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11), (15,5), (16,5)]

def g180 : Edges 14 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3), (7,0), (7,8), (9,8), (9,10), (11,8), (12,2), (13,2)]

noncomputable def middle15grade : Fin 14 → ℕ := ([0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g181 : Edges 13 := [(1,2), (3,2), (3,4), (5,2), (6,7), (8,7), (8,9), (10,7), (11,1), (12,1)]

def g182 : Edges 8 := [(1,2), (3,2), (3,4), (5,2), (6,1), (7,1)]

def g183 : Edges 7 := [(0,1), (2,1), (2,3), (4,1), (5,0), (6,0)]

def g184 : Edges 6 := [(0,1), (3,1), (4,0), (5,0)]

def g185 : Edges 13 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3), (8,7), (8,9), (10,7), (11,2), (12,2)]

def g186 : Edges 11 := [(1,0), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7)]

def g187 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3)]

noncomputable def a30roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

def g188 : Edges 17 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (7,16), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g189 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,15), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (13,12), (14,11)]

def g190 : Edges 11 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7)]

def g191 : Edges 5 := [(0,4), (1,0), (1,2), (3,0)]

def g193 : Edges 4 := [(1,0), (2,1), (3,0)]

def g195 : Edges 18 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (7,16), (7,17), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g196 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,6), (6,15), (6,16), (7,6), (7,8), (9,6), (10,11), (12,11), (13,12), (14,11)]

def g197 : Edges 12 := [(0,1), (1,10), (1,11), (2,1), (2,3), (4,1), (5,6), (7,6), (8,7), (9,6)]

def g198 : Edges 7 := [(0,1), (1,5), (1,6), (2,1), (2,3), (4,1)]

def g199 : Edges 5 := [(0,1), (2,1), (3,2), (4,1)]

noncomputable def a31roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g201 : Edges 17 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12), (16,11)]

def g202 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (10,5)]

def g203 : Edges 6 := [(0,1), (2,1), (3,2), (4,1), (5,0)]

def g204 : Edges 5 := [(0,1), (2,1), (3,1), (4,0)]

noncomputable def a32roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g205 : Edges 18 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12), (16,11), (17,11)]

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
