import Sumner_LeafGap

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g418 : Edges 13 := [(0,12), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (11,9)]

def g419 : Edges 9 := [(0,8), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6)]

noncomputable def middle30grade : Fin 9 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0]).get

def g420 : Edges 8 := [(0,7), (2,1), (2,3), (2,4), (2,5)]

def g421 : Edges 8 := [(0,7), (1,0), (1,6), (2,3), (2,4), (2,5)]

noncomputable def a63roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g422 : Edges 17 := [(1,0), (1,2), (1,7), (2,16), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13)]

def g423 : Edges 13 := [(1,0), (1,2), (1,7), (2,12), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (11,9)]

def g424 : Edges 9 := [(1,0), (1,2), (1,7), (2,8), (3,2), (3,4), (3,5), (3,6)]

noncomputable def a64roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g428 : Edges 18 := [(1,0), (1,2), (1,7), (2,16), (2,17), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13)]

def g429 : Edges 14 := [(1,0), (1,2), (1,7), (2,12), (2,13), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (11,9)]

def g430 : Edges 10 := [(1,0), (1,2), (1,7), (2,8), (2,9), (3,2), (3,4), (3,5), (3,6)]

noncomputable def a65roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g433 : Edges 17 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13), (16,3)]

def g434 : Edges 13 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (11,9), (12,3)]

def g435 : Edges 9 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,3)]

def g436 : Edges 7 := [(1,0), (1,2), (1,6)]

def g437 : Edges 8 := [(2,1), (2,3), (2,4), (2,5), (7,2)]

noncomputable def a66roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g438 : Edges 18 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13), (16,3), (17,3)]

def g439 : Edges 14 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (11,9), (12,3), (13,3)]

def g440 : Edges 10 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,3), (9,3)]

def g441 : Edges 9 := [(2,1), (2,3), (2,4), (2,5), (7,2), (8,2)]

def g442 : Edges 7 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,1)]

noncomputable def a67roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g443 : Edges 17 := [(0,16), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g444 : Edges 13 := [(0,12), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (9,8), (9,10), (9,11)]

noncomputable def a68roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g445 : Edges 18 := [(0,16), (0,17), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g446 : Edges 14 := [(0,12), (0,13), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (9,8), (9,10), (9,11)]

def g447 : Edges 10 := [(0,8), (0,9), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6)]

noncomputable def middle33grade : Fin 10 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g448 : Edges 9 := [(0,7), (0,8), (2,1), (2,3), (2,4), (2,5)]

def g449 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def g450 : Edges 4 := [(0,2), (0,3)]

def g451 : Edges 9 := [(0,7), (0,8), (1,0), (1,6), (2,3), (2,4), (2,5)]

def g452 : Edges 5 := [(0,3), (0,4), (1,0), (1,2)]

noncomputable def a69roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g453 : Edges 17 := [(1,0), (1,2), (1,7), (2,16), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g454 : Edges 13 := [(1,0), (1,2), (1,7), (2,12), (3,2), (3,4), (3,5), (3,6), (9,8), (9,10), (9,11)]

noncomputable def a70roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g455 : Edges 18 := [(1,0), (1,2), (1,7), (2,16), (2,17), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g456 : Edges 14 := [(1,0), (1,2), (1,7), (2,12), (2,13), (3,2), (3,4), (3,5), (3,6), (9,8), (9,10), (9,11)]

noncomputable def a71roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g457 : Edges 17 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13), (16,3)]

def g458 : Edges 13 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (9,8), (9,10), (9,11), (12,3)]

noncomputable def a72roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g459 : Edges 18 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13), (16,3), (17,3)]

def g460 : Edges 14 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (9,8), (9,10), (9,11), (12,3), (13,3)]

noncomputable def a73roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g461 : Edges 17 := [(1,0), (1,2), (1,6), (2,16), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (11,10), (12,10), (13,0), (13,14), (13,15)]

def g462 : Edges 16 := [(0,1), (0,5), (1,15), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,9), (11,9), (12,13), (12,14)]

def g463 : Edges 9 := [(0,1), (0,5), (1,8), (2,1), (3,1), (4,1), (6,5), (7,5)]

def g464 : Edges 7 := [(0,1), (2,1), (3,1), (4,5), (4,6)]

def g465 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,5), (8,0), (8,9), (8,10)]

def g466 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (5,7)]

noncomputable def a74roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 1) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g467 : Edges 18 := [(1,0), (1,2), (1,6), (2,16), (2,17), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (11,10), (12,10), (13,0), (13,14), (13,15)]

def g468 : Edges 17 := [(0,1), (0,5), (1,15), (1,16), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,9), (11,9), (12,13), (12,14)]

def g469 : Edges 10 := [(0,1), (0,5), (1,8), (1,9), (2,1), (3,1), (4,1), (6,5), (7,5)]

noncomputable def a75roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g470 : Edges 17 := [(1,0), (1,2), (1,6), (2,16), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (10,11), (10,12), (13,0), (13,14), (13,15)]

def g471 : Edges 16 := [(0,1), (0,5), (1,15), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (9,10), (9,11), (12,13), (12,14)]

def g472 : Edges 7 := [(1,0), (1,2), (1,3), (4,5), (4,6)]

def g473 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (5,7), (8,0), (8,9), (8,10)]

noncomputable def a76roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 1) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g475 : Edges 18 := [(1,0), (1,2), (1,6), (2,16), (2,17), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (10,11), (10,12), (13,0), (13,14), (13,15)]

def g476 : Edges 17 := [(0,1), (0,5), (1,15), (1,16), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (9,10), (9,11), (12,13), (12,14)]

noncomputable def a77roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g477 : Edges 17 := [(1,0), (1,2), (1,6), (2,16), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15)]

def g478 : Edges 16 := [(0,1), (0,5), (1,15), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,9), (11,12), (11,13), (11,14)]

def g479 : Edges 7 := [(0,1), (2,1), (3,4), (3,5), (3,6)]

def g480 : Edges 11 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (7,8), (7,9), (7,10)]

def g481 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7)]

noncomputable def a78roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 1) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g482 : Edges 18 := [(1,0), (1,2), (1,6), (2,16), (2,17), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15)]

def g483 : Edges 17 := [(0,1), (0,5), (1,15), (1,16), (2,1), (3,1), (4,1), (6,5), (7,5), (8,9), (10,9), (11,12), (11,13), (11,14)]

noncomputable def a79roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g484 : Edges 17 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12)]

def g485 : Edges 12 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (7,8), (7,9), (7,10), (11,7)]

def g486 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7), (8,4)]

def g487 : Edges 7 := [(1,0), (1,2), (3,2)]

def g488 : Edges 8 := [(2,1), (3,0), (3,4), (3,5), (3,6), (7,3)]

noncomputable def a80roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g489 : Edges 18 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (17,12)]

def g490 : Edges 13 := [(2,1), (3,1), (4,0), (4,5), (6,5), (7,0), (7,8), (7,9), (7,10), (11,7), (12,7)]

def g491 : Edges 10 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7), (8,4), (9,4)]

def g492 : Edges 9 := [(2,1), (3,0), (3,4), (3,5), (3,6), (7,3), (8,3)]

noncomputable def a81roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g493 : Edges 17 := [(1,0), (1,2), (1,6), (2,16), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15)]

def g494 : Edges 16 := [(0,1), (0,5), (1,15), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (9,10), (11,12), (11,13), (11,14)]

def g495 : Edges 11 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (7,8), (7,9), (7,10)]

def g496 : Edges 8 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7)]

noncomputable def a82roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 1) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g497 : Edges 18 := [(1,0), (1,2), (1,6), (2,16), (2,17), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15)]

def g498 : Edges 17 := [(0,1), (0,5), (1,15), (1,16), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (9,10), (11,12), (11,13), (11,14)]

noncomputable def a83roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g499 : Edges 17 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12)]

def g500 : Edges 12 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (7,8), (7,9), (7,10), (11,7)]

def g501 : Edges 9 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (8,4)]

def g502 : Edges 7 := [(1,0), (2,1), (2,3)]

def g503 : Edges 8 := [(1,0), (3,0), (3,4), (3,5), (3,6), (7,3)]

noncomputable def a84roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g504 : Edges 18 := [(1,0), (1,2), (1,6), (3,2), (4,2), (5,2), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,12)]

def g505 : Edges 13 := [(2,1), (3,1), (4,0), (5,4), (5,6), (7,0), (7,8), (7,9), (7,10), (11,7), (12,7)]

def g506 : Edges 10 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (8,4), (9,4)]

def g507 : Edges 9 := [(1,0), (3,0), (3,4), (3,5), (3,6), (7,3), (8,3)]

noncomputable def a85roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g508 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (11,10), (12,10), (13,8), (13,14), (13,15), (16,0)]

def g509 : Edges 13 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,0)]

def g510 : Edges 9 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,0)]

noncomputable def middle34grade : Fin 9 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0]).get

def g511 : Edges 8 := [(0,1), (3,2), (3,4), (3,5), (3,6), (7,0)]

def g512 : Edges 8 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,0)]

noncomputable def a86roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g513 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (11,10), (12,10), (13,8), (13,14), (13,15), (16,0), (17,0)]

def g514 : Edges 14 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,0), (13,0)]

noncomputable def a87roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

def g519 : Edges 17 := [(0,1), (0,8), (1,16), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (11,10), (12,10), (13,8), (13,14), (13,15)]

def g520 : Edges 13 := [(0,1), (1,12), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9)]

def g521 : Edges 9 := [(0,1), (1,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7)]

noncomputable def middle36grade : Fin 9 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0]).get

def g522 : Edges 8 := [(0,1), (1,7), (3,2), (3,4), (3,5), (3,6)]

def g523 : Edges 8 := [(0,1), (1,7), (2,1), (3,4), (3,5), (3,6)]

def g524 : Edges 4 := [(0,1), (1,3), (2,1)]

noncomputable def a88roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g525 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (3,16), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (11,10), (12,10), (13,8), (13,14), (13,15)]

def g526 : Edges 13 := [(0,1), (2,1), (2,3), (3,12), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9)]

def g527 : Edges 9 := [(0,1), (2,1), (2,3), (3,8), (4,3), (4,5), (4,6), (4,7)]

noncomputable def middle37grade : Fin 9 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0]).get

def g528 : Edges 8 := [(0,1), (2,1), (2,3), (3,7)]

def g529 : Edges 8 := [(1,2), (2,7), (3,2), (3,4), (3,5), (3,6)]

def g530 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5)]

noncomputable def a89roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g531 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (3,16), (3,17), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (11,10), (12,10), (13,8), (13,14), (13,15)]

def g532 : Edges 14 := [(0,1), (2,1), (2,3), (3,12), (3,13), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9)]

def g533 : Edges 10 := [(0,1), (2,1), (2,3), (3,8), (3,9), (4,3), (4,5), (4,6), (4,7)]

noncomputable def middle38grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

def g534 : Edges 9 := [(0,1), (2,1), (2,3), (3,7), (3,8)]

def g535 : Edges 9 := [(1,2), (2,7), (2,8), (3,2), (3,4), (3,5), (3,6)]

def g536 : Edges 8 := [(0,1), (1,6), (1,7), (2,1), (2,3), (2,4), (2,5)]

noncomputable def a90roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

def g537 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (11,10), (12,10), (13,8), (13,14), (13,15), (16,4)]

def g538 : Edges 13 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,4)]

def g539 : Edges 9 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,4)]

noncomputable def a91roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g540 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (11,10), (12,10), (13,8), (13,14), (13,15), (16,4), (17,4)]

def g541 : Edges 14 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,9), (10,9), (11,9), (12,4), (13,4)]

def g542 : Edges 10 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,4), (9,4)]

noncomputable def a92roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

def g543 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (10,9), (10,11), (10,12), (13,8), (13,14), (13,15), (16,0)]

def g544 : Edges 13 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,0)]

noncomputable def a93roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g545 : Edges 17 := [(0,1), (0,8), (1,16), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (10,9), (10,11), (10,12), (13,8), (13,14), (13,15)]

def g546 : Edges 13 := [(0,1), (1,12), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11)]

noncomputable def a94roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g547 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (3,16), (4,3), (4,5), (4,6), (4,7), (9,8), (10,9), (10,11), (10,12), (13,8), (13,14), (13,15)]

def g548 : Edges 13 := [(0,1), (2,1), (2,3), (3,12), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11)]

noncomputable def a95roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g549 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (3,16), (3,17), (4,3), (4,5), (4,6), (4,7), (9,8), (10,9), (10,11), (10,12), (13,8), (13,14), (13,15)]

def g550 : Edges 14 := [(0,1), (2,1), (2,3), (3,12), (3,13), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11)]

noncomputable def a96roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

def g551 : Edges 17 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (10,9), (10,11), (10,12), (13,8), (13,14), (13,15), (16,4)]

def g552 : Edges 13 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,4)]

noncomputable def a97roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g553 : Edges 18 := [(0,1), (0,8), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (10,9), (10,11), (10,12), (13,8), (13,14), (13,15), (16,4), (17,4)]

def g554 : Edges 14 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (9,8), (9,10), (9,11), (12,4), (13,4)]

noncomputable def a98roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 14 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 14)⟩, .inr ⟨(true,false),(1 : Fin 14)⟩, .inr ⟨(true,false),(2 : Fin 14)⟩, .inr ⟨(true,false),(3 : Fin 14)⟩, .inr ⟨(true,false),(4 : Fin 14)⟩, .inr ⟨(true,false),(5 : Fin 14)⟩, .inr ⟨(true,false),(6 : Fin 14)⟩, .inr ⟨(true,false),(7 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(8 : Fin 14)⟩, .inr ⟨(true,false),(9 : Fin 14)⟩, .inr ⟨(true,false),(10 : Fin 14)⟩, .inr ⟨(true,false),(11 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(12 : Fin 14)⟩, .inr ⟨(true,false),(13 : Fin 14)⟩]).get

def g555 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,12), (13,14), (15,12), (16,1)]

def g556 : Edges 12 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,1)]

noncomputable def a99roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g557 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,12), (13,14), (15,12), (16,3)]

def g558 : Edges 16 := [(2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,0), (10,11), (12,11), (12,13), (14,11), (15,2)]

def g559 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,1)]

def g560 : Edges 6 := [(1,0), (1,2), (3,2), (3,4), (5,2)]

def g561 : Edges 8 := [(4,0), (4,5), (4,6), (4,7)]

def g562 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (8,1)]

def g563 : Edges 11 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (8,9), (10,7)]

noncomputable def a100roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g564 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,12), (13,14), (15,12), (16,3), (17,3)]

def g565 : Edges 17 := [(2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,0), (10,11), (12,11), (12,13), (14,11), (15,2), (16,2)]

def g566 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,1), (10,1)]

def g567 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (8,1), (9,1)]

noncomputable def a101roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

def g568 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,12), (13,14), (15,12), (16,11)]

def g569 : Edges 12 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,6)]

noncomputable def a102roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g570 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (7,10), (11,0), (11,12), (13,12), (13,14), (15,12), (16,11), (17,11)]

def g571 : Edges 13 := [(1,0), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,6), (12,6)]

noncomputable def a103roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g572 : Edges 17 := [(0,1), (0,11), (1,16), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (12,11), (12,13), (14,11), (14,15)]

def g573 : Edges 12 := [(0,1), (0,6), (1,11), (3,2), (4,2), (5,2), (7,6), (7,8), (9,6), (9,10)]

def g574 : Edges 8 := [(0,1), (0,2), (1,7), (3,2), (3,4), (5,2), (5,6)]

noncomputable def middle39grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

def g575 : Edges 7 := [(0,1), (1,6), (2,3), (4,5)]

def g576 : Edges 3 := [(0,1), (1,2)]

def g577 : Edges 4 := [(0,1), (2,3)]

def g578 : Edges 7 := [(0,6), (2,1), (2,3), (4,1), (4,5)]

def g579 : Edges 5 := [(1,0), (1,2), (3,0), (3,4)]

noncomputable def a104roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g580 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (2,7), (3,16), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (12,11), (12,13), (14,11), (14,15)]

def g581 : Edges 16 := [(0,10), (1,2), (1,6), (2,15), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (13,10), (13,14)]

def g582 : Edges 10 := [(0,1), (0,5), (1,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5)]

def g583 : Edges 6 := [(0,1), (2,1), (2,3), (4,1), (4,5)]

def g584 : Edges 11 := [(0,1), (0,6), (3,2), (4,2), (5,2), (7,6), (7,8), (9,6), (9,10)]

noncomputable def a105roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 1) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g585 : Edges 18 := [(0,1), (0,11), (2,1), (2,3), (2,7), (3,16), (3,17), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (12,11), (12,13), (14,11), (14,15)]

def g586 : Edges 17 := [(0,10), (1,2), (1,6), (2,15), (2,16), (3,2), (4,2), (5,2), (7,6), (8,6), (9,6), (11,10), (11,12), (13,10), (13,14)]

def g587 : Edges 11 := [(0,1), (0,5), (1,9), (1,10), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5)]

noncomputable def a106roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g588 : Edges 17 := [(0,1), (0,11), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (10,7), (11,16), (12,11), (12,13), (14,11), (14,15)]

def g589 : Edges 12 := [(0,1), (0,6), (3,2), (4,2), (5,2), (6,11), (7,6), (7,8), (9,6), (9,10)]

def g590 : Edges 8 := [(0,1), (0,2), (2,7), (3,2), (3,4), (5,2), (5,6)]

def g591 : Edges 6 := [(0,1), (2,3), (4,5)]

def g592 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (4,1), (4,5)]

def g593 : Edges 5 := [(1,2), (3,4)]

def g594 : Edges 6 := [(0,1), (1,5), (2,1), (3,1), (3,4)]

noncomputable def a107roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g595 : Edges 17 := [(0,16), (1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (12,14), (12,15)]

def g596 : Edges 12 := [(0,11), (1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (7,10)]

def g597 : Edges 9 := [(0,8), (1,0), (2,0), (2,3), (4,3), (4,5), (4,6), (4,7)]

noncomputable def a108roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g598 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (12,14), (12,15), (16,1)]

def g599 : Edges 12 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (7,10), (11,1)]

def g600 : Edges 9 := [(1,0), (2,0), (2,3), (4,3), (4,5), (4,6), (4,7), (8,1)]

noncomputable def a109roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g601 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (12,14), (12,15), (16,1), (17,1)]

def g602 : Edges 13 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (7,10), (11,1), (12,1)]

def g603 : Edges 10 := [(1,0), (2,0), (2,3), (4,3), (4,5), (4,6), (4,7), (8,1), (9,1)]

noncomputable def a110roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g604 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (12,14), (12,15), (16,3)]

def g605 : Edges 16 := [(2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (11,10), (11,12), (11,13), (11,14), (15,2)]

def g606 : Edges 7 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6)]

def g607 : Edges 9 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,1)]

def g608 : Edges 11 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (7,10)]

noncomputable def a111roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g609 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (12,14), (12,15), (16,3), (17,3)]

def g610 : Edges 17 := [(2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (9,0), (9,10), (11,10), (11,12), (11,13), (11,14), (15,2), (16,2)]

def g611 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (8,1), (9,1)]

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
