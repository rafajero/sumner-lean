import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def a58roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g526 : Edges 15 := [(0,2), (0,3), (0,4), (0,14), (1,2), (1,10), (5,2), (5,8), (5,9), (6,5), (7,5), (10,12), (10,13), (11,10)]

noncomputable def a59roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def prunedExtra131402666v2i : ℕ → ℕ
  | _ => 0

def label131402666v2i : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g527 : Edges 13 := [(0,1), (0,9), (2,1), (2,5), (2,6), (3,2), (4,2), (9,11), (9,12), (10,9)]

def roots131402666v7i : Finset (Fin 13) := {1, 7, 8}

def g528 : Edges 14 := [(0,2), (0,8), (0,9), (1,2), (1,10), (3,2), (3,6), (3,7), (4,3), (5,3), (10,12), (10,13), (11,10)]

def g529 : Edges 15 := [(0,2), (0,8), (0,9), (0,14), (1,2), (1,10), (3,2), (3,6), (3,7), (4,3), (5,3), (10,12), (10,13), (11,10)]

def prunedExtra131402666v7i : ℕ → ℕ
  | _ => 0

def label131402666v7i : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl none, .inr 0, .inr 1, .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g530 : Edges 16 := [(1,0), (1,2), (1,7), (2,3), (2,4), (5,2), (6,2), (8,7), (9,7), (10,7), (11,7), (12,0), (12,13), (14,12), (15,12)]

def g531 : Edges 13 := [(0,1), (0,9), (4,1), (4,5), (4,6), (4,7), (4,8), (9,11), (9,12), (10,9)]

def g532 : Edges 11 := [(0,1), (0,7), (2,1), (2,3), (2,4), (2,5), (2,6), (7,9), (7,10), (8,7)]

noncomputable def middle24grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g533 : Edges 10 := [(0,1), (0,6), (6,8), (6,9), (7,6)]

def g534 : Edges 6 := [(0,1), (0,2), (2,4), (2,5), (3,2)]

def g535 : Edges 10 := [(0,6), (1,2), (1,3), (1,4), (1,5), (6,8), (6,9), (7,6)]

def roots131402672v2i : Finset (Fin 13) := {1, 2, 3}

def g536 : Edges 14 := [(0,2), (0,3), (0,4), (1,2), (1,10), (5,2), (5,6), (5,7), (5,8), (5,9), (10,12), (10,13), (11,10)]

noncomputable def a60roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g537 : Edges 15 := [(0,2), (0,3), (0,4), (0,14), (1,2), (1,10), (5,2), (5,6), (5,7), (5,8), (5,9), (10,12), (10,13), (11,10)]

noncomputable def a61roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g538 : Edges 16 := [(0,2), (0,3), (0,4), (0,14), (0,15), (1,2), (1,10), (5,2), (5,6), (5,7), (5,8), (5,9), (10,12), (10,13), (11,10)]

noncomputable def a62roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g539 : Edges 17 := [(0,2), (0,3), (0,4), (0,14), (0,15), (0,16), (1,2), (1,10), (5,2), (5,6), (5,7), (5,8), (5,9), (10,12), (10,13), (11,10)]

noncomputable def a63roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g540 : Edges 16 := [(0,1), (0,9), (4,1), (4,5), (4,6), (4,7), (4,8), (9,11), (9,12), (10,9)]

def g541 : Edges 16 := [(0,1), (0,2), (0,3), (0,13), (0,14), (0,15), (4,1), (4,5), (4,6), (4,7), (4,8), (9,11), (9,12), (10,9)]

def g542 : Edges 12 := [(0,1), (0,2), (0,3), (0,9), (0,10), (0,11), (4,1), (4,5), (4,6), (4,7), (4,8)]

def g543 : Edges 4 := [(0,2), (0,3), (1,0)]

def g544 : Edges 16 := [(0,2), (0,3), (0,13), (0,14), (0,15), (1,9), (4,5), (4,6), (4,7), (4,8), (9,11), (9,12), (10,9)]

def g545 : Edges 16 := [(0,2), (0,3), (0,4), (0,13), (0,14), (0,15), (1,2), (1,9), (9,11), (9,12), (10,9)]

def g546 : Edges 12 := [(0,2), (0,3), (0,4), (0,9), (0,10), (0,11), (1,2), (1,5), (5,7), (5,8), (6,5)]

noncomputable def middle25grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g547 : Edges 11 := [(0,1), (0,4), (4,6), (4,7), (5,4)]

def g548 : Edges 11 := [(0,2), (0,3), (0,8), (0,9), (0,10), (1,4), (4,6), (4,7), (5,4)]

def g549 : Edges 18 := [(0,2), (0,3), (0,4), (0,14), (0,15), (0,16), (0,17), (1,2), (1,10), (5,2), (5,6), (5,7), (5,8), (5,9), (10,12), (10,13), (11,10)]

noncomputable def a64roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 6 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩]).get

def g550 : Edges 17 := [(0,1), (0,9), (4,1), (4,5), (4,6), (4,7), (4,8), (9,11), (9,12), (10,9)]

def g551 : Edges 17 := [(0,2), (0,3), (0,13), (0,14), (0,15), (0,16), (1,9), (4,5), (4,6), (4,7), (4,8), (9,11), (9,12), (10,9)]

def prunedExtra131402672v2i : ℕ → ℕ
  | _ => 0

def label131402672v2i : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inr 1, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g552 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,3), (7,3), (8,1), (9,1), (10,0), (10,11), (12,11), (13,11), (14,11), (15,11)]

def g553 : Edges 13 := [(1,0), (1,2), (5,1), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8)]

def roots213639142v3o : Finset (Fin 13) := {2, 3, 4}

def g554 : Edges 14 := [(0,3), (0,4), (0,5), (2,1), (2,3), (6,2), (7,2), (8,1), (8,9), (10,9), (11,9), (12,9), (13,9)]

def g555 : Edges 11 := [(0,2), (0,3), (0,4), (5,1), (5,6), (7,6), (8,6), (9,6), (10,6)]

def g556 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,2)]

def g557 : Edges 13 := [(0,3), (0,4), (0,5), (2,1), (2,3), (6,2), (7,2), (9,8), (10,8), (11,8), (12,8)]

def g558 : Edges 8 := [(0,3), (0,4), (0,5), (2,1), (2,3), (6,2), (7,2)]

def g559 : Edges 15 := [(0,3), (0,4), (0,5), (0,14), (2,1), (2,3), (6,2), (7,2), (8,1), (8,9), (10,9), (11,9), (12,9), (13,9)]

def g560 : Edges 14 := [(0,3), (0,4), (0,5), (0,13), (2,1), (2,3), (6,2), (7,2), (8,1)]

def g561 : Edges 10 := [(0,3), (0,4), (0,5), (0,9), (2,1), (2,3), (6,2), (7,2), (8,1)]

noncomputable def middle26grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g562 : Edges 9 := [(1,0), (1,2), (5,1), (6,1), (7,0)]

def g563 : Edges 9 := [(0,3), (0,4), (0,8), (2,1), (5,2), (6,2), (7,1)]

def g564 : Edges 5 := [(1,0), (2,1), (3,1), (4,0)]

def g565 : Edges 7 := [(0,2), (0,3), (0,4), (0,6), (5,1)]

def g566 : Edges 12 := [(0,2), (0,3), (0,4), (0,11), (5,1), (5,6), (7,6), (8,6), (9,6), (10,6)]

def g567 : Edges 14 := [(1,0), (1,2), (5,1), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g568 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,0), (5,6), (7,6), (8,6), (9,6), (10,6)]

noncomputable def a65roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 7 4 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inl false, .inl true, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

def g569 : Edges 16 := [(0,3), (0,4), (0,5), (0,14), (0,15), (2,1), (2,3), (6,2), (7,2), (8,1), (8,9), (10,9), (11,9), (12,9), (13,9)]

noncomputable def middle27grade : Fin 16 → ℕ := ([15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g570 : Edges 15 := [(1,0), (1,2), (5,1), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g571 : Edges 15 := [(0,3), (0,4), (0,13), (0,14), (2,1), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g572 : Edges 10 := [(1,0), (2,1), (3,1), (4,0), (4,5), (6,5), (7,5), (8,5), (9,5)]

def g573 : Edges 10 := [(0,1), (0,4), (1,2), (1,3), (5,4), (5,6), (5,7), (5,8), (5,9)]

noncomputable def middle28grade : Fin 10 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g574 : Edges 9 := [(1,0), (2,1), (3,1), (4,0)]

def g575 : Edges 9 := [(1,0), (2,1), (3,1), (5,4), (6,4), (7,4), (8,4)]

def g576 : Edges 4 := [(1,0), (2,1), (3,1)]

def g577 : Edges 13 := [(0,2), (0,3), (0,4), (0,11), (0,12), (5,1), (5,6), (7,6), (8,6), (9,6), (10,6)]

def g578 : Edges 17 := [(0,3), (0,4), (0,5), (0,14), (0,15), (0,16), (2,1), (2,3), (6,2), (7,2), (8,1), (8,9), (10,9), (11,9), (12,9), (13,9)]

def growfixed213639142v3on3e0grade : Fin 17 → ℕ := ([16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g579 : Edges 16 := [(1,0), (1,2), (5,1), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g580 : Edges 16 := [(0,2), (0,3), (0,4), (0,13), (0,14), (0,15), (1,2), (5,1), (6,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g581 : Edges 10 := [(0,2), (0,3), (0,4), (0,7), (0,8), (0,9), (1,2), (5,1), (6,1)]

def g582 : Edges 6 := [(0,1), (2,1), (3,1), (4,1), (5,1)]

noncomputable def middle29grade : Fin 10 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g583 : Edges 9 := [(0,1), (4,0), (5,0)]

def g584 : Edges 9 := [(0,2), (0,3), (0,6), (0,7), (0,8), (4,1), (5,1)]

def g585 : Edges 3 := [(1,0), (2,0)]

def g586 : Edges 14 := [(0,2), (0,3), (0,4), (0,11), (0,12), (0,13), (5,1), (5,6), (7,6), (8,6), (9,6), (10,6)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
