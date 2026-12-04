import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g587 : Edges 16 := [(0,3), (0,4), (0,13), (0,14), (0,15), (2,1), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g588 : Edges 16 := [(0,3), (0,4), (0,5), (0,13), (0,14), (0,15), (2,1), (2,3), (6,2), (7,2), (9,8), (10,8), (11,8), (12,8)]

def g589 : Edges 11 := [(0,3), (0,4), (0,5), (0,8), (0,9), (0,10), (2,1), (2,3), (6,2), (7,2)]

noncomputable def middle30grade : Fin 11 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g590 : Edges 10 := [(1,0), (1,2), (5,1), (6,1)]

def g591 : Edges 5 := [(1,0), (1,2), (3,1), (4,1)]

def g592 : Edges 10 := [(0,3), (0,4), (0,7), (0,8), (0,9), (2,1), (5,2), (6,2)]

def g593 : Edges 16 := [(0,3), (0,4), (0,5), (0,13), (0,14), (0,15), (2,1), (2,3), (6,2), (7,2), (8,1)]

def g594 : Edges 12 := [(0,3), (0,4), (0,5), (0,9), (0,10), (0,11), (2,1), (2,3), (6,2), (7,2), (8,1)]

noncomputable def middle31grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g595 : Edges 11 := [(1,0), (1,2), (5,1), (6,1), (7,0)]

def g596 : Edges 11 := [(0,3), (0,4), (0,8), (0,9), (0,10), (2,1), (5,2), (6,2), (7,1)]

def g597 : Edges 18 := [(0,3), (0,4), (0,5), (0,14), (0,15), (0,16), (0,17), (2,1), (2,3), (6,2), (7,2), (8,1), (8,9), (10,9), (11,9), (12,9), (13,9)]

def growfixed213639142v3on4e0grade : Fin 18 → ℕ := ([17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g598 : Edges 17 := [(1,0), (1,2), (5,1), (6,1), (7,0), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g599 : Edges 17 := [(0,2), (0,3), (0,4), (0,13), (0,14), (0,15), (0,16), (1,2), (5,1), (6,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g600 : Edges 11 := [(0,2), (0,3), (0,4), (0,7), (0,8), (0,9), (0,10), (1,2), (5,1), (6,1)]

noncomputable def middle32grade : Fin 11 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g601 : Edges 10 := [(0,1), (4,0), (5,0)]

def g602 : Edges 10 := [(0,2), (0,3), (0,6), (0,7), (0,8), (0,9), (4,1), (5,1)]

def g603 : Edges 15 := [(0,2), (0,3), (0,4), (0,11), (0,12), (0,13), (0,14), (5,1), (5,6), (7,6), (8,6), (9,6), (10,6)]

def g604 : Edges 17 := [(0,3), (0,4), (0,13), (0,14), (0,15), (0,16), (2,1), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g605 : Edges 17 := [(0,3), (0,4), (0,5), (0,13), (0,14), (0,15), (0,16), (2,1), (2,3), (6,2), (7,2), (9,8), (10,8), (11,8), (12,8)]

def g606 : Edges 12 := [(0,3), (0,4), (0,5), (0,8), (0,9), (0,10), (0,11), (2,1), (2,3), (6,2), (7,2)]

noncomputable def middle33grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g607 : Edges 11 := [(1,0), (1,2), (5,1), (6,1)]

def g608 : Edges 11 := [(0,3), (0,4), (0,7), (0,8), (0,9), (0,10), (2,1), (5,2), (6,2)]

def prunedExtra213639142v3o : ℕ → ℕ
  | _ => 0

def label213639142v3o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl none, .inl (some 3), .inl (some 4), .inr 0, .inr 1, .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g609 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,1), (9,0), (9,10), (11,10), (12,10), (13,10), (14,10), (15,9)]

def g610 : Edges 13 := [(2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (8,7), (9,7), (10,7), (11,7), (12,6)]

def g611 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1)]

def roots224216168v1o : Finset (Fin 13) := {0, 1}

def g612 : Edges 14 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8), (13,7)]

def g613 : Edges 15 := [(0,1), (0,2), (0,14), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8), (13,7)]

def g614 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1)]

noncomputable def a66roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 4 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 9)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

def g615 : Edges 16 := [(0,1), (0,2), (0,14), (0,15), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8), (13,7)]

def g616 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1)]

noncomputable def a67roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

def prunedExtra224216168v1o : ℕ → ℕ
  | _ => 0

def label224216168v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inr 0, .inr 1, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g617 : Edges 16 := [(0,1), (0,9), (1,7), (1,8), (2,1), (2,3), (2,4), (2,5), (2,6), (10,9), (10,11), (10,12), (10,13), (10,14), (15,0)]

def g618 : Edges 13 := [(0,12), (2,1), (3,1), (4,1), (5,1), (6,0), (6,7), (8,7), (9,7), (10,7), (11,7)]

def g619 : Edges 8 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2)]

noncomputable def middle34grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

def g620 : Edges 7 := [(0,6), (1,0)]

def g621 : Edges 7 := [(0,6), (2,1), (3,1), (4,1), (5,1)]

def roots224216634v1i : Finset (Fin 13) := {0, 1}

def g622 : Edges 14 := [(0,1), (0,2), (1,13), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g623 : Edges 15 := [(0,1), (0,2), (0,14), (1,13), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g624 : Edges 9 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2)]

noncomputable def a68roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 9 4 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 9)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩]).get

def g625 : Edges 16 := [(0,1), (0,2), (0,14), (0,15), (1,13), (3,2), (4,2), (5,2), (6,2), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g626 : Edges 10 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2)]

noncomputable def a69roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

def prunedExtra224216634v1i : ℕ → ℕ
  | _ => 0

def label224216634v1i : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inr 0, .inr 1, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g627 : Edges 16 := [(0,1), (0,9), (1,7), (1,8), (2,1), (3,2), (4,2), (5,2), (6,2), (10,9), (10,11), (10,12), (10,13), (10,14), (15,0)]

def g628 : Edges 13 := [(0,12), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (8,7), (9,7), (10,7), (11,7)]

def roots224216674v1i : Finset (Fin 13) := {0, 1}

def g629 : Edges 14 := [(0,1), (0,2), (1,13), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g630 : Edges 13 := [(0,1), (0,2), (1,12), (2,3), (2,4), (2,5), (2,6), (7,1)]

def g631 : Edges 9 := [(0,1), (0,2), (1,8), (2,3), (2,4), (2,5), (2,6), (7,1)]

def g632 : Edges 8 := [(0,7), (1,2), (1,3), (1,4), (1,5), (6,0)]

def g633 : Edges 4 := [(0,1), (1,3), (2,1)]

def g634 : Edges 15 := [(0,1), (0,2), (0,14), (1,13), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g635 : Edges 14 := [(0,1), (0,2), (0,13), (1,12), (2,3), (2,4), (2,5), (2,6), (7,1)]

def g636 : Edges 10 := [(0,1), (0,2), (0,9), (1,8), (2,3), (2,4), (2,5), (2,6), (7,1)]

def g637 : Edges 9 := [(0,7), (1,2), (1,3), (1,4), (1,5), (6,0)]

def g638 : Edges 5 := [(0,1), (0,4), (1,3), (2,1)]

def g639 : Edges 16 := [(0,1), (0,2), (0,14), (0,15), (1,13), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (9,8), (10,8), (11,8), (12,8)]

def g640 : Edges 15 := [(0,1), (0,2), (0,13), (0,14), (1,12), (2,3), (2,4), (2,5), (2,6), (7,1)]

def g641 : Edges 11 := [(0,1), (0,2), (0,9), (0,10), (1,8), (2,3), (2,4), (2,5), (2,6), (7,1)]

def g642 : Edges 6 := [(0,1), (0,4), (0,5), (1,3), (2,1)]

def g643 : Edges 9 := [(0,1), (0,7), (0,8), (1,2), (1,3), (1,4), (1,5)]

def g644 : Edges 10 := [(0,1), (0,2), (0,8), (0,9), (1,7), (2,3), (2,4), (2,5), (6,1)]

noncomputable def middle35grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g645 : Edges 9 := [(0,6), (1,2), (1,3), (1,4), (5,0)]

def g646 : Edges 5 := [(0,2), (1,0)]

def g647 : Edges 8 := [(0,1), (0,6), (0,7), (1,2), (1,3), (1,4)]

def g648 : Edges 7 := [(0,1), (0,5), (0,6), (1,2), (1,3), (1,4)]

def g649 : Edges 9 := [(0,1), (0,2), (0,7), (0,8), (1,6), (2,3), (2,4), (5,1)]

noncomputable def middle36grade : Fin 9 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g650 : Edges 8 := [(0,5), (1,2), (1,3), (4,0)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
