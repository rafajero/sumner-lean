import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def prunedExtra030184713v6o : ℕ → ℕ
  | _ => 0

def label030184713v6o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g416 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6), (11,0), (11,12), (11,13), (11,14), (15,11)]

def g417 : Edges 14 := [(4,0), (4,5), (4,6), (4,7), (8,4), (9,0), (9,10), (9,11), (9,12), (13,9)]

def g418 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6)]

noncomputable def middle19grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g419 : Edges 9 := [(4,0), (4,5), (4,6), (4,7), (8,4)]

def g420 : Edges 10 := [(0,1), (0,2), (0,3), (4,0), (5,6), (5,7), (5,8), (9,5)]

def g421 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (5,8), (9,5)]

def g422 : Edges 8 := [(1,0), (1,2), (1,3), (1,4)]

def roots030184714v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g423 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,6), (5,7), (5,8), (9,5), (10,1), (10,11), (10,12), (10,13), (14,10)]

noncomputable def a48roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g424 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,6), (5,7), (5,8), (9,5), (10,1), (10,11), (10,12), (10,13), (14,10)]

noncomputable def a49roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g425 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (5,1), (5,6), (5,7), (5,8), (9,5), (10,1), (10,11), (10,12), (10,13), (14,10)]

noncomputable def a50roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g426 : Edges 16 := [(4,0), (4,5), (4,6), (4,7), (8,4), (9,0), (9,10), (9,11), (9,12), (13,9)]

def g427 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,5), (4,6), (4,7), (8,4), (9,10), (9,11), (9,12), (13,9)]

def g428 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (0,13), (0,14), (8,1), (8,9), (8,10), (8,11), (12,8)]

def g429 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (0,13), (0,14), (5,1), (5,6), (5,7), (5,8), (9,5)]

def prunedExtra030184714v1o : ℕ → ℕ
  | _ => 0

def label030184714v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inl (some 3), .inr 0, .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g430 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,1), (9,0), (9,10), (9,11), (9,12), (13,9)]

def roots030184714v6o : Finset (Fin 14) := {0, 6, 7, 8}

def g431 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (2,5), (6,2), (10,1), (10,11), (10,12), (10,13), (14,10)]

def g432 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,15), (2,1), (2,3), (2,4), (2,5), (6,2), (10,1), (10,11), (10,12), (10,13), (14,10)]

def g433 : Edges 17 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (2,1), (2,3), (2,4), (2,5), (6,2), (10,1), (10,11), (10,12), (10,13), (14,10)]

def prunedExtra030184714v6o : ℕ → ℕ
  | _ => 0

def label030184714v6o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inl (some 6), .inl (some 7), .inl (some 8), .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g434 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6)]

def roots030184714v11o : Finset (Fin 14) := {0, 11, 12, 13}

def g435 : Edges 15 := [(0,1), (0,12), (0,13), (0,14), (2,1), (2,3), (2,4), (2,5), (6,2), (7,1), (7,8), (7,9), (7,10), (11,7)]

def g436 : Edges 16 := [(0,1), (0,12), (0,13), (0,14), (0,15), (2,1), (2,3), (2,4), (2,5), (6,2), (7,1), (7,8), (7,9), (7,10), (11,7)]

def g437 : Edges 17 := [(0,1), (0,12), (0,13), (0,14), (0,15), (0,16), (2,1), (2,3), (2,4), (2,5), (6,2), (7,1), (7,8), (7,9), (7,10), (11,7)]

def prunedExtra030184714v11o : ℕ → ℕ
  | _ => 0

def label030184714v11o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl none, .inl (some 11), .inl (some 12), .inl (some 13), .inr 0]).get

def g438 : Edges 16 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6), (11,0), (11,12), (11,13), (11,14), (15,11)]

def g439 : Edges 13 := [(3,0), (3,4), (3,5), (3,6), (7,3), (8,0), (8,9), (8,10), (8,11), (12,8)]

def roots030184716v1o : Finset (Fin 13) := {0, 1, 2}

def g440 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (13,9)]

noncomputable def a51roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g441 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (13,9)]

def g442 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (13,9)]

def g443 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (13,9)]

def prunedExtra030184716v1o : ℕ → ℕ
  | _ => 0

def label030184716v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inr 0, .inr 1, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g444 : Edges 14 := [(1,0), (1,2), (1,3), (4,1), (5,1), (9,0), (9,10), (9,11), (9,12), (13,9)]

def g445 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6)]

noncomputable def middle20grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]).get

def g446 : Edges 9 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

def g447 : Edges 10 := [(0,1), (0,2), (3,0), (4,0), (5,6), (5,7), (5,8), (9,5)]

def g448 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,0), (5,6), (5,7), (5,8), (9,5)]

noncomputable def middle21grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0, 0]).get

def g449 : Edges 8 := [(1,0), (1,2), (1,3), (4,1)]

def g450 : Edges 5 := [(1,0), (1,2), (1,3), (4,1)]

def g451 : Edges 9 := [(0,1), (0,2), (3,0), (4,5), (4,6), (4,7), (8,4)]

def g452 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

def g453 : Edges 4 := [(0,1), (0,2), (3,0)]

def g454 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,5), (4,6), (4,7), (8,4)]

def g455 : Edges 7 := [(1,0), (1,2), (1,3)]

def g456 : Edges 8 := [(3,0), (3,4), (3,5), (3,6), (7,3)]

def roots030184716v6o : Finset (Fin 14) := {0, 6, 7, 8}

def g457 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (14,10)]

noncomputable def a52roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g458 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,15), (2,1), (2,3), (2,4), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (14,10)]

noncomputable def a53roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def prunedExtra030184716v6o : ℕ → ℕ
  | _ => 0

def label030184716v6o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inl (some 6), .inl (some 7), .inl (some 8), .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g459 : Edges 14 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6)]

def roots030184716v11o : Finset (Fin 14) := {0, 11, 12, 13}

def g460 : Edges 15 := [(0,1), (0,12), (0,13), (0,14), (2,1), (2,3), (2,4), (5,2), (6,2), (7,1), (7,8), (7,9), (7,10), (11,7)]

def g461 : Edges 16 := [(0,1), (0,12), (0,13), (0,14), (0,15), (2,1), (2,3), (2,4), (5,2), (6,2), (7,1), (7,8), (7,9), (7,10), (11,7)]

def prunedExtra030184716v11o : ℕ → ℕ
  | _ => 0

def label030184716v11o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl none, .inl (some 11), .inl (some 12), .inl (some 13), .inr 0]).get

def g462 : Edges 16 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,6), (11,0), (11,12), (11,13), (11,14), (15,11)]

def g463 : Edges 13 := [(3,0), (3,4), (3,5), (6,3), (7,3), (8,0), (8,9), (8,10), (8,11), (12,8)]

def roots030184721v1o : Finset (Fin 13) := {0, 1, 2}

def g464 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,5), (4,6), (7,4), (8,4), (9,1), (9,10), (9,11), (9,12), (13,9)]

def g465 : Edges 12 := [(0,1), (0,2), (0,3), (4,1), (4,5), (4,6), (7,4), (8,4)]

def g466 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,5), (4,6), (7,4), (8,4), (9,1), (9,10), (9,11), (9,12), (13,9)]

def g467 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,5), (4,6), (7,4), (8,4), (9,1), (9,10), (9,11), (9,12), (13,9)]

def prunedExtra030184721v1o : ℕ → ℕ
  | _ => 0

def label030184721v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inr 0, .inr 1, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g468 : Edges 13 := [(1,0), (1,2), (1,3), (4,1), (5,1), (8,0), (8,9), (8,10), (8,11), (12,8)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
