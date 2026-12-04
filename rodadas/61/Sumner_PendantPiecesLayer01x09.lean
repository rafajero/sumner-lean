import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def roots030184721v6o : Finset (Fin 13) := {0, 6, 7}

def g469 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (13,9)]

def g470 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,3), (2,4), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (13,9)]

def g471 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,3), (2,4), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (13,9)]

def prunedExtra030184721v6o : ℕ → ℕ
  | _ => 0

def label030184721v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inl (some 6), .inl (some 7), .inr 0, .inr 1, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g472 : Edges 14 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,6)]

def g473 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,6)]

noncomputable def middle22grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g474 : Edges 8 := [(3,0), (3,4), (3,5), (6,3), (7,3)]

def g475 : Edges 10 := [(0,1), (0,2), (3,0), (4,0), (5,6), (5,7), (8,5), (9,5)]

def g476 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,0), (5,6), (5,7), (8,5), (9,5)]

def g477 : Edges 7 := [(1,0), (1,2), (1,3), (4,1)]

def g478 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,5), (4,6), (7,4), (8,4)]

def roots030184721v11o : Finset (Fin 14) := {0, 11, 12, 13}

def g479 : Edges 15 := [(0,1), (0,12), (0,13), (0,14), (2,1), (2,3), (2,4), (5,2), (6,2), (7,1), (7,8), (7,9), (10,7), (11,7)]

noncomputable def a54roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g480 : Edges 16 := [(0,1), (0,12), (0,13), (0,14), (0,15), (2,1), (2,3), (2,4), (5,2), (6,2), (7,1), (7,8), (7,9), (10,7), (11,7)]

noncomputable def a55roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def prunedExtra030184721v11o : ℕ → ℕ
  | _ => 0

def label030184721v11o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl none, .inl (some 11), .inl (some 12), .inl (some 13), .inr 0]).get

def g481 : Edges 16 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,9), (6,10), (7,6), (8,6), (11,0), (11,14), (11,15), (12,11), (13,11)]

def g482 : Edges 13 := [(3,0), (3,6), (3,7), (4,3), (5,3), (8,0), (8,11), (8,12), (9,8), (10,8)]

def g483 : Edges 11 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,9), (6,10), (7,6), (8,6)]

def roots030184722v1o : Finset (Fin 13) := {0, 1, 2}

def g484 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (9,12), (9,13), (10,9), (11,9)]

def g485 : Edges 13 := [(0,1), (0,2), (3,6), (3,7), (4,3), (5,3), (8,11), (8,12), (9,8), (10,8)]

def g486 : Edges 11 := [(0,1), (0,2), (0,3), (6,1), (6,9), (6,10), (7,6), (8,6)]

def g487 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (9,12), (9,13), (10,9), (11,9)]

def g488 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (9,12), (9,13), (10,9), (11,9)]

def prunedExtra030184722v1o : ℕ → ℕ
  | _ => 0

def label030184722v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inr 0, .inr 1, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g489 : Edges 13 := [(1,0), (1,4), (1,5), (2,1), (3,1), (8,0), (8,11), (8,12), (9,8), (10,8)]

def roots030184722v6o : Finset (Fin 13) := {0, 6, 7}

def g490 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (9,12), (9,13), (10,9), (11,9)]

def g491 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (9,12), (9,13), (10,9), (11,9)]

def g492 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (9,12), (9,13), (10,9), (11,9)]

def prunedExtra030184722v6o : ℕ → ℕ
  | _ => 0

def label030184722v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g493 : Edges 13 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,9), (6,10), (7,6), (8,6)]

def roots030184722v11o : Finset (Fin 13) := {0, 11, 12}

def g494 : Edges 14 := [(0,1), (0,12), (0,13), (2,1), (2,5), (2,6), (3,2), (4,2), (7,1), (7,10), (7,11), (8,7), (9,7)]

def g495 : Edges 15 := [(0,1), (0,12), (0,13), (0,14), (2,1), (2,5), (2,6), (3,2), (4,2), (7,1), (7,10), (7,11), (8,7), (9,7)]

def g496 : Edges 16 := [(0,1), (0,12), (0,13), (0,14), (0,15), (2,1), (2,5), (2,6), (3,2), (4,2), (7,1), (7,10), (7,11), (8,7), (9,7)]

def prunedExtra030184722v11o : ℕ → ℕ
  | _ => 0

def label030184722v11o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl none, .inr 0, .inr 1, .inl (some 11), .inl (some 12)]).get

def g497 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,1), (7,8), (7,9), (10,7), (11,7), (12,0), (12,13), (14,12), (15,12)]

def g498 : Edges 13 := [(0,1), (4,1), (4,5), (4,6), (7,4), (8,4), (9,0), (9,10), (11,9), (12,9)]

def g499 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (7,0), (7,8), (9,7), (10,7)]

def g500 : Edges 8 := [(0,1), (4,0), (4,5), (6,4), (7,4)]

def g501 : Edges 6 := [(0,1), (2,0), (2,3), (4,2), (5,2)]

def g502 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,0), (6,7), (8,6), (9,6)]

def g503 : Edges 4 := [(0,1), (2,0), (3,0)]

def g504 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (5,0), (5,6), (7,5), (8,5)]

def g505 : Edges 4 := [(1,0), (1,2), (1,3)]

def roots131402546v2o : Finset (Fin 13) := {1, 2, 3}

def g506 : Edges 14 := [(0,2), (0,3), (0,4), (1,2), (5,2), (5,6), (5,7), (8,5), (9,5), (10,1), (10,11), (12,10), (13,10)]

def g507 : Edges 13 := [(0,2), (0,3), (4,5), (4,6), (7,4), (8,4), (9,1), (9,10), (11,9), (12,9)]

def g508 : Edges 15 := [(0,2), (0,3), (0,4), (0,14), (1,2), (5,2), (5,6), (5,7), (8,5), (9,5), (10,1), (10,11), (12,10), (13,10)]

def g509 : Edges 10 := [(1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (8,6), (9,6)]

noncomputable def a56roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g510 : Edges 16 := [(0,2), (0,3), (0,4), (0,14), (0,15), (1,2), (5,2), (5,6), (5,7), (8,5), (9,5), (10,1), (10,11), (12,10), (13,10)]

noncomputable def a57roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def prunedExtra131402546v2o : ℕ → ℕ
  | _ => 0

def label131402546v2o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl none, .inl (some 2), .inl (some 3), .inr 0, .inr 1, .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g511 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (5,2), (6,2), (9,0), (9,10), (11,9), (12,9)]

def roots131402546v7o : Finset (Fin 13) := {1, 7, 8}

def g512 : Edges 14 := [(0,2), (0,8), (0,9), (1,2), (3,2), (3,4), (3,5), (6,3), (7,3), (10,1), (10,11), (12,10), (13,10)]

def g513 : Edges 15 := [(0,2), (0,8), (0,9), (0,14), (1,2), (3,2), (3,4), (3,5), (6,3), (7,3), (10,1), (10,11), (12,10), (13,10)]

def g514 : Edges 16 := [(0,2), (0,8), (0,9), (0,14), (0,15), (1,2), (3,2), (3,4), (3,5), (6,3), (7,3), (10,1), (10,11), (12,10), (13,10)]

def prunedExtra131402546v7o : ℕ → ℕ
  | _ => 0

def label131402546v7o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl none, .inl (some 7), .inl (some 8), .inr 0, .inr 1, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g515 : Edges 16 := [(1,0), (1,2), (1,7), (2,3), (2,4), (5,2), (6,2), (7,8), (7,9), (10,7), (11,7), (12,0), (12,13), (14,12), (15,12)]

def g516 : Edges 13 := [(0,1), (0,9), (4,1), (4,7), (4,8), (5,4), (6,4), (9,11), (9,12), (10,9)]

def g517 : Edges 11 := [(0,1), (0,7), (2,1), (2,5), (2,6), (3,2), (4,2), (7,9), (7,10), (8,7)]

noncomputable def middle23grade : Fin 11 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g518 : Edges 8 := [(0,1), (0,4), (4,6), (4,7), (5,4)]

def g519 : Edges 10 := [(0,6), (1,4), (1,5), (2,1), (3,1), (6,8), (6,9), (7,6)]

def g520 : Edges 10 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,8), (6,9), (7,6)]

def g521 : Edges 8 := [(0,1), (2,1), (2,5), (2,6), (3,2), (4,2)]

def g522 : Edges 7 := [(0,1), (2,1), (2,5), (2,6), (3,2), (4,2)]

def g523 : Edges 4 := [(0,1)]

def g524 : Edges 6 := [(0,1), (2,1), (2,4), (2,5), (3,2)]

def roots131402666v2i : Finset (Fin 13) := {1, 2, 3}

def g525 : Edges 14 := [(0,2), (0,3), (0,4), (1,2), (1,10), (5,2), (5,8), (5,9), (6,5), (7,5), (10,12), (10,13), (11,10)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
