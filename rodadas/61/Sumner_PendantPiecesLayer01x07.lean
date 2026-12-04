import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g363 : Edges 13 := [(0,1), (0,2), (3,7), (4,3), (5,3), (6,3), (8,12), (9,8), (10,8), (11,8)]

def g364 : Edges 10 := [(0,1), (0,2), (0,3), (5,1), (5,9), (6,5), (7,5), (8,5)]

def g365 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,8), (5,4), (6,4), (7,4), (9,1), (9,13), (10,9), (11,9), (12,9)]

noncomputable def a41roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g366 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,8), (5,4), (6,4), (7,4), (9,1), (9,13), (10,9), (11,9), (12,9)]

noncomputable def a42roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g367 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,1), (4,8), (5,4), (6,4), (7,4), (9,1), (9,13), (10,9), (11,9), (12,9)]

noncomputable def a43roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g368 : Edges 16 := [(3,0), (3,7), (4,3), (5,3), (6,3), (8,0), (8,12), (9,8), (10,8), (11,8)]

def g369 : Edges 16 := [(0,1), (0,2), (0,13), (0,14), (0,15), (3,7), (4,3), (5,3), (6,3), (8,12), (9,8), (10,8), (11,8)]

def g370 : Edges 13 := [(0,1), (0,2), (0,3), (0,10), (0,11), (0,12), (5,1), (5,9), (6,5), (7,5), (8,5)]

def g371 : Edges 13 := [(0,1), (0,2), (0,3), (0,10), (0,11), (0,12), (4,1), (4,8), (5,4), (6,4), (7,4)]

def prunedExtra030184698v1o : ℕ → ℕ
  | _ => 0

def label030184698v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inr 0, .inr 1, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g372 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (6,10), (7,6), (8,6), (9,6), (11,0), (11,15), (12,11), (13,11), (14,11)]

def g373 : Edges 14 := [(4,0), (4,8), (5,4), (6,4), (7,4), (9,0), (9,13), (10,9), (11,9), (12,9)]

def roots030184700v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g374 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,9), (6,5), (7,5), (8,5), (10,1), (10,14), (11,10), (12,10), (13,10)]

def g375 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,9), (6,5), (7,5), (8,5), (10,1), (10,14), (11,10), (12,10), (13,10)]

def g376 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (5,1), (5,9), (6,5), (7,5), (8,5), (10,1), (10,14), (11,10), (12,10), (13,10)]

def prunedExtra030184700v1o : ℕ → ℕ
  | _ => 0

def label030184700v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inr 0, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g377 : Edges 16 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,9), (6,10), (7,6), (8,6), (11,0), (11,15), (12,11), (13,11), (14,11)]

def g378 : Edges 13 := [(3,0), (3,6), (3,7), (4,3), (5,3), (8,0), (8,12), (9,8), (10,8), (11,8)]

def g379 : Edges 11 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,10), (7,6), (8,6), (9,6)]

noncomputable def middle15grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g380 : Edges 10 := [(0,3), (0,4), (1,0), (2,0), (5,9), (6,5), (7,5), (8,5)]

def g381 : Edges 10 := [(1,0), (1,3), (1,4), (2,1), (5,0), (5,9), (6,5), (7,5), (8,5)]

noncomputable def middle16grade : Fin 10 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g382 : Edges 9 := [(0,2), (0,3), (1,0), (4,8), (5,4), (6,4), (7,4)]

def g383 : Edges 6 := [(1,0), (1,3), (1,4), (2,1)]

def g384 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (4,8), (5,4), (6,4), (7,4)]

def roots030184707v1o : Finset (Fin 13) := {0, 1, 2}

def g385 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (9,13), (10,9), (11,9), (12,9)]

def g386 : Edges 13 := [(0,1), (0,2), (3,6), (3,7), (4,3), (5,3), (8,12), (9,8), (10,8), (11,8)]

def g387 : Edges 11 := [(0,1), (0,2), (0,3), (6,1), (6,10), (7,6), (8,6), (9,6)]

def g388 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (9,13), (10,9), (11,9), (12,9)]

noncomputable def a44roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g389 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (9,13), (10,9), (11,9), (12,9)]

noncomputable def a45roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def prunedExtra030184707v1o : ℕ → ℕ
  | _ => 0

def label030184707v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inr 0, .inr 1, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g390 : Edges 13 := [(1,0), (1,4), (1,5), (2,1), (3,1), (8,0), (8,12), (9,8), (10,8), (11,8)]

def roots030184707v6o : Finset (Fin 13) := {0, 6, 7}

def g391 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (9,13), (10,9), (11,9), (12,9)]

def g392 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (9,13), (10,9), (11,9), (12,9)]

def g393 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (9,13), (10,9), (11,9), (12,9)]

def prunedExtra030184707v6o : ℕ → ℕ
  | _ => 0

def label030184707v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g394 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (6,9), (6,10), (7,6), (8,6), (11,0), (11,15), (12,11), (13,11), (14,11)]

def g395 : Edges 14 := [(4,0), (4,7), (4,8), (5,4), (6,4), (9,0), (9,13), (10,9), (11,9), (12,9)]

def roots030184709v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g396 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,8), (5,9), (6,5), (7,5), (10,1), (10,14), (11,10), (12,10), (13,10)]

def g397 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,8), (5,9), (6,5), (7,5), (10,1), (10,14), (11,10), (12,10), (13,10)]

def prunedExtra030184709v1o : ℕ → ℕ
  | _ => 0

def label030184709v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inr 0, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g398 : Edges 13 := [(1,0), (1,3), (1,4), (1,5), (2,1), (8,0), (8,12), (9,8), (10,8), (11,8)]

def g399 : Edges 11 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (6,10), (7,6), (8,6), (9,6)]

noncomputable def middle17grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g400 : Edges 9 := [(4,0), (4,8), (5,4), (6,4), (7,4)]

def g401 : Edges 10 := [(0,2), (0,3), (0,4), (1,0), (5,9), (6,5), (7,5), (8,5)]

def g402 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,9), (6,5), (7,5), (8,5)]

noncomputable def middle18grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g403 : Edges 9 := [(0,1), (0,2), (0,3), (4,8), (5,4), (6,4), (7,4)]

def g404 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

def roots030184709v6o : Finset (Fin 13) := {0, 6, 7}

def g405 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,4), (2,5), (2,6), (3,2), (9,1), (9,13), (10,9), (11,9), (12,9)]

def g406 : Edges 12 := [(0,1), (0,5), (0,6), (7,1), (7,11), (8,7), (9,7), (10,7)]

def g407 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,4), (2,5), (2,6), (3,2), (9,1), (9,13), (10,9), (11,9), (12,9)]

noncomputable def a46roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g408 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,4), (2,5), (2,6), (3,2), (9,1), (9,13), (10,9), (11,9), (12,9)]

noncomputable def a47roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def prunedExtra030184709v6o : ℕ → ℕ
  | _ => 0

def label030184709v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g409 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (6,8), (6,9), (6,10), (7,6), (11,0), (11,15), (12,11), (13,11), (14,11)]

def g410 : Edges 14 := [(4,0), (4,6), (4,7), (4,8), (5,4), (9,0), (9,13), (10,9), (11,9), (12,9)]

def roots030184713v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g411 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,7), (5,8), (5,9), (6,5), (10,1), (10,14), (11,10), (12,10), (13,10)]

def g412 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,7), (5,8), (5,9), (6,5), (10,1), (10,14), (11,10), (12,10), (13,10)]

def prunedExtra030184713v1o : ℕ → ℕ
  | _ => 0

def label030184713v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inr 0, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g413 : Edges 14 := [(1,0), (1,3), (1,4), (1,5), (2,1), (9,0), (9,13), (10,9), (11,9), (12,9)]

def roots030184713v6o : Finset (Fin 14) := {0, 6, 7, 8}

def g414 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,4), (2,5), (2,6), (3,2), (10,1), (10,14), (11,10), (12,10), (13,10)]

def g415 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,15), (2,1), (2,4), (2,5), (2,6), (3,2), (10,1), (10,14), (11,10), (12,10), (13,10)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
