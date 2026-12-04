import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def roots030184681v6o : Finset (Fin 14) := {0, 6, 7, 8}

def g304 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a34roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g305 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,15), (2,1), (2,3), (2,4), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a35roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g306 : Edges 17 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (2,1), (2,3), (2,4), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a36roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g307 : Edges 16 := [(1,0), (1,2), (1,3), (4,1), (5,1), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g308 : Edges 16 := [(0,6), (0,7), (0,8), (0,14), (0,15), (1,2), (1,3), (4,1), (5,1), (9,10), (9,11), (9,12), (9,13)]

def g309 : Edges 14 := [(0,1), (0,4), (0,5), (0,6), (0,12), (0,13), (7,1), (7,8), (7,9), (7,10), (7,11)]

def g310 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,14), (0,15), (2,1), (2,3), (2,4), (5,2), (6,2)]

def g311 : Edges 12 := [(0,1), (0,7), (0,8), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (5,2), (6,2)]

noncomputable def middle12grade : Fin 12 → ℕ := ([9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g312 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

def g313 : Edges 11 := [(0,6), (0,7), (0,8), (0,9), (0,10), (1,2), (1,3), (4,1), (5,1)]

def g314 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

def prunedExtra030184681v6o : ℕ → ℕ
  | _ => 0

def label030184681v6o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inl (some 6), .inl (some 7), .inl (some 8), .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g315 : Edges 16 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g316 : Edges 14 := [(1,0), (1,2), (3,1), (4,1), (5,1), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g317 : Edges 11 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10)]

noncomputable def middle13grade : Fin 11 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g318 : Edges 10 := [(1,0), (1,2), (3,1), (4,1), (5,1)]

def g319 : Edges 10 := [(0,1), (2,0), (3,0), (4,0), (5,6), (5,7), (5,8), (5,9)]

def roots030184683v6o : Finset (Fin 14) := {0, 6, 7, 8}

def g320 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (4,2), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a37roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g321 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,15), (2,1), (2,3), (4,2), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a38roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g322 : Edges 17 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (2,1), (2,3), (4,2), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a39roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g323 : Edges 16 := [(1,0), (1,2), (3,1), (4,1), (5,1), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g324 : Edges 16 := [(0,6), (0,7), (0,8), (0,14), (0,15), (1,2), (3,1), (4,1), (5,1), (9,10), (9,11), (9,12), (9,13)]

def g325 : Edges 13 := [(0,1), (0,3), (0,4), (0,5), (0,11), (0,12), (6,1), (6,7), (6,8), (6,9), (6,10)]

def g326 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,14), (0,15), (2,1), (2,3), (4,2), (5,2), (6,2)]

def g327 : Edges 12 := [(0,1), (0,7), (0,8), (0,9), (0,10), (0,11), (2,1), (2,3), (4,2), (5,2), (6,2)]

def g328 : Edges 18 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (0,17), (2,1), (2,3), (4,2), (5,2), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a40roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 6 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩]).get

def g329 : Edges 17 := [(1,0), (1,2), (3,1), (4,1), (5,1), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g330 : Edges 17 := [(0,6), (0,7), (0,8), (0,14), (0,15), (0,16), (1,2), (3,1), (4,1), (5,1), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra030184683v6o : ℕ → ℕ
  | _ => 0

def label030184683v6o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inl (some 6), .inl (some 7), .inl (some 8), .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g331 : Edges 16 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,6), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g332 : Edges 13 := [(3,0), (3,4), (3,5), (6,3), (7,3), (8,0), (8,9), (8,10), (8,11), (8,12)]

def roots030184690v1o : Finset (Fin 13) := {0, 1, 2}

def g333 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,5), (4,6), (7,4), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g334 : Edges 13 := [(0,1), (0,2), (0,3), (4,1), (4,5), (4,6), (7,4), (8,4)]

def g335 : Edges 9 := [(0,1), (0,2), (0,3), (4,1), (4,5), (4,6), (7,4), (8,4)]

def g336 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,5), (4,6), (7,4), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g337 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,5), (4,6), (7,4), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g338 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,1), (4,5), (4,6), (7,4), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra030184690v1o : ℕ → ℕ
  | _ => 0

def label030184690v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inr 0, .inr 1, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g339 : Edges 13 := [(1,0), (1,2), (1,3), (4,1), (5,1), (8,0), (8,9), (8,10), (8,11), (8,12)]

def roots030184690v6o : Finset (Fin 13) := {0, 6, 7}

def g340 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,3), (2,4), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g341 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,3), (2,4), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g342 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,3), (2,4), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g343 : Edges 17 := [(0,1), (0,7), (0,8), (0,14), (0,15), (0,16), (2,1), (2,3), (2,4), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra030184690v6o : ℕ → ℕ
  | _ => 0

def label030184690v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inl (some 6), .inl (some 7), .inr 0, .inr 1, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g344 : Edges 16 := [(1,0), (1,2), (3,1), (4,1), (5,1), (6,0), (6,7), (6,8), (9,6), (10,6), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g345 : Edges 13 := [(1,0), (1,2), (3,1), (4,1), (5,1), (8,0), (8,9), (8,10), (8,11), (8,12)]

def roots030184692v6o : Finset (Fin 13) := {0, 6, 7}

def g346 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g347 : Edges 13 := [(0,1), (0,7), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2)]

def g348 : Edges 9 := [(0,1), (0,7), (0,8), (2,1), (2,3), (4,2), (5,2), (6,2)]

def g349 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,3), (4,2), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g350 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,3), (4,2), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g351 : Edges 17 := [(0,1), (0,7), (0,8), (0,14), (0,15), (0,16), (2,1), (2,3), (4,2), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g352 : Edges 18 := [(0,1), (0,7), (0,8), (0,14), (0,15), (0,16), (0,17), (2,1), (2,3), (4,2), (5,2), (6,2), (9,1), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra030184692v6o : ℕ → ℕ
  | _ => 0

def label030184692v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inl (some 6), .inl (some 7), .inr 0, .inr 1, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g353 : Edges 16 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,10), (7,6), (8,6), (9,6), (11,0), (11,15), (12,11), (13,11), (14,11)]

def g354 : Edges 13 := [(3,0), (3,7), (4,3), (5,3), (6,3), (8,0), (8,12), (9,8), (10,8), (11,8)]

def g355 : Edges 11 := [(1,0), (1,5), (2,1), (3,1), (4,1), (6,0), (6,10), (7,6), (8,6), (9,6)]

noncomputable def middle14grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g356 : Edges 10 := [(0,4), (1,0), (2,0), (3,0), (5,9), (6,5), (7,5), (8,5)]

def g357 : Edges 7 := [(2,0), (2,6), (3,2), (4,2), (5,2)]

def g358 : Edges 10 := [(1,0), (1,4), (2,1), (3,1), (5,0), (5,9), (6,5), (7,5), (8,5)]

def g359 : Edges 6 := [(1,0), (1,4), (2,1), (3,1)]

def g360 : Edges 9 := [(1,0), (1,3), (2,1), (4,0), (4,8), (5,4), (6,4), (7,4)]

def g361 : Edges 5 := [(1,0), (1,3), (2,1)]

def roots030184698v1o : Finset (Fin 13) := {0, 1, 2}

def g362 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,8), (5,4), (6,4), (7,4), (9,1), (9,13), (10,9), (11,9), (12,9)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
