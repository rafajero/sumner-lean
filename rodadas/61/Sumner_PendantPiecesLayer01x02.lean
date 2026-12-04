import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def middle3grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

def g65 : Edges 13 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,7), (6,8), (6,9), (6,10)]

def g66 : Edges 6 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

def g67 : Edges 9 := [(0,1), (0,7), (0,8), (2,1), (3,2), (4,2), (5,2), (6,2)]

def g68 : Edges 8 := [(1,0), (2,1), (3,1), (4,1), (5,1)]

def g69 : Edges 4 := [(0,1), (0,2), (0,3)]

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 5 2) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩]).get

def prunedExtra329254970v0i : ℕ → ℕ
  | _ => 0

def label329254970v0i : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl none, .inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inr 0, .inr 1]).get

def g70 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13), (15,0)]

def g71 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5), (7,13), (8,7), (8,9), (8,10), (8,11), (8,12)]

def g72 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,5)]

def roots028385209v0o : Finset (Fin 14) := {0, 7}

def g73 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13)]

def g74 : Edges 16 := [(0,1), (0,8), (0,15), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13)]

def g75 : Edges 17 := [(0,1), (0,8), (0,15), (0,16), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13)]

def g76 : Edges 18 := [(0,1), (0,8), (0,15), (0,16), (0,17), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13)]

def g77 : Edges 19 := [(0,1), (0,8), (0,15), (0,16), (0,17), (0,18), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra028385209v0o : ℕ → ℕ
  | _ => 0

def label028385209v0o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl none, .inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13), .inr 0]).get

def g78 : Edges 16 := [(0,1), (0,8), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9), (15,0)]

def g79 : Edges 14 := [(0,1), (0,3), (0,4), (0,5), (0,6), (2,1), (7,8), (7,10), (7,11), (7,12), (7,13), (9,8)]

def g80 : Edges 7 := [(0,1), (0,3), (0,4), (0,5), (0,6), (2,1)]

def g81 : Edges 6 := [(1,0)]

def roots029982737v0o : Finset (Fin 14) := {0, 7}

def g82 : Edges 15 := [(0,1), (0,8), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9)]

def g83 : Edges 16 := [(0,1), (0,8), (0,15), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9)]

def g84 : Edges 17 := [(0,1), (0,8), (0,15), (0,16), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9)]

def g85 : Edges 18 := [(0,1), (0,8), (0,15), (0,16), (0,17), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9)]

def g86 : Edges 19 := [(0,1), (0,8), (0,15), (0,16), (0,17), (0,18), (1,2), (1,4), (1,5), (1,6), (1,7), (3,2), (8,9), (8,11), (8,12), (8,13), (8,14), (10,9)]

def prunedExtra029982737v0o : ℕ → ℕ
  | _ => 0

def label029982737v0o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl none, .inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13), .inr 0]).get

def g87 : Edges 16 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g88 : Edges 13 := [(3,0), (4,3), (5,3), (6,3), (7,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g89 : Edges 11 := [(1,0), (2,1), (3,1), (4,1), (5,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g90 : Edges 10 := [(1,0), (2,1), (3,1), (4,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g91 : Edges 9 := [(1,0), (2,1), (3,1), (4,0), (5,4), (6,4), (7,4), (8,4)]

def roots030184618v1o : Finset (Fin 13) := {0, 1, 2}

def g92 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (5,4), (6,4), (7,4), (8,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g93 : Edges 9 := [(0,1), (0,2), (0,3), (4,1), (5,4), (6,4), (7,4), (8,4)]

def g94 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (5,4), (6,4), (7,4), (8,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g95 : Edges 10 := [(1,0), (2,0), (3,0), (4,0), (6,5), (7,5), (8,5), (9,5)]

noncomputable def a2roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g96 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (5,4), (6,4), (7,4), (8,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g97 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,1), (5,4), (6,4), (7,4), (8,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g98 : Edges 5 := []

noncomputable def a4roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g99 : Edges 16 := [(3,0), (4,3), (5,3), (6,3), (7,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g100 : Edges 16 := [(0,1), (0,2), (0,13), (0,14), (0,15), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,8), (12,8)]

def g101 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]

def g102 : Edges 12 := [(0,1), (0,2), (0,3), (0,9), (0,10), (0,11), (4,1), (5,4), (6,4), (7,4), (8,4)]

noncomputable def middle4grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g103 : Edges 11 := [(3,0), (4,3), (5,3), (6,3), (7,3)]

def g104 : Edges 11 := [(0,1), (0,2), (0,8), (0,9), (0,10), (4,3), (5,3), (6,3), (7,3)]

def g105 : Edges 18 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (4,1), (5,4), (6,4), (7,4), (8,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g106 : Edges 6 := []

noncomputable def a5roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 6 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩]).get

def g107 : Edges 17 := [(3,0), (4,3), (5,3), (6,3), (7,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g108 : Edges 17 := [(0,1), (0,2), (0,13), (0,14), (0,15), (0,16), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,8), (12,8)]

def g109 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6)]

def g110 : Edges 19 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (0,18), (4,1), (5,4), (6,4), (7,4), (8,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g111 : Edges 7 := []

noncomputable def a6roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩]).get

def g112 : Edges 18 := [(3,0), (4,3), (5,3), (6,3), (7,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g113 : Edges 18 := [(0,1), (0,2), (0,13), (0,14), (0,15), (0,16), (0,17), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,8), (12,8)]

def g114 : Edges 8 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7)]

def g115 : Edges 20 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (0,18), (0,19), (4,1), (5,4), (6,4), (7,4), (8,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g116 : Edges 8 := []

noncomputable def a7roles : Fin 20 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 8 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

def g117 : Edges 19 := [(3,0), (4,3), (5,3), (6,3), (7,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g118 : Edges 19 := [(0,1), (0,2), (0,13), (0,14), (0,15), (0,16), (0,17), (0,18), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (11,8), (12,8)]

def g119 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8)]

def prunedExtra030184618v1o : ℕ → ℕ
  | _ => 0

def label030184618v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inr 0, .inr 1, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g120 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (7,6), (8,6), (9,6), (10,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g121 : Edges 14 := [(4,0), (5,4), (6,4), (7,4), (8,4), (9,0), (10,9), (11,9), (12,9), (13,9)]

def roots030184620v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g122 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (6,5), (7,5), (8,5), (9,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g123 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (6,5), (7,5), (8,5), (9,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g124 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (5,1), (6,5), (7,5), (8,5), (9,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g125 : Edges 18 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (0,17), (5,1), (6,5), (7,5), (8,5), (9,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g126 : Edges 19 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (0,17), (0,18), (5,1), (6,5), (7,5), (8,5), (9,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g127 : Edges 20 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (0,17), (0,18), (0,19), (5,1), (6,5), (7,5), (8,5), (9,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def prunedExtra030184620v1o : ℕ → ℕ
  | _ => 0

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
