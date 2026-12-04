import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g188 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]

def roots030184650v6o : Finset (Fin 13) := {0, 6, 7}

def g189 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,4), (2,5), (2,6), (3,2), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g190 : Edges 12 := [(0,1), (0,5), (0,6), (7,1), (8,7), (9,7), (10,7), (11,7)]

def g191 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,4), (2,5), (2,6), (3,2), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a13roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g192 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,4), (2,5), (2,6), (3,2), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a14roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g193 : Edges 17 := [(0,1), (0,7), (0,8), (0,14), (0,15), (0,16), (2,1), (2,4), (2,5), (2,6), (3,2), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a15roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g194 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g195 : Edges 16 := [(0,6), (0,7), (0,13), (0,14), (0,15), (1,3), (1,4), (1,5), (2,1), (9,8), (10,8), (11,8), (12,8)]

def g196 : Edges 15 := [(0,1), (0,5), (0,6), (0,12), (0,13), (0,14), (7,1), (8,7), (9,7), (10,7), (11,7)]

def g197 : Edges 12 := [(0,1), (0,7), (0,8), (0,9), (0,10), (0,11), (2,1), (2,4), (2,5), (2,6), (3,2)]

noncomputable def middle9grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g198 : Edges 11 := [(1,0), (1,3), (1,4), (1,5), (2,1)]

def g199 : Edges 11 := [(0,6), (0,7), (0,8), (0,9), (0,10), (1,3), (1,4), (1,5), (2,1)]

def g200 : Edges 5 := [(0,2), (0,3), (0,4), (1,0)]

def prunedExtra030184650v6o : ℕ → ℕ
  | _ => 0

def label030184650v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g201 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,9), (6,10), (7,6), (8,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g202 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (1,5), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g203 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (7,6), (8,6), (9,6), (10,6)]

def g204 : Edges 10 := [(5,0), (6,5), (7,5), (8,5), (9,5)]

noncomputable def a16roles : Fin 11 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 4 0 5 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 4)⟩, .inr ⟨(false,false),(1 : Fin 4)⟩, .inr ⟨(false,false),(2 : Fin 4)⟩, .inr ⟨(false,false),(3 : Fin 4)⟩]).get

def roots030184652v6o : Finset (Fin 13) := {0, 6, 7}

def g205 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,3), (2,4), (2,5), (2,6), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g206 : Edges 13 := [(0,1), (0,6), (0,7), (8,1), (9,8), (10,8), (11,8), (12,8)]

def g207 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,3), (2,4), (2,5), (2,6), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g208 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (6,5), (7,5), (8,5), (9,5)]

noncomputable def a17roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g209 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,3), (2,4), (2,5), (2,6), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a18roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g210 : Edges 17 := [(0,1), (0,7), (0,8), (0,14), (0,15), (0,16), (2,1), (2,3), (2,4), (2,5), (2,6), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a19roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g211 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (1,5), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g212 : Edges 16 := [(0,6), (0,7), (0,13), (0,14), (0,15), (1,2), (1,3), (1,4), (1,5), (9,8), (10,8), (11,8), (12,8)]

def g213 : Edges 16 := [(0,1), (0,6), (0,7), (0,13), (0,14), (0,15), (8,1), (9,8), (10,8), (11,8), (12,8)]

def g214 : Edges 12 := [(0,1), (0,7), (0,8), (0,9), (0,10), (0,11), (2,1), (2,3), (2,4), (2,5), (2,6)]

def g215 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5)]

def g216 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (1,5)]

def g217 : Edges 18 := [(0,1), (0,7), (0,8), (0,14), (0,15), (0,16), (0,17), (2,1), (2,3), (2,4), (2,5), (2,6), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a20roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 6 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩]).get

def g218 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g219 : Edges 17 := [(0,6), (0,7), (0,13), (0,14), (0,15), (0,16), (1,2), (1,3), (1,4), (1,5), (9,8), (10,8), (11,8), (12,8)]

def g220 : Edges 19 := [(0,1), (0,7), (0,8), (0,14), (0,15), (0,16), (0,17), (0,18), (2,1), (2,3), (2,4), (2,5), (2,6), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a21roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩]).get

def g221 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (1,5), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g222 : Edges 18 := [(0,6), (0,7), (0,13), (0,14), (0,15), (0,16), (0,17), (1,2), (1,3), (1,4), (1,5), (9,8), (10,8), (11,8), (12,8)]

def prunedExtra030184652v6o : ℕ → ℕ
  | _ => 0

def label030184652v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g223 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (6,8), (6,9), (6,10), (7,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g224 : Edges 14 := [(4,0), (4,6), (4,7), (4,8), (5,4), (9,0), (10,9), (11,9), (12,9), (13,9)]

def roots030184658v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g225 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,7), (5,8), (5,9), (6,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g226 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,7), (5,8), (5,9), (6,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g227 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (5,1), (5,7), (5,8), (5,9), (6,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def prunedExtra030184658v1o : ℕ → ℕ
  | _ => 0

def label030184658v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inr 0, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g228 : Edges 14 := [(1,0), (1,3), (1,4), (1,5), (2,1), (9,0), (10,9), (11,9), (12,9), (13,9)]

def roots030184658v6o : Finset (Fin 14) := {0, 6, 7, 8}

def g229 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,4), (2,5), (2,6), (3,2), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g230 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,15), (2,1), (2,4), (2,5), (2,6), (3,2), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g231 : Edges 17 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (2,1), (2,4), (2,5), (2,6), (3,2), (10,1), (11,10), (12,10), (13,10), (14,10)]

def prunedExtra030184658v6o : ℕ → ℕ
  | _ => 0

def label030184658v6o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g232 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,8), (6,9), (6,10), (7,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g233 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (1,5), (9,0), (10,9), (11,9), (12,9), (13,9)]

def roots030184660v6o : Finset (Fin 14) := {0, 6, 7, 8}

def g234 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (2,5), (2,6), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g235 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,15), (2,1), (2,3), (2,4), (2,5), (2,6), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g236 : Edges 17 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (2,1), (2,3), (2,4), (2,5), (2,6), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g237 : Edges 18 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (0,17), (2,1), (2,3), (2,4), (2,5), (2,6), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g238 : Edges 19 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (0,17), (0,18), (2,1), (2,3), (2,4), (2,5), (2,6), (10,1), (11,10), (12,10), (13,10), (14,10)]

def prunedExtra030184660v6o : ℕ → ℕ
  | _ => 0

def label030184660v6o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g239 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g240 : Edges 14 := [(4,0), (4,5), (4,6), (4,7), (4,8), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g241 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (6,8), (6,9), (6,10)]

def g242 : Edges 10 := [(5,0), (5,6), (5,7), (5,8), (5,9)]

def roots030184666v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g243 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,6), (5,7), (5,8), (5,9), (10,1), (10,11), (10,12), (10,13), (10,14)]

def g244 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,6), (5,7), (5,8), (5,9)]

noncomputable def a22roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g245 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,6), (5,7), (5,8), (5,9), (10,1), (10,11), (10,12), (10,13), (10,14)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
