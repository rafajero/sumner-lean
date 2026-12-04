import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def a23roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g246 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (5,1), (5,6), (5,7), (5,8), (5,9), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a24roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g247 : Edges 16 := [(4,0), (4,5), (4,6), (4,7), (4,8), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g248 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,5), (4,6), (4,7), (4,8), (9,10), (9,11), (9,12), (9,13)]

def g249 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,14), (0,15), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g250 : Edges 12 := [(0,1), (0,2), (0,3), (0,4), (0,10), (0,11), (5,1), (5,6), (5,7), (5,8), (5,9)]

def g251 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,14), (0,15), (5,1), (5,6), (5,7), (5,8), (5,9)]

def g252 : Edges 18 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (0,17), (5,1), (5,6), (5,7), (5,8), (5,9), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a25roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 6 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩]).get

def g253 : Edges 17 := [(4,0), (4,5), (4,6), (4,7), (4,8), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g254 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,5), (4,6), (4,7), (4,8), (9,10), (9,11), (9,12), (9,13)]

def g255 : Edges 19 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (0,17), (0,18), (5,1), (5,6), (5,7), (5,8), (5,9), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a26roles : Fin 19 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩]).get

def g256 : Edges 18 := [(4,0), (4,5), (4,6), (4,7), (4,8), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g257 : Edges 18 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (4,5), (4,6), (4,7), (4,8), (9,10), (9,11), (9,12), (9,13)]

def g258 : Edges 20 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (0,17), (0,18), (0,19), (5,1), (5,6), (5,7), (5,8), (5,9), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a27roles : Fin 20 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 8 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

def g259 : Edges 19 := [(4,0), (4,5), (4,6), (4,7), (4,8), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g260 : Edges 19 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (0,18), (4,5), (4,6), (4,7), (4,8), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra030184666v1o : ℕ → ℕ
  | _ => 0

def label030184666v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inl (some 3), .inr 0, .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g261 : Edges 16 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g262 : Edges 13 := [(3,0), (3,4), (3,5), (3,6), (3,7), (8,0), (8,9), (8,10), (8,11), (8,12)]

def roots030184668v1o : Finset (Fin 13) := {0, 1, 2}

def g263 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,5), (4,6), (4,7), (4,8), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g264 : Edges 8 := [(0,1), (0,2), (3,4), (3,5), (3,6), (3,7)]

noncomputable def a28roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 8 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

def g265 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,5), (4,6), (4,7), (4,8), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g266 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,5), (4,6), (4,7), (4,8), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g267 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,1), (4,5), (4,6), (4,7), (4,8), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g268 : Edges 18 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (4,1), (4,5), (4,6), (4,7), (4,8), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g269 : Edges 19 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (0,18), (4,1), (4,5), (4,6), (4,7), (4,8), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g270 : Edges 20 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (0,18), (0,19), (4,1), (4,5), (4,6), (4,7), (4,8), (9,1), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra030184668v1o : ℕ → ℕ
  | _ => 0

def label030184668v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inr 0, .inr 1, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g271 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g272 : Edges 14 := [(4,0), (4,5), (4,6), (4,7), (8,4), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g273 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10)]

noncomputable def middle10grade : Fin 11 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g274 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,1)]

def g275 : Edges 10 := [(0,1), (0,2), (0,3), (4,0), (5,6), (5,7), (5,8), (5,9)]

def roots030184679v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g276 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,6), (5,7), (5,8), (9,5), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a29roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g277 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,6), (5,7), (5,8), (9,5), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a30roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g278 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (5,1), (5,6), (5,7), (5,8), (9,5), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a31roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g279 : Edges 16 := [(4,0), (4,5), (4,6), (4,7), (8,4), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g280 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,5), (4,6), (4,7), (8,4), (9,10), (9,11), (9,12), (9,13)]

def g281 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (0,13), (0,14), (8,1), (8,9), (8,10), (8,11), (8,12)]

def g282 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,14), (0,15), (5,1), (5,6), (5,7), (5,8), (9,5)]

def g283 : Edges 12 := [(0,1), (0,2), (0,3), (0,4), (0,10), (0,11), (5,1), (5,6), (5,7), (5,8), (9,5)]

def g284 : Edges 18 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (0,17), (5,1), (5,6), (5,7), (5,8), (9,5), (10,1), (10,11), (10,12), (10,13), (10,14)]

noncomputable def a32roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 6 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩]).get

def g285 : Edges 17 := [(4,0), (4,5), (4,6), (4,7), (8,4), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g286 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,5), (4,6), (4,7), (8,4), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra030184679v1o : ℕ → ℕ
  | _ => 0

def label030184679v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inl (some 3), .inr 0, .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g287 : Edges 14 := [(1,0), (1,2), (1,3), (1,4), (5,1), (9,0), (9,10), (9,11), (9,12), (9,13)]

def roots030184679v6o : Finset (Fin 14) := {0, 6, 7, 8}

def g288 : Edges 15 := [(0,1), (0,7), (0,8), (0,9), (2,1), (2,3), (2,4), (2,5), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

def g289 : Edges 16 := [(0,1), (0,7), (0,8), (0,9), (0,15), (2,1), (2,3), (2,4), (2,5), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

def g290 : Edges 17 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (2,1), (2,3), (2,4), (2,5), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

def g291 : Edges 18 := [(0,1), (0,7), (0,8), (0,9), (0,15), (0,16), (0,17), (2,1), (2,3), (2,4), (2,5), (6,2), (10,1), (10,11), (10,12), (10,13), (10,14)]

def prunedExtra030184679v6o : ℕ → ℕ
  | _ => 0

def label030184679v6o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inl (some 6), .inl (some 7), .inl (some 8), .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g292 : Edges 16 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (10,6), (11,0), (11,12), (11,13), (11,14), (11,15)]

def g293 : Edges 13 := [(3,0), (3,4), (3,5), (3,6), (7,3), (8,0), (8,9), (8,10), (8,11), (8,12)]

def roots030184681v1o : Finset (Fin 13) := {0, 1, 2}

def g294 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

noncomputable def a33roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g295 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g296 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g297 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

def g298 : Edges 18 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (0,17), (4,1), (4,5), (4,6), (4,7), (8,4), (9,1), (9,10), (9,11), (9,12), (9,13)]

def prunedExtra030184681v1o : ℕ → ℕ
  | _ => 0

def label030184681v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inl (some 1), .inl (some 2), .inr 0, .inr 1, .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g299 : Edges 14 := [(1,0), (1,2), (1,3), (4,1), (5,1), (9,0), (9,10), (9,11), (9,12), (9,13)]

def g300 : Edges 11 := [(1,0), (1,2), (1,3), (4,1), (5,1), (6,0), (6,7), (6,8), (6,9), (6,10)]

noncomputable def middle11grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]).get

def g301 : Edges 10 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

def g302 : Edges 6 := [(1,0), (1,2), (1,3), (4,1), (5,1)]

def g303 : Edges 10 := [(0,1), (0,2), (3,0), (4,0), (5,6), (5,7), (5,8), (5,9)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
