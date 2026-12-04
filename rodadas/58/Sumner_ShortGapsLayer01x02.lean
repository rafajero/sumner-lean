import Sumner_LeafGap

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g206 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (10,5), (11,5)]

def g207 : Edges 7 := [(0,1), (2,1), (3,2), (4,1), (5,0), (6,0)]

noncomputable def a33roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g208 : Edges 17 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12), (16,2)]

def g209 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (10,1)]

def g210 : Edges 6 := [(1,0), (1,2), (3,2), (4,2), (5,1)]

noncomputable def a34roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g211 : Edges 18 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12), (16,2), (17,2)]

def g212 : Edges 12 := [(1,0), (1,2), (3,2), (4,2), (5,6), (7,6), (8,7), (9,6), (10,1), (11,1)]

def g213 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,1), (6,1)]

noncomputable def a35roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g214 : Edges 17 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (7,16), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g215 : Edges 16 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,15), (7,6), (8,7), (9,6), (10,0), (10,11), (12,11), (13,12), (14,11)]

def g216 : Edges 5 := [(0,4), (1,0), (2,1), (3,0)]

def g217 : Edges 18 := [(1,0), (2,1), (2,3), (4,3), (5,3), (6,0), (6,7), (7,16), (7,17), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g218 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,6), (6,15), (6,16), (7,6), (8,7), (9,6), (10,11), (12,11), (13,12), (14,11)]

def g219 : Edges 12 := [(0,1), (1,10), (1,11), (2,1), (3,2), (4,1), (5,6), (7,6), (8,7), (9,6)]

def g220 : Edges 7 := [(0,1), (1,5), (1,6), (2,1), (3,2), (4,1)]

def g221 : Edges 3 := [(1,0)]

noncomputable def a36roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g222 : Edges 17 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12), (16,6)]

def g223 : Edges 16 := [(1,0), (2,1), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11), (15,5)]

def g224 : Edges 14 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4), (8,0), (8,9), (10,9), (10,11), (12,9), (13,3)]

noncomputable def middle16grade : Fin 14 → ℕ := ([12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g225 : Edges 13 := [(1,0), (2,3), (4,3), (4,5), (6,3), (7,8), (9,8), (9,10), (11,8), (12,2)]

def g226 : Edges 8 := [(1,0), (2,3), (4,3), (4,5), (6,3), (7,2)]

def g227 : Edges 13 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4), (9,8), (9,10), (11,8), (12,3)]

def g228 : Edges 9 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4), (8,3)]

noncomputable def middle17grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

def g229 : Edges 7 := [(1,0), (2,1), (4,3), (4,5), (6,3)]

def g230 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6), (7,8), (9,6)]

noncomputable def a37roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g231 : Edges 18 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12), (16,6), (17,6)]

def g232 : Edges 17 := [(1,0), (2,1), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11), (15,5), (16,5)]

def g233 : Edges 15 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4), (8,0), (8,9), (10,9), (10,11), (12,9), (13,3), (14,3)]

def g234 : Edges 15 := [(0,1), (0,3), (0,8), (1,2), (3,13), (3,14), (4,3), (4,5), (4,7), (6,5), (9,8), (9,10), (9,12), (11,10)]

noncomputable def middle18grade : Fin 15 → ℕ := ([0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g235 : Edges 14 := [(1,0), (2,3), (4,3), (4,5), (6,3), (7,8), (9,8), (9,10), (11,8), (12,2), (13,2)]

def g236 : Edges 9 := [(1,0), (2,3), (4,3), (4,5), (6,3), (7,2), (8,2)]

def g237 : Edges 14 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4), (9,8), (9,10), (11,8), (12,3), (13,3)]

def g238 : Edges 10 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4), (8,3), (9,3)]

def g239 : Edges 12 := [(1,0), (2,1), (4,3), (4,5), (6,3), (7,0), (7,8), (9,8), (9,10), (11,8)]

def g240 : Edges 8 := [(1,0), (2,1), (3,0), (3,4), (5,4), (5,6), (7,4)]

noncomputable def a38roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

def g241 : Edges 17 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (7,16), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g242 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,15), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (13,12), (14,11)]

def g243 : Edges 11 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (9,8), (10,7)]

def g245 : Edges 18 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (7,16), (7,17), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g246 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,6), (6,15), (6,16), (7,6), (7,8), (9,6), (10,11), (12,11), (13,12), (14,11)]

def g247 : Edges 10 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6), (8,7), (9,6)]

noncomputable def a39roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g248 : Edges 17 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12), (16,11)]

def g249 : Edges 11 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6), (8,7), (9,6), (10,5)]

noncomputable def a40roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g250 : Edges 18 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12), (16,11), (17,11)]

def g251 : Edges 12 := [(1,0), (2,1), (2,3), (2,4), (5,6), (7,6), (8,7), (9,6), (10,5), (11,5)]

noncomputable def a41roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g252 : Edges 17 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (7,16), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g253 : Edges 16 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,15), (7,6), (8,7), (9,6), (10,0), (10,11), (12,11), (13,12), (14,11)]

def g254 : Edges 18 := [(1,0), (2,1), (3,2), (3,4), (3,5), (6,0), (6,7), (7,16), (7,17), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g255 : Edges 17 := [(1,0), (2,1), (2,3), (2,4), (5,6), (6,15), (6,16), (7,6), (8,7), (9,6), (10,11), (12,11), (13,12), (14,11)]

noncomputable def a42roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g256 : Edges 17 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (7,16), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12)]

def g257 : Edges 10 := [(1,0), (2,1), (3,2), (4,2), (5,6), (7,6), (7,8), (9,6)]

noncomputable def a43roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g258 : Edges 17 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (7,16), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g259 : Edges 16 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,15), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (13,12), (14,11)]

def g260 : Edges 11 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (9,8), (10,7)]

def g261 : Edges 17 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (12,16), (13,12), (14,13), (15,12)]

def g262 : Edges 11 := [(1,0), (2,1), (3,2), (4,2), (5,6), (6,10), (7,6), (8,7), (9,6)]

def g263 : Edges 6 := [(0,1), (1,5), (2,1), (3,2), (4,1)]

noncomputable def a44roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g264 : Edges 17 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,0), (6,7), (7,16), (8,7), (9,8), (10,7), (11,0), (11,12), (13,12), (14,13), (15,12)]

def g265 : Edges 16 := [(1,0), (2,1), (3,2), (4,3), (5,3), (6,15), (7,6), (8,7), (9,6), (10,0), (10,11), (12,11), (13,12), (14,11)]

def g266 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (11,15), (13,12), (14,12), (16,1)]

def g267 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (5,6), (5,9), (7,6), (8,6), (10,0)]

noncomputable def a45roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g268 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (11,15), (13,12), (14,12), (16,1), (17,1)]

def g269 : Edges 12 := [(0,1), (2,1), (2,3), (2,4), (5,6), (5,9), (7,6), (8,6), (10,0), (11,0)]

noncomputable def a46roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 12 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g270 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (11,15), (13,12), (14,12), (16,6)]

def g271 : Edges 16 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (10,14), (12,11), (13,11), (15,5)]

def g272 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (6,10), (8,7), (9,7), (11,1)]

def g273 : Edges 10 := [(2,1), (2,3), (4,1), (5,0), (5,6), (5,9), (7,6), (8,6)]

def g276 : Edges 11 := [(1,0), (1,2), (4,2), (5,0), (5,6), (5,9), (7,6), (8,6), (10,1)]

def g277 : Edges 10 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,8), (6,5), (7,5), (9,1)]

noncomputable def middle19grade : Fin 10 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0]).get

def g278 : Edges 9 := [(0,1), (2,1), (3,4), (3,7), (5,4), (6,4), (8,0)]

def g279 : Edges 9 := [(1,0), (1,2), (3,2), (5,4), (6,4), (8,1)]

def g280 : Edges 6 := [(1,0), (1,2), (3,2), (5,1)]

def g281 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,6), (5,9), (7,6), (8,6)]

noncomputable def a47roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g282 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (11,15), (13,12), (14,12), (16,6), (17,6)]

def g283 : Edges 17 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (10,14), (12,11), (13,11), (15,5), (16,5)]

def g284 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (6,10), (8,7), (9,7), (11,1), (12,1)]

def g285 : Edges 12 := [(1,0), (1,2), (4,2), (5,0), (5,6), (5,9), (7,6), (8,6), (10,1), (11,1)]

def g286 : Edges 11 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,8), (6,5), (7,5), (9,1), (10,1)]

noncomputable def middle20grade : Fin 11 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g287 : Edges 10 := [(0,1), (2,1), (3,4), (3,7), (5,4), (6,4), (8,0), (9,0)]

def g288 : Edges 10 := [(1,0), (1,2), (3,2), (5,4), (6,4), (8,1), (9,1)]

def g289 : Edges 6 := [(1,0), (1,2), (3,2), (4,1), (5,1)]

noncomputable def a48roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

def g290 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (11,15), (13,12), (14,12), (16,11)]

def g291 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (5,6), (5,9), (7,6), (8,6), (10,5)]

def g292 : Edges 5 := [(0,1), (2,1), (2,3), (2,4)]

noncomputable def a49roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g293 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,0), (7,6), (7,8), (7,10), (9,8), (11,0), (11,12), (11,15), (13,12), (14,12), (16,1)]

def g294 : Edges 11 := [(0,1), (2,1), (2,3), (2,4), (6,5), (6,7), (6,9), (8,7), (10,0)]

def g295 : Edges 5 := [(1,0), (1,2), (1,4), (3,2)]

noncomputable def a50roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g296 : Edges 17 := [(0,1), (2,1), (2,3), (4,3), (4,5), (4,6), (7,1), (7,8), (7,11), (9,8), (10,8), (12,0), (12,13), (14,13), (14,15), (16,2)]

def g297 : Edges 11 := [(1,2), (3,2), (3,4), (3,5), (6,0), (6,7), (8,7), (8,9), (10,1)]

def g298 : Edges 5 := [(1,0), (1,2), (3,2), (3,4)]

noncomputable def a51roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g299 : Edges 17 := [(0,16), (1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (14,15)]

def g300 : Edges 16 := [(0,15), (1,0), (1,6), (2,3), (4,3), (5,3), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (13,14)]

def g301 : Edges 12 := [(0,11), (1,0), (1,2), (3,2), (3,4), (3,5), (6,2), (7,0), (7,8), (9,8), (9,10)]

def g302 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (5,1), (6,7), (8,7), (8,9)]

def g303 : Edges 11 := [(0,10), (1,0), (2,3), (2,4), (6,0), (6,7), (8,7), (8,9)]

def g304 : Edges 7 := [(0,6), (1,0), (2,0), (2,3), (4,3), (4,5)]

def g305 : Edges 4 := [(0,1), (0,2)]

def g306 : Edges 5 := [(1,2), (3,2), (3,4)]

def g307 : Edges 6 := [(0,5), (1,0), (2,0), (3,4)]

def g308 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,5)]

def g309 : Edges 4 := [(0,1), (2,1), (2,3)]

noncomputable def a52roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 10)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g310 : Edges 18 := [(0,16), (0,17), (1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (14,15)]

def g311 : Edges 17 := [(0,15), (0,16), (1,0), (1,6), (2,3), (4,3), (5,3), (7,6), (7,8), (7,9), (10,6), (11,0), (11,12), (13,12), (13,14)]

def g312 : Edges 13 := [(0,11), (0,12), (1,0), (1,2), (3,2), (3,4), (3,5), (6,2), (7,0), (7,8), (9,8), (9,10)]

def g313 : Edges 12 := [(0,10), (0,11), (1,0), (2,3), (2,4), (6,0), (6,7), (8,7), (8,9)]

def g314 : Edges 8 := [(0,6), (0,7), (1,0), (2,0), (2,3), (4,3), (4,5)]

def g315 : Edges 7 := [(0,5), (0,6), (1,0), (2,0), (3,4)]

def g317 : Edges 2 := [(0,1)]

noncomputable def a53roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 2) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 10)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g318 : Edges 17 := [(1,0), (1,2), (1,7), (2,16), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (14,15)]

def g319 : Edges 11 := [(0,10), (1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,5)]

noncomputable def a54roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 4 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

def g320 : Edges 18 := [(1,0), (1,2), (1,7), (2,16), (2,17), (3,2), (3,4), (5,4), (6,4), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (14,15)]

def g321 : Edges 12 := [(0,10), (0,11), (1,0), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (9,5)]

noncomputable def a55roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 4 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g322 : Edges 17 := [(1,0), (1,2), (1,7), (3,2), (3,4), (5,4), (6,4), (7,16), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (14,15)]

def g323 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,10), (6,5), (6,7), (6,8), (9,5)]

noncomputable def a56roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 4 0) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

def g324 : Edges 17 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (15,13), (16,12)]

def g325 : Edges 11 := [(1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,6)]

def g326 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]

noncomputable def a57roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

def g327 : Edges 18 := [(1,0), (1,2), (1,7), (2,3), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (15,13), (16,12), (17,12)]

def g328 : Edges 12 := [(1,2), (2,3), (2,4), (2,5), (6,0), (6,7), (8,7), (9,7), (10,6), (11,6)]

noncomputable def a58roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g329 : Edges 17 := [(0,1), (0,10), (0,15), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14), (16,2)]

noncomputable def middle21grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g330 : Edges 16 := [(0,9), (0,14), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (15,1)]

def g331 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

def g332 : Edges 9 := [(0,1), (2,1), (3,1), (4,1), (6,5), (6,7), (8,0)]

def g333 : Edges 6 := [(0,1), (2,1), (3,1), (4,1), (5,0)]

def g334 : Edges 3 := [(1,0), (1,2)]

def g335 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (15,1)]

def g336 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (9,1)]

def g337 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

def g338 : Edges 8 := [(2,1), (3,1), (4,1), (5,0), (6,5), (6,7)]

def g339 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,1)]

def g340 : Edges 7 := [(2,1), (3,1), (4,0), (5,4), (5,6)]

def g341 : Edges 4 := [(1,0), (2,1), (2,3)]

def g342 : Edges 8 := [(1,0), (1,2), (3,2), (4,0), (5,4), (5,6), (7,1)]

def g343 : Edges 6 := [(2,1), (3,0), (4,3), (4,5)]

def g344 : Edges 7 := [(1,0), (1,2), (3,2), (4,0), (6,1)]

def g345 : Edges 6 := [(1,0), (1,2), (3,2), (4,0), (5,1)]

def g348 : Edges 18 := [(0,1), (0,10), (0,15), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14), (16,2), (17,2)]

noncomputable def middle22grade : Fin 18 → ℕ := ([0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g349 : Edges 17 := [(0,9), (0,14), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (15,1), (16,1)]

def g350 : Edges 10 := [(0,1), (2,1), (3,1), (4,1), (6,5), (6,7), (8,0), (9,0)]

def g351 : Edges 7 := [(0,1), (2,1), (3,1), (4,1), (5,0), (6,0)]

def g352 : Edges 17 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (15,1), (16,1)]

def g353 : Edges 11 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (9,1), (10,1)]

def g354 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,1), (9,1)]

def g355 : Edges 9 := [(1,0), (1,2), (3,2), (4,0), (5,4), (5,6), (7,1), (8,1)]

def g356 : Edges 8 := [(1,0), (1,2), (3,0), (4,3), (4,5), (6,1), (7,1)]

def g357 : Edges 5 := [(2,0), (3,2), (3,4)]

def g358 : Edges 7 := [(1,0), (1,2), (3,0), (5,1), (6,1)]

def g359 : Edges 17 := [(0,1), (0,10), (0,15), (2,1), (2,3), (3,16), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14)]

noncomputable def middle23grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g360 : Edges 16 := [(0,9), (0,14), (1,2), (2,15), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g361 : Edges 9 := [(0,1), (1,8), (2,1), (3,1), (4,1), (6,5), (6,7)]

def g362 : Edges 6 := [(0,1), (1,5), (2,1), (3,1), (4,1)]

def g363 : Edges 16 := [(1,0), (1,2), (2,15), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g364 : Edges 10 := [(1,0), (1,2), (2,9), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8)]

def g365 : Edges 8 := [(1,0), (5,0), (6,5), (6,7)]

def g366 : Edges 5 := [(1,0), (2,0), (3,2), (3,4)]

def g367 : Edges 18 := [(0,1), (0,10), (0,15), (2,1), (2,3), (3,16), (3,17), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14)]

noncomputable def middle24grade : Fin 18 → ℕ := ([0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g368 : Edges 17 := [(0,9), (0,14), (1,2), (2,15), (2,16), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g369 : Edges 10 := [(0,1), (1,8), (1,9), (2,1), (3,1), (4,1), (6,5), (6,7)]

def g370 : Edges 7 := [(0,1), (1,5), (1,6), (2,1), (3,1), (4,1)]

def g371 : Edges 17 := [(1,0), (1,2), (2,15), (2,16), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g372 : Edges 11 := [(1,0), (1,2), (2,9), (2,10), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8)]

def g373 : Edges 17 := [(0,1), (0,10), (0,15), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (10,16), (11,10), (11,12), (11,13), (11,14)]

noncomputable def middle25grade : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g374 : Edges 16 := [(0,9), (0,14), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (9,15), (10,9), (10,11), (10,12), (10,13)]

def g375 : Edges 8 := [(0,1), (0,6), (1,7), (2,1), (2,3), (2,4), (2,5)]

def g376 : Edges 8 := [(0,1), (2,1), (3,1), (4,1), (6,5), (6,7)]

def g381 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (9,15), (10,9), (10,11), (10,12), (10,13)]

def g382 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8)]

def g383 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4)]

def g384 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (1,4)]

def g385 : Edges 18 := [(0,1), (0,10), (0,15), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (10,16), (10,17), (11,10), (11,12), (11,13), (11,14)]

def g386 : Edges 17 := [(0,9), (0,14), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (9,15), (9,16), (10,9), (10,11), (10,12), (10,13)]

def g387 : Edges 9 := [(0,1), (0,6), (1,7), (1,8), (2,1), (2,3), (2,4), (2,5)]

def g388 : Edges 10 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8)]

noncomputable def a59roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 2) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 10)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g389 : Edges 17 := [(0,1), (0,10), (0,15), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14), (16,11)]

noncomputable def middle26grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

def g390 : Edges 16 := [(0,9), (0,14), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (15,10)]

def g391 : Edges 8 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,2)]

def g392 : Edges 6 := [(0,1), (0,5)]

def g393 : Edges 7 := [(1,0), (1,2), (1,3), (1,4), (6,1)]

def g394 : Edges 16 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (15,10)]

def g395 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (10,16), (11,10), (11,12), (11,13), (11,14), (15,0)]

def g396 : Edges 16 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (9,15), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g397 : Edges 8 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,0)]

noncomputable def a60roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 6 8 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩]).get

noncomputable def a61roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 9 4 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 9)⟩, .inr ⟨(false,true),(1 : Fin 9)⟩, .inr ⟨(false,true),(2 : Fin 9)⟩, .inr ⟨(false,true),(3 : Fin 9)⟩, .inr ⟨(false,true),(4 : Fin 9)⟩, .inr ⟨(false,true),(5 : Fin 9)⟩, .inr ⟨(false,true),(6 : Fin 9)⟩, .inr ⟨(false,true),(7 : Fin 9)⟩, .inr ⟨(false,true),(8 : Fin 9)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g398 : Edges 4 := [(1,0), (2,0), (3,0)]

def g399 : Edges 11 := [(0,4), (2,1), (2,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,0)]

noncomputable def a62roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g400 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14), (15,0), (16,11)]

noncomputable def middle27grade : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]).get

def g401 : Edges 16 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (14,0), (15,10)]

def g402 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,0), (7,2)]

def g403 : Edges 16 := [(0,1), (0,9), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (14,0), (15,10)]

def g404 : Edges 12 := [(0,1), (0,5), (2,1), (3,2), (3,4), (6,5), (6,7), (6,8), (6,9), (10,0), (11,6)]

noncomputable def middle28grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

def g405 : Edges 10 := [(1,0), (2,1), (2,3), (5,4), (5,6), (5,7), (5,8), (9,5)]

def g406 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,1)]

def g407 : Edges 11 := [(0,1), (2,1), (3,2), (3,4), (5,6), (5,7), (5,8), (9,0), (10,5)]

def g408 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

def g409 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (5,0)]

def g412 : Edges 11 := [(0,1), (0,4), (2,1), (5,4), (5,6), (5,7), (5,8), (9,0), (10,5)]

def g413 : Edges 10 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (4,7), (8,0), (9,4)]

def g417 : Edges 17 := [(0,16), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13)]

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
