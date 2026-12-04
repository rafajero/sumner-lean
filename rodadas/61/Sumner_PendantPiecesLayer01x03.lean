import Sumner_PendantLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def label030184620v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inr 0, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g128 : Edges 16 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,10), (7,6), (8,6), (9,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g129 : Edges 13 := [(3,0), (3,7), (4,3), (5,3), (6,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g130 : Edges 11 := [(1,0), (1,5), (2,1), (3,1), (4,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

noncomputable def middle5grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g131 : Edges 10 := [(0,4), (1,0), (2,0), (3,0), (6,5), (7,5), (8,5), (9,5)]

def g132 : Edges 5 := [(0,4), (1,0), (2,0), (3,0)]

def g133 : Edges 7 := [(2,0), (3,2), (4,2), (5,2), (6,2)]

def g134 : Edges 10 := [(1,0), (1,4), (2,1), (3,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g135 : Edges 5 := [(1,0), (1,4), (2,1), (3,1)]

def g136 : Edges 9 := [(1,0), (1,4), (2,1), (3,1), (5,0), (6,5), (7,5), (8,5)]

def roots030184635v1o : Finset (Fin 13) := {0, 1, 2}

def g137 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,8), (5,4), (6,4), (7,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g138 : Edges 13 := [(0,1), (0,2), (3,7), (4,3), (5,3), (6,3), (9,8), (10,8), (11,8), (12,8)]

def g139 : Edges 8 := [(0,1), (0,2), (3,7), (4,3), (5,3), (6,3)]

def g140 : Edges 9 := [(0,1), (0,2), (0,3), (4,1), (4,8), (5,4), (6,4), (7,4)]

def g141 : Edges 8 := [(3,0), (3,7), (4,3), (5,3), (6,3)]

def g142 : Edges 6 := [(1,0), (1,5), (2,1), (3,1), (4,1)]

def g143 : Edges 5 := [(0,1), (0,2), (0,3)]

def g144 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,8), (5,4), (6,4), (7,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a8roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g145 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,8), (5,4), (6,4), (7,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def g146 : Edges 17 := [(0,1), (0,2), (0,3), (0,14), (0,15), (0,16), (4,1), (4,8), (5,4), (6,4), (7,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a10roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

def g147 : Edges 16 := [(3,0), (3,7), (4,3), (5,3), (6,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g148 : Edges 16 := [(0,1), (0,2), (0,13), (0,14), (0,15), (3,7), (4,3), (5,3), (6,3), (9,8), (10,8), (11,8), (12,8)]

def g149 : Edges 13 := [(0,1), (0,2), (0,3), (0,10), (0,11), (0,12), (5,1), (6,5), (7,5), (8,5), (9,5)]

def g150 : Edges 12 := [(0,1), (0,2), (0,3), (0,9), (0,10), (0,11), (4,1), (4,8), (5,4), (6,4), (7,4)]

noncomputable def middle6grade : Fin 12 → ℕ := ([10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g151 : Edges 11 := [(3,0), (3,7), (4,3), (5,3), (6,3)]

def g152 : Edges 11 := [(0,1), (0,2), (0,8), (0,9), (0,10), (3,7), (4,3), (5,3), (6,3)]

def prunedExtra030184635v1o : ℕ → ℕ
  | _ => 0

def label030184635v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inr 0, .inr 1, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g153 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (6,10), (7,6), (8,6), (9,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g154 : Edges 14 := [(4,0), (4,8), (5,4), (6,4), (7,4), (9,0), (10,9), (11,9), (12,9), (13,9)]

def roots030184637v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g155 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,9), (6,5), (7,5), (8,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g156 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,9), (6,5), (7,5), (8,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g157 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,15), (0,16), (5,1), (5,9), (6,5), (7,5), (8,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def prunedExtra030184637v1o : ℕ → ℕ
  | _ => 0

def label030184637v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inr 0, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g158 : Edges 16 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (6,9), (6,10), (7,6), (8,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g159 : Edges 13 := [(3,0), (3,6), (3,7), (4,3), (5,3), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g160 : Edges 11 := [(1,0), (1,4), (1,5), (2,1), (3,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

noncomputable def middle7grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g161 : Edges 8 := [(3,0), (4,3), (5,3), (6,3), (7,3)]

def g162 : Edges 10 := [(0,3), (0,4), (1,0), (2,0), (6,5), (7,5), (8,5), (9,5)]

def g163 : Edges 5 := [(0,3), (0,4), (1,0), (2,0)]

def g164 : Edges 10 := [(1,0), (1,3), (1,4), (2,1), (5,0), (6,5), (7,5), (8,5), (9,5)]

def g165 : Edges 5 := [(1,0), (1,3), (1,4), (2,1)]

def g166 : Edges 9 := [(1,0), (1,2), (1,3), (4,0), (5,4), (6,4), (7,4), (8,4)]

def roots030184648v1o : Finset (Fin 13) := {0, 1, 2}

def g167 : Edges 14 := [(0,1), (0,2), (0,3), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g168 : Edges 13 := [(0,1), (0,2), (3,6), (3,7), (4,3), (5,3), (9,8), (10,8), (11,8), (12,8)]

def g169 : Edges 8 := [(0,1), (0,2), (3,6), (3,7), (4,3), (5,3)]

def g170 : Edges 9 := [(0,1), (0,2), (0,3), (4,1), (4,7), (4,8), (5,4), (6,4)]

def g171 : Edges 6 := [(0,1), (0,2), (0,3)]

def g172 : Edges 8 := [(3,0), (3,6), (3,7), (4,3), (5,3)]

def g173 : Edges 15 := [(0,1), (0,2), (0,3), (0,14), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a11roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩]).get

def g174 : Edges 16 := [(0,1), (0,2), (0,3), (0,14), (0,15), (4,1), (4,7), (4,8), (5,4), (6,4), (9,1), (10,9), (11,9), (12,9), (13,9)]

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

def prunedExtra030184648v1o : ℕ → ℕ
  | _ => 0

def label030184648v1o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl none, .inr 0, .inr 1, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g175 : Edges 13 := [(1,0), (1,4), (1,5), (2,1), (3,1), (8,0), (9,8), (10,8), (11,8), (12,8)]

def roots030184648v6o : Finset (Fin 13) := {0, 6, 7}

def g176 : Edges 14 := [(0,1), (0,7), (0,8), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g177 : Edges 15 := [(0,1), (0,7), (0,8), (0,14), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (10,9), (11,9), (12,9), (13,9)]

def g178 : Edges 16 := [(0,1), (0,7), (0,8), (0,14), (0,15), (2,1), (2,5), (2,6), (3,2), (4,2), (9,1), (10,9), (11,9), (12,9), (13,9)]

def prunedExtra030184648v6o : ℕ → ℕ
  | _ => 0

def label030184648v6o : Fin 16 → Option (Fin 13) ⊕ Fin 2 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl none, .inr 0, .inr 1, .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12)]).get

def g179 : Edges 16 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (6,9), (6,10), (7,6), (8,6), (11,0), (12,11), (13,11), (14,11), (15,11)]

def g180 : Edges 14 := [(4,0), (4,7), (4,8), (5,4), (6,4), (9,0), (10,9), (11,9), (12,9), (13,9)]

def roots030184650v1o : Finset (Fin 14) := {0, 1, 2, 3}

def g181 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,1), (5,8), (5,9), (6,5), (7,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def g182 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,15), (5,1), (5,8), (5,9), (6,5), (7,5), (10,1), (11,10), (12,10), (13,10), (14,10)]

def prunedExtra030184650v1o : ℕ → ℕ
  | _ => 0

def label030184650v1o : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl none, .inr 0, .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get

def g183 : Edges 13 := [(1,0), (1,3), (1,4), (1,5), (2,1), (8,0), (9,8), (10,8), (11,8), (12,8)]

def g184 : Edges 11 := [(1,0), (1,3), (1,4), (1,5), (2,1), (6,0), (7,6), (8,6), (9,6), (10,6)]

noncomputable def middle8grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g185 : Edges 9 := [(4,0), (5,4), (6,4), (7,4), (8,4)]

def g186 : Edges 10 := [(0,2), (0,3), (0,4), (1,0), (6,5), (7,5), (8,5), (9,5)]

def g187 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (5,0), (6,5), (7,5), (8,5), (9,5)]

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases
