import Sumner_LeafGap

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def a112roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

def g612 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (11,16), (12,11), (12,13), (12,14), (12,15)]

def g613 : Edges 12 := [(1,0), (2,3), (2,4), (5,0), (5,6), (6,11), (7,6), (7,8), (7,9), (7,10)]

def g614 : Edges 9 := [(1,0), (2,0), (2,3), (3,8), (4,3), (4,5), (4,6), (4,7)]

noncomputable def a113roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g615 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (11,16), (11,17), (12,11), (12,13), (12,14), (12,15)]

def g616 : Edges 13 := [(1,0), (2,3), (2,4), (5,0), (5,6), (6,11), (6,12), (7,6), (7,8), (7,9), (7,10)]

def g617 : Edges 10 := [(1,0), (2,0), (2,3), (3,8), (3,9), (4,3), (4,5), (4,6), (4,7)]

noncomputable def a114roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g618 : Edges 17 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (12,14), (12,15), (16,12)]

def g619 : Edges 12 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (7,10), (11,7)]

def g620 : Edges 9 := [(1,0), (2,0), (2,3), (4,3), (4,5), (4,6), (4,7), (8,4)]

noncomputable def a115roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inr ⟨(true,false),(1 : Fin 12)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

def g621 : Edges 18 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (10,11), (12,11), (12,13), (12,14), (12,15), (16,12), (17,12)]

def g622 : Edges 13 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (7,9), (7,10), (11,7), (12,7)]

def g623 : Edges 10 := [(1,0), (2,0), (2,3), (4,3), (4,5), (4,6), (4,7), (8,4), (9,4)]

noncomputable def a116roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 13 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 13)⟩, .inr ⟨(true,false),(1 : Fin 13)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 13)⟩, .inr ⟨(true,false),(3 : Fin 13)⟩, .inr ⟨(true,false),(4 : Fin 13)⟩, .inr ⟨(true,false),(5 : Fin 13)⟩, .inr ⟨(true,false),(6 : Fin 13)⟩, .inr ⟨(true,false),(7 : Fin 13)⟩, .inr ⟨(true,false),(8 : Fin 13)⟩, .inr ⟨(true,false),(9 : Fin 13)⟩, .inr ⟨(true,false),(10 : Fin 13)⟩, .inr ⟨(true,false),(11 : Fin 13)⟩, .inr ⟨(true,false),(12 : Fin 13)⟩]).get

def g624 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,10), (16,0)]

def g625 : Edges 12 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,5), (11,0)]

def g626 : Edges 9 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0)]

noncomputable def a117roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g627 : Edges 17 := [(0,1), (0,10), (1,16), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,10)]

def g628 : Edges 12 := [(0,1), (0,5), (1,11), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,5)]

def g629 : Edges 9 := [(0,1), (0,2), (1,8), (3,2), (3,4), (3,5), (3,6), (7,2)]

noncomputable def a118roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g630 : Edges 18 := [(0,1), (0,10), (1,16), (1,17), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,10)]

def g631 : Edges 13 := [(0,1), (0,5), (1,11), (1,12), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,5)]

def g632 : Edges 10 := [(0,1), (0,2), (1,8), (1,9), (3,2), (3,4), (3,5), (3,6), (7,2)]

noncomputable def a119roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g633 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,7), (3,16), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,10)]

def g634 : Edges 16 := [(0,1), (2,1), (2,3), (2,7), (3,15), (4,3), (5,3), (6,3), (8,7), (9,7), (10,11), (10,12), (10,13)]

def g635 : Edges 11 := [(0,1), (2,1), (2,3), (2,7), (3,10), (4,3), (5,3), (6,3), (8,7), (9,7)]

def g636 : Edges 5 := [(0,1), (0,2), (0,3)]

def g637 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,3)]

noncomputable def middle40grade : Fin 11 → ℕ := ([0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

def g638 : Edges 10 := [(0,1), (2,9), (3,2), (4,2), (5,2), (7,6), (8,6)]

def g639 : Edges 5 := [(0,4), (1,0), (2,0), (3,0)]

def g640 : Edges 5 := [(0,1), (3,2), (4,2)]

def g641 : Edges 9 := [(0,1), (2,1), (2,6), (7,6), (8,6)]

def g642 : Edges 6 := [(0,1), (2,1), (2,3), (4,3), (5,3)]

def g643 : Edges 10 := [(1,2), (1,6), (2,9), (3,2), (4,2), (5,2), (7,6), (8,6)]

def g644 : Edges 11 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,5)]

noncomputable def a120roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 1) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g645 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,7), (3,16), (3,17), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,10)]

def g646 : Edges 17 := [(0,1), (2,1), (2,3), (2,7), (3,15), (3,16), (4,3), (5,3), (6,3), (8,7), (9,7), (10,11), (10,12), (10,13)]

def g647 : Edges 12 := [(0,1), (2,1), (2,3), (2,7), (3,10), (3,11), (4,3), (5,3), (6,3), (8,7), (9,7)]

def g648 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,3), (11,3)]

noncomputable def middle41grade : Fin 12 → ℕ := ([0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g649 : Edges 11 := [(0,1), (2,9), (2,10), (3,2), (4,2), (5,2), (7,6), (8,6)]

def g650 : Edges 6 := [(0,4), (0,5), (1,0), (2,0), (3,0)]

def g651 : Edges 11 := [(1,2), (1,6), (2,9), (2,10), (3,2), (4,2), (5,2), (7,6), (8,6)]

noncomputable def a121roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g652 : Edges 17 := [(0,1), (0,10), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,10), (16,11)]

def g653 : Edges 12 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,5), (11,6)]

def g654 : Edges 9 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,3)]

noncomputable def a122roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g655 : Edges 18 := [(0,1), (0,10), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (15,10), (16,11), (17,11)]

def g656 : Edges 13 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (10,5), (11,6), (12,6)]

def g657 : Edges 10 := [(0,1), (0,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,3), (9,3)]

noncomputable def a123roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g658 : Edges 17 := [(0,1), (0,10), (0,15), (1,16), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14)]

def g659 : Edges 12 := [(0,1), (0,5), (0,10), (1,11), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9)]

def g660 : Edges 9 := [(0,1), (0,2), (0,7), (1,8), (3,2), (3,4), (3,5), (3,6)]

noncomputable def a124roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g661 : Edges 18 := [(0,1), (0,10), (0,15), (1,16), (1,17), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14)]

def g662 : Edges 13 := [(0,1), (0,5), (0,10), (1,11), (1,12), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9)]

def g663 : Edges 10 := [(0,1), (0,2), (0,7), (1,8), (1,9), (3,2), (3,4), (3,5), (3,6)]

noncomputable def a125roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g664 : Edges 17 := [(0,1), (0,10), (0,15), (2,1), (2,3), (2,7), (3,16), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14)]

def g665 : Edges 16 := [(0,1), (0,14), (2,1), (2,3), (2,7), (3,15), (4,3), (5,3), (6,3), (8,7), (9,7), (10,11), (10,12), (10,13)]

def g666 : Edges 12 := [(0,1), (0,10), (2,1), (2,3), (2,7), (3,11), (4,3), (5,3), (6,3), (8,7), (9,7)]

def g667 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (7,8), (7,9), (10,0), (11,3)]

noncomputable def middle42grade : Fin 12 → ℕ := ([0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g668 : Edges 11 := [(0,1), (0,9), (2,10), (3,2), (4,2), (5,2), (7,6), (8,6)]

def g669 : Edges 6 := [(0,1), (0,5), (3,2), (4,2)]

def g670 : Edges 10 := [(0,1), (0,9), (2,1), (2,6), (7,6), (8,6)]

def g671 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (4,3), (5,3)]

def g673 : Edges 11 := [(0,9), (1,2), (1,6), (2,10), (3,2), (4,2), (5,2), (7,6), (8,6)]

def g674 : Edges 11 := [(0,1), (0,5), (0,10), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9)]

noncomputable def a126roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 1) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g675 : Edges 18 := [(0,1), (0,10), (0,15), (2,1), (2,3), (2,7), (3,16), (3,17), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14)]

def g676 : Edges 17 := [(0,9), (0,14), (1,2), (1,6), (2,15), (2,16), (3,2), (4,2), (5,2), (7,6), (8,6), (10,9), (10,11), (10,12), (10,13)]

noncomputable def a127roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 3 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

def g677 : Edges 17 := [(0,1), (0,10), (0,15), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (10,16), (11,10), (11,12), (11,13), (11,14)]

def g678 : Edges 12 := [(0,1), (0,5), (0,10), (3,2), (4,2), (5,11), (6,5), (6,7), (6,8), (6,9)]

def g679 : Edges 9 := [(0,1), (0,2), (0,7), (2,8), (3,2), (3,4), (3,5), (3,6)]

noncomputable def a128roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g680 : Edges 18 := [(0,1), (0,10), (0,15), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (10,16), (10,17), (11,10), (11,12), (11,13), (11,14)]

def g681 : Edges 13 := [(0,1), (0,5), (0,10), (3,2), (4,2), (5,11), (5,12), (6,5), (6,7), (6,8), (6,9)]

def g682 : Edges 10 := [(0,1), (0,2), (0,7), (2,8), (2,9), (3,2), (3,4), (3,5), (3,6)]

noncomputable def a129roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g683 : Edges 17 := [(0,1), (0,10), (0,15), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (16,11)]

def g684 : Edges 12 := [(0,1), (0,5), (0,10), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (11,6)]

def g685 : Edges 9 := [(0,1), (0,2), (0,7), (3,2), (3,4), (3,5), (3,6), (8,3)]

noncomputable def a130roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g686 : Edges 18 := [(0,1), (0,10), (0,15), (2,1), (2,3), (2,7), (4,3), (5,3), (6,3), (8,7), (9,7), (11,10), (11,12), (11,13), (11,14), (16,11), (17,11)]

def g687 : Edges 13 := [(0,1), (0,5), (0,10), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9), (11,6), (12,6)]

def g688 : Edges 10 := [(0,1), (0,2), (0,7), (3,2), (3,4), (3,5), (3,6), (8,3), (9,3)]

noncomputable def a131roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g689 : Edges 17 := [(0,16), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (6,2), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (15,13)]

def g690 : Edges 11 := [(0,10), (2,1), (2,3), (2,4), (5,1), (6,0), (6,7), (8,7), (9,7)]

noncomputable def a132roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩]).get

def g691 : Edges 18 := [(0,16), (0,17), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (6,2), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (15,13)]

def g692 : Edges 12 := [(0,10), (0,11), (2,1), (2,3), (2,4), (5,1), (6,0), (6,7), (8,7), (9,7)]

noncomputable def a133roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g693 : Edges 17 := [(1,0), (1,2), (1,7), (2,16), (3,2), (3,4), (3,5), (6,2), (8,7), (8,9), (8,10), (11,7), (12,0), (12,13), (14,13), (15,13)]

def g694 : Edges 16 := [(0,1), (0,6), (1,15), (2,1), (2,3), (2,4), (5,1), (7,6), (7,8), (7,9), (10,6), (11,12), (13,12), (14,12)]

def g695 : Edges 12 := [(0,1), (0,6), (1,11), (2,1), (2,3), (2,4), (5,1), (7,6), (7,8), (7,9), (10,6)]

def g696 : Edges 10 := [(0,5), (1,2), (1,3), (6,5), (6,7), (6,8), (9,5)]

def g698 : Edges 11 := [(0,1), (0,5), (1,10), (2,1), (2,3), (4,1), (6,5), (6,7), (6,8), (9,5)]

noncomputable def middle43grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]).get

def g699 : Edges 10 := [(0,9), (1,0), (1,2), (3,0), (5,4), (5,6), (5,7), (8,4)]

def g700 : Edges 5 := [(1,0), (1,2), (1,3), (4,0)]

def g701 : Edges 10 := [(0,1), (1,9), (2,1), (2,3), (4,1), (5,6), (5,7)]

def g702 : Edges 10 := [(2,1), (2,3), (2,4), (5,1), (6,0), (6,7), (8,7), (9,7)]

noncomputable def a134roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 1) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

def g703 : Edges 17 := [(1,0), (1,2), (1,6), (2,3), (4,3), (5,3), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12)]

def g704 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,8)]

noncomputable def a135roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g705 : Edges 18 := [(1,0), (1,2), (1,6), (2,3), (4,3), (5,3), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (17,12)]

def g706 : Edges 14 := [(1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,8), (13,8)]

noncomputable def a136roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g707 : Edges 17 := [(1,0), (1,2), (1,6), (2,3), (4,3), (5,3), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12)]

def g708 : Edges 13 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,8)]

noncomputable def a137roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g709 : Edges 18 := [(1,0), (1,2), (1,6), (2,3), (4,3), (5,3), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,12)]

def g710 : Edges 14 := [(1,2), (3,2), (4,2), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,8), (13,8)]

noncomputable def a138roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g711 : Edges 17 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12)]

def g712 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,8)]

noncomputable def a139roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g713 : Edges 18 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (8,6), (9,0), (9,10), (11,10), (12,0), (12,13), (12,14), (12,15), (16,12), (17,12)]

def g714 : Edges 14 := [(2,1), (2,3), (2,4), (5,0), (5,6), (7,6), (8,0), (8,9), (8,10), (8,11), (12,8), (13,8)]

noncomputable def a140roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g715 : Edges 17 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12)]

def g716 : Edges 13 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,8)]

noncomputable def a141roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 13)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g717 : Edges 18 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (8,6), (9,0), (10,9), (10,11), (12,0), (12,13), (12,14), (12,15), (16,12), (17,12)]

def g718 : Edges 14 := [(2,1), (2,3), (2,4), (5,0), (6,5), (6,7), (8,0), (8,9), (8,10), (8,11), (12,8), (13,8)]

noncomputable def a142roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 14)⟩, .inl false, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g719 : Edges 17 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,8), (10,7), (11,7), (12,0), (12,13), (13,16), (14,13), (14,15)]

def g720 : Edges 16 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,8), (10,7), (11,7), (12,15), (13,12), (13,14)]

def g721 : Edges 12 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,8), (10,7), (11,7)]

def g722 : Edges 4 := [(0,3), (1,0), (1,2)]

def g723 : Edges 5 := [(0,1), (1,4), (2,1), (2,3)]

def g724 : Edges 11 := [(1,0), (2,1), (3,2), (4,1), (5,1), (6,0), (7,6), (8,7), (9,6), (10,6)]

def g725 : Edges 18 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,8), (10,7), (11,7), (12,0), (12,13), (13,16), (13,17), (14,13), (14,15)]

def g726 : Edges 17 := [(0,1), (2,1), (3,2), (4,3), (5,2), (6,2), (7,1), (8,7), (9,8), (10,7), (11,7), (12,15), (12,16), (13,12), (13,14)]

def g727 : Edges 6 := [(0,1), (1,4), (1,5), (2,1), (2,3)]

def g728 : Edges 17 := [(0,1), (0,9), (0,12), (2,1), (2,3), (4,3), (5,1), (5,6), (5,7), (5,8), (10,9), (10,11), (13,12), (14,12), (15,12), (16,5)]

def g729 : Edges 13 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,4)]

noncomputable def a143roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g730 : Edges 18 := [(0,1), (0,9), (0,12), (2,1), (2,3), (4,3), (5,1), (5,6), (5,7), (5,8), (10,9), (10,11), (13,12), (14,12), (15,12), (16,5), (17,5)]

def g731 : Edges 14 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,4), (13,4)]

noncomputable def a144roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g732 : Edges 17 := [(0,1), (0,9), (0,12), (2,1), (3,2), (3,4), (5,1), (5,6), (5,7), (5,8), (9,10), (11,10), (13,12), (14,12), (15,12), (16,5)]

def g733 : Edges 16 := [(0,8), (0,11), (2,1), (2,3), (4,5), (4,6), (4,7), (8,9), (10,9), (12,11), (13,11), (14,11), (15,4)]

def g734 : Edges 8 := [(0,1), (0,4), (1,2), (3,2), (5,4), (6,4), (7,4)]

def g735 : Edges 8 := [(1,0), (1,2), (3,4), (3,5), (3,6), (7,3)]

def g736 : Edges 13 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,4)]

noncomputable def a145roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 0 2) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g737 : Edges 17 := [(0,1), (0,9), (0,12), (2,1), (3,2), (3,4), (5,1), (5,6), (5,7), (5,8), (10,9), (10,11), (13,12), (14,12), (15,12), (16,5)]

noncomputable def a146roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g738 : Edges 18 := [(0,1), (0,9), (0,12), (2,1), (3,2), (3,4), (5,1), (5,6), (5,7), (5,8), (10,9), (10,11), (13,12), (14,12), (15,12), (16,5), (17,5)]

def g739 : Edges 14 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (9,8), (10,8), (11,8), (12,4), (13,4)]

noncomputable def a147roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 14 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 14)⟩, .inr ⟨(false,true),(1 : Fin 14)⟩, .inr ⟨(false,true),(2 : Fin 14)⟩, .inr ⟨(false,true),(3 : Fin 14)⟩, .inr ⟨(false,true),(4 : Fin 14)⟩, .inr ⟨(false,true),(5 : Fin 14)⟩, .inr ⟨(false,true),(6 : Fin 14)⟩, .inr ⟨(false,true),(7 : Fin 14)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 14)⟩, .inr ⟨(false,true),(9 : Fin 14)⟩, .inr ⟨(false,true),(10 : Fin 14)⟩, .inr ⟨(false,true),(11 : Fin 14)⟩, .inr ⟨(false,true),(12 : Fin 14)⟩, .inr ⟨(false,true),(13 : Fin 14)⟩]).get

def g740 : Edges 17 := [(0,1), (0,9), (0,12), (2,1), (3,2), (3,4), (5,1), (5,6), (5,7), (5,8), (10,9), (10,11), (12,16), (13,12), (14,12), (15,12)]

def g741 : Edges 13 := [(1,0), (2,1), (2,3), (4,0), (4,5), (4,6), (4,7), (8,12), (9,8), (10,8), (11,8)]

noncomputable def a148roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 2 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

def g742 : Edges 17 := [(0,1), (0,9), (0,13), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,9), (14,13), (15,13), (16,2)]

def g743 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (9,8), (10,8), (11,1)]

noncomputable def a149roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩]).get

def g744 : Edges 18 := [(0,1), (0,9), (0,13), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (10,9), (11,9), (12,9), (14,13), (15,13), (16,2), (17,2)]

def g745 : Edges 13 := [(1,0), (1,2), (1,3), (1,4), (5,0), (5,6), (5,7), (9,8), (10,8), (11,1), (12,1)]

noncomputable def a150roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 13 3 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 13)⟩, .inr ⟨(false,true),(1 : Fin 13)⟩, .inr ⟨(false,true),(2 : Fin 13)⟩, .inr ⟨(false,true),(3 : Fin 13)⟩, .inr ⟨(false,true),(4 : Fin 13)⟩, .inr ⟨(false,true),(5 : Fin 13)⟩, .inr ⟨(false,true),(6 : Fin 13)⟩, .inr ⟨(false,true),(7 : Fin 13)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 3)⟩, .inr ⟨(false,true),(8 : Fin 13)⟩, .inr ⟨(false,true),(9 : Fin 13)⟩, .inr ⟨(false,true),(10 : Fin 13)⟩, .inr ⟨(false,true),(11 : Fin 13)⟩, .inr ⟨(false,true),(12 : Fin 13)⟩]).get

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
