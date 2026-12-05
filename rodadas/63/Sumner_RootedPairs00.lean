import Sumner_EqualScore

namespace SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,14), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,1), (11,10), (12,10), (13,10), (15,14)]

def g1 : Edges 15 := [(0,13), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (12,9), (14,13)]

def g2 : Edges 0 := []

def g3 : Edges 4 := [(0,1), (0,2), (0,3)]

def g4 : Edges 11 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9)]

theorem boundg3 : Universal (edge g3) 6 :=
  LeafCertificates.relabel g3 PortPilot.g40 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

def g5 : Edges 7 := [(0,5), (2,1), (3,1), (4,1), (6,5)]

theorem boundg5 : Universal (edge g5) 8 :=
  LeafCertificates.relabel g5 PortBatch.g655 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  combine_pieces g4 g3 g5 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg3) (by exact @boundg5) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 16 :=
  combine_pieces g1 g3 g4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 0 :=
  LeafCertificates.relabel g2 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g6 : Edges 3 := []

def g7 : Edges 11 := [(0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9)]

theorem boundg6 : Universal (edge g6) 3 :=
  LeafCertificates.relabel g6 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

def g8 : Edges 7 := [(0,5), (1,2), (1,3), (1,4), (6,5)]

theorem boundg8 : Universal (edge g8) 8 :=
  LeafCertificates.relabel g8 PortBatch.g652 ([5, 1, 0, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg7 : Universal (edge g7) 12 :=
  combine_pieces g7 g3 g8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg3) (by exact @boundg8) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g7 g2) (PortOrder.four_bounds g6 g2 g7 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg7) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g7 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case0 : Universal (edge g0) 30 :=
  SingleCatalog.equal_score ([g0p1] : List (Rule (edge g0))).get a0 15 true (by decide) (by decide) (by decide)

def g9 : Edges 16 := [(0,1), (0,14), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (13,10), (15,14)]

def g10 : Edges 15 := [(0,13), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,9), (12,9), (14,13)]

def g11 : Edges 11 := [(0,9), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9)]

def g12 : Edges 4 := [(1,0), (2,0), (3,0)]

theorem boundg12 : Universal (edge g12) 6 :=
  LeafCertificates.relabel g12 g3 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg3) (by decide)

theorem boundg11 : Universal (edge g11) 12 :=
  combine_pieces g11 g12 g5 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @boundg12) (by exact @boundg5) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 16 :=
  combine_pieces g10 g3 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg3) (by exact @boundg11) (by decide) (by decide)

def g9p1 : Rule (edge g9) :=
  labelled_rule g9 g10 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg10) (by exact @boundg2) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g9) :=
  PortOrder.labelled g9 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g4 g2) (PortOrder.four_bounds g6 g2 g4 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg4) (by exact @boundg2))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g4 g2) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g9) 30 :=
  SingleCatalog.equal_score ([g9p1] : List (Rule (edge g9))).get a1 15 true (by decide) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g9) :=
  PortOrder.labelled g9 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g4 g2) (PortOrder.four_bounds g6 g2 g4 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg4) (by exact @boundg2))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g4 g2) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g9) 30 :=
  SingleCatalog.equal_score ([g9p1] : List (Rule (edge g9))).get a2 15 true (by decide) (by decide) (by decide)

def g13 : Edges 16 := [(0,1), (0,14), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (13,10), (15,14)]

def g14 : Edges 15 := [(0,13), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,9), (12,9), (14,13)]

theorem boundg14 : Universal (edge g14) 16 :=
  combine_pieces g14 g12 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @boundg12) (by exact @boundg11) (by decide) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g14 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg14) (by exact @boundg2) (by decide) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g11 g2) (PortOrder.four_bounds g6 g2 g11 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg11) (by exact @boundg2))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g11 g2) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case3 : Universal (edge g13) 30 :=
  SingleCatalog.equal_score ([g13p1] : List (Rule (edge g13))).get a3 15 true (by decide) (by decide) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g11 g2) (PortOrder.four_bounds g6 g2 g11 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg11) (by exact @boundg2))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g11 g2) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case4 : Universal (edge g13) 30 :=
  SingleCatalog.equal_score ([g13p1] : List (Rule (edge g13))).get a4 15 true (by decide) (by decide) (by decide)

noncomputable def a5roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g11 g2) (PortOrder.four_bounds g6 g2 g11 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg11) (by exact @boundg2))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g11 g2) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case5 : Universal (edge g13) 30 :=
  SingleCatalog.equal_score ([g13p1] : List (Rule (edge g13))).get a5 15 true (by decide) (by decide) (by decide)

def g15 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,1), (11,10), (12,10), (13,10), (14,0), (14,15)]

def g16 : Edges 15 := [(1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (12,9), (13,0), (13,14)]

theorem boundg16 : Universal (edge g16) 16 :=
  LeafCertificates.relabel g16 g10 ([0, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 13, 14]).get true (by decide) (by decide) (by exact @boundg10) (by decide)

def g15p1 : Rule (edge g15) :=
  labelled_rule g15 g16 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg16) (by exact @boundg2) (by decide) (by decide)

def g17 : Edges 11 := [(1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (9,0), (9,10)]

theorem boundg17 : Universal (edge g17) 12 :=
  LeafCertificates.relabel g17 g11 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

noncomputable def a6roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g15) :=
  PortOrder.labelled g15 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g17 g2) (PortOrder.four_bounds g6 g2 g17 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg17) (by exact @boundg2))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g17 g2) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case6 : Universal (edge g15) 30 :=
  SingleCatalog.equal_score ([g15p1] : List (Rule (edge g15))).get a6 15 true (by decide) (by decide) (by decide)

def g18 : Edges 16 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (13,10), (14,0), (14,15)]

def g19 : Edges 15 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,9), (12,9), (13,0), (13,14)]

theorem boundg19 : Universal (edge g19) 16 :=
  LeafCertificates.relabel g19 g1 ([0, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14]).get true (by decide) (by decide) (by exact @boundg1) (by decide)

def g18p1 : Rule (edge g18) :=
  labelled_rule g18 g19 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg19) (by exact @boundg2) (by decide) (by decide)

def g20 : Edges 11 := [(1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,0), (9,10)]

theorem boundg20 : Universal (edge g20) 12 :=
  LeafCertificates.relabel g20 g4 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10]).get true (by decide) (by decide) (by exact @boundg4) (by decide)

noncomputable def a7roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g20 g2) (PortOrder.four_bounds g6 g2 g20 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg20) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g20 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case7 : Universal (edge g18) 30 :=
  SingleCatalog.equal_score ([g18p1] : List (Rule (edge g18))).get a7 15 true (by decide) (by decide) (by decide)

noncomputable def a8roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g18) :=
  PortOrder.labelled g18 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g20 g2) (PortOrder.four_bounds g6 g2 g20 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg20) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g20 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case8 : Universal (edge g18) 30 :=
  SingleCatalog.equal_score ([g18p1] : List (Rule (edge g18))).get a8 15 true (by decide) (by decide) (by decide)

def g21 : Edges 16 := [(0,1), (0,13), (2,1), (2,3), (2,4), (2,5), (6,1), (6,7), (6,8), (6,9), (10,1), (11,10), (12,10), (14,13), (15,13)]

def g22 : Edges 15 := [(0,12), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9), (13,12), (14,12)]

theorem boundg22 : Universal (edge g22) 16 :=
  LeafCertificates.relabel g22 g19 ([2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg19) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g22 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg22) (by exact @boundg2) (by decide) (by decide)

def g23 : Edges 2 := []

def g24 : Edges 12 := [(0,9), (1,2), (1,3), (1,4), (5,6), (5,7), (5,8), (10,9), (11,9)]

theorem boundg23 : Universal (edge g23) 2 :=
  LeafCertificates.relabel g23 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

def g25 : Edges 4 := [(0,1), (2,1), (3,1)]

def g26 : Edges 8 := [(0,1), (0,2), (0,3), (4,5), (4,6), (4,7)]

theorem boundg25 : Universal (edge g25) 6 :=
  LeafCertificates.relabel g25 g12 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg12) (by decide)

theorem boundg26 : Universal (edge g26) 10 :=
  LeafCertificates.relabel g26 PortBatch.g541 ([1, 0, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg541) (by decide)

theorem boundg24 : Universal (edge g24) 14 :=
  combine_pieces g24 g25 g26 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @boundg25) (by exact @boundg26) (by decide) (by decide)

noncomputable def a9roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g21) :=
  PortOrder.labelled g21 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g23 g2 g24 g2) (PortOrder.four_bounds g23 g2 g24 g2 (by exact @boundg23) (by exact @boundg2) (by exact @boundg24) (by exact @boundg2))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g21.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g2 g24 g2) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case9 : Universal (edge g21) 30 :=
  SingleCatalog.equal_score ([g21p1] : List (Rule (edge g21))).get a9 15 true (by decide) (by decide) (by decide)

def g27 : Edges 16 := [(0,1), (0,13), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (10,11), (10,12), (14,13), (15,13)]

def g28 : Edges 15 := [(0,12), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (9,10), (9,11), (13,12), (14,12)]

theorem boundg28 : Universal (edge g28) 16 :=
  LeafCertificates.relabel g28 g22 ([2, 12, 0, 13, 14, 5, 6, 7, 8, 9, 10, 11, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg22) (by decide)

def g27p1 : Rule (edge g27) :=
  labelled_rule g27 g28 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg28) (by exact @boundg2) (by decide) (by decide)

def g29 : Edges 11 := [(0,8), (1,2), (1,3), (1,4), (5,6), (5,7), (9,8), (10,8)]

theorem boundg29 : Universal (edge g29) 12 :=
  LeafCertificates.relabel g29 g20 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8]).get false (by decide) (by decide) (by exact @boundg20) (by decide)

noncomputable def a10roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g29 g2) (PortOrder.four_bounds g6 g2 g29 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg29) (by exact @boundg2))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g29 g2) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case10 : Universal (edge g27) 30 :=
  SingleCatalog.equal_score ([g27p1] : List (Rule (edge g27))).get a10 15 true (by decide) (by decide) (by decide)

def g30 : Edges 16 := [(0,1), (0,13), (2,1), (2,3), (2,4), (2,5), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (14,13), (15,13)]

def g31 : Edges 15 := [(0,12), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,9), (13,12), (14,12)]

theorem boundg31 : Universal (edge g31) 16 :=
  LeafCertificates.relabel g31 g16 ([6, 9, 10, 11, 12, 1, 2, 3, 4, 13, 0, 14, 5, 7, 8]).get true (by decide) (by decide) (by exact @boundg16) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g31 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg31) (by exact @boundg2) (by decide) (by decide)

def g32 : Edges 11 := [(0,8), (1,2), (1,3), (1,4), (6,5), (7,5), (9,8), (10,8)]

theorem boundg32 : Universal (edge g32) 12 :=
  LeafCertificates.relabel g32 g29 ([2, 8, 0, 9, 10, 5, 6, 7, 1, 3, 4]).get true (by decide) (by decide) (by exact @boundg29) (by decide)

noncomputable def a11roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g32 g2) (PortOrder.four_bounds g6 g2 g32 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg32) (by exact @boundg2))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g32 g2) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case11 : Universal (edge g30) 30 :=
  SingleCatalog.equal_score ([g30p1] : List (Rule (edge g30))).get a11 15 true (by decide) (by decide) (by decide)

def g33 : Edges 12 := [(0,9), (1,2), (1,3), (1,4), (6,5), (7,5), (8,5), (10,9), (11,9)]

theorem boundg33 : Universal (edge g33) 14 :=
  LeafCertificates.relabel g33 g24 ([6, 9, 0, 10, 11, 1, 2, 3, 4, 5, 7, 8]).get true (by decide) (by decide) (by exact @boundg24) (by decide)

noncomputable def a12roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 12 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 12)⟩, .inr ⟨(true,false),(2 : Fin 12)⟩, .inr ⟨(true,false),(3 : Fin 12)⟩, .inr ⟨(true,false),(4 : Fin 12)⟩, .inr ⟨(true,false),(5 : Fin 12)⟩, .inr ⟨(true,false),(6 : Fin 12)⟩, .inr ⟨(true,false),(7 : Fin 12)⟩, .inr ⟨(true,false),(8 : Fin 12)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(9 : Fin 12)⟩, .inr ⟨(true,false),(10 : Fin 12)⟩, .inr ⟨(true,false),(11 : Fin 12)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g30) :=
  PortOrder.labelled g30 (PortOrder.four 2 0 12 0) (PortOrder.four 2 0 14 0) (PortOrder.four 14 0 14 0)
    (PortOrder.forests g23 g2 g33 g2) (PortOrder.four_bounds g23 g2 g33 g2 (by exact @boundg23) (by exact @boundg2) (by exact @boundg33) (by exact @boundg2))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g2 g33 g2) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case12 : Universal (edge g30) 30 :=
  SingleCatalog.equal_score ([g30p1] : List (Rule (edge g30))).get a12 15 true (by decide) (by decide) (by decide)

def g34 : Edges 16 := [(0,1), (0,13), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (10,11), (10,12), (14,13), (15,13)]

def g35 : Edges 15 := [(0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (9,10), (9,11), (13,12), (14,12)]

def g36 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,4), (8,9), (8,10)]

theorem boundg36 : Universal (edge g36) 12 :=
  LeafCertificates.relabel g36 g7 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10]).get true (by decide) (by decide) (by exact @boundg7) (by decide)

theorem boundg35 : Universal (edge g35) 16 :=
  combine_pieces g35 g25 g36 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @boundg25) (by exact @boundg36) (by decide) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g35 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

def g37 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (5,6), (5,7), (9,8), (10,8)]

theorem boundg37 : Universal (edge g37) 12 :=
  LeafCertificates.relabel g37 g36 ([1, 4, 5, 6, 7, 8, 9, 10, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg36) (by decide)

noncomputable def a13roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g34) :=
  PortOrder.labelled g34 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g37 g2) (PortOrder.four_bounds g6 g2 g37 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg37) (by exact @boundg2))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g34.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g37 g2) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case13 : Universal (edge g34) 30 :=
  SingleCatalog.equal_score ([g34p1] : List (Rule (edge g34))).get a13 15 true (by decide) (by decide) (by decide)

noncomputable def a14roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g34) :=
  PortOrder.labelled g34 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g37 g2) (PortOrder.four_bounds g6 g2 g37 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg37) (by exact @boundg2))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g34.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g37 g2) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case14 : Universal (edge g34) 30 :=
  SingleCatalog.equal_score ([g34p1] : List (Rule (edge g34))).get a14 15 true (by decide) (by decide) (by decide)

def g38 : Edges 16 := [(0,1), (0,13), (2,1), (3,2), (4,2), (5,2), (6,1), (7,6), (8,6), (9,6), (10,1), (11,10), (12,10), (14,13), (15,13)]

def g39 : Edges 15 := [(0,12), (2,1), (3,1), (4,1), (6,5), (7,5), (8,5), (10,9), (11,9), (13,12), (14,12)]

theorem boundg39 : Universal (edge g39) 16 :=
  LeafCertificates.relabel g39 g14 ([10, 1, 2, 3, 4, 5, 6, 7, 8, 13, 0, 14, 9, 11, 12]).get false (by decide) (by decide) (by exact @boundg14) (by decide)

def g38p1 : Rule (edge g38) :=
  labelled_rule g38 g39 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg39) (by exact @boundg2) (by decide) (by decide)

def g40 : Edges 11 := [(0,8), (2,1), (3,1), (4,1), (6,5), (7,5), (9,8), (10,8)]

theorem boundg40 : Universal (edge g40) 12 :=
  LeafCertificates.relabel g40 g17 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8]).get true (by decide) (by decide) (by exact @boundg17) (by decide)

noncomputable def a15roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 3 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,false),(0 : Fin 3)⟩, .inr ⟨(false,false),(1 : Fin 3)⟩, .inr ⟨(false,false),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g38) :=
  PortOrder.labelled g38 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests g6 g2 g40 g2) (PortOrder.four_bounds g6 g2 g40 g2 (by exact @boundg6) (by exact @boundg2) (by exact @boundg40) (by exact @boundg2))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g2 g40 g2) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case15 : Universal (edge g38) 30 :=
  SingleCatalog.equal_score ([g38p1] : List (Rule (edge g38))).get a15 15 true (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00
