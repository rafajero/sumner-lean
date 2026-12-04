import Sumner_PortBatchEntry
import Sumner_PortPilot

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (3,7), (8,2), (8,9), (8,10), (11,0), (11,12), (13,12), (13,14), (15,12)]

def g1 : Edges 0 := []

def g2 : Edges 4 := []

def g3 : Edges 10 := [(1,0), (2,3), (2,4), (5,0), (5,6), (7,6), (7,8), (9,6)]

theorem boundg1 : Universal (edge g1) 0 :=
  linear g1 ([]).get (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  linear g2 ([0, 1, 2, 3]).get (by decide) (by decide)

def g4 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3)]

def g5 : Edges 3 := [(0,1), (0,2)]

def g6 : Edges 6 := [(1,0), (3,2), (3,4), (5,2)]

def g7 : Edges 2 := [(1,0)]

def g8 : Edges 4 := [(1,0), (1,2), (3,0)]

theorem boundg7 : Universal (edge g7) 2 :=
  linear g7 ([1, 0]).get (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 4 :=
  PortSmall.certified g8 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([3, 0, 1, 2]).get, ([0, 3, 1, 2]).get, ([1, 0, 2, 3]).get, ([2, 1, 3, 0]).get, ([3, 2, 0, 1]).get] (by decide) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  combine_pieces g6 g7 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3]).get
    2 4 (by exact @boundg7) (by exact @boundg8) (by decide) (by decide)

def g4p2 : Rule (edge g4) :=
  labelled_rule g4 g1 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg6) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 12 :=
  by_window ([g4p2] : List (Rule (edge g4))).get 12 0 6 (by decide) (by decide)

def g9 : Edges 2 := []

theorem boundg9 : Universal (edge g9) 2 :=
  linear g9 ([0, 1]).get (by decide) (by decide)

def g5p0 : Rule (edge g5) :=
  labelled_rule g5 g1 g9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg1) (by exact @boundg9) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 4 :=
  by_window ([g5p0] : List (Rule (edge g5))).get 4 0 2 (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 12 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case013945478 : Universal (edge g0) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g0))).get ([a0] : List (PortOrder.Rule (edge g0))).get 30 15 (by decide) (by decide) (by decide)

def g10 : Edges 10 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,1), (7,8), (7,9)]

noncomputable def roles013945478 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record013945478 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g8 g10 g1) p)) ((PortOrder.four 0 4 14 0) p)) : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 14 14 0) (PortOrder.forests g1 g8 g10 g1) body roles013945478 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g10 g1) p)) (roles013945478 e.1) (roles013945478 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry013945478 : PortOrder.Entry where
  id := "c16-013945478"
  tree := g0
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 14 0)
  pieces := (PortOrder.forests g1 g8 g10 g1)
  marked := fun body => PortOrder.on_balanced_arc (record013945478 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 14 0) p ≤ 14; decide)
  universal := by exact @case013945478

def g11 : Edges 16 := [(0,1), (0,11), (2,1), (2,3), (2,8), (4,3), (5,3), (6,3), (7,3), (9,8), (10,8), (12,11), (12,13), (12,14), (15,11)]

def g12 : Edges 10 := [(0,1), (0,5), (3,2), (4,2), (6,5), (6,7), (6,8), (9,5)]

def g13 : Edges 7 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,2)]

def g14 : Edges 3 := [(1,0), (2,0)]

def g15 : Edges 6 := [(0,1), (0,2), (5,2)]

def g16 : Edges 4 := [(0,1), (0,2), (3,2)]

theorem boundg16 : Universal (edge g16) 4 :=
  PortSmall.certified g16 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([0, 1, 3, 2]).get, ([0, 2, 1, 3]).get, ([1, 3, 2, 0]).get, ([2, 0, 3, 1]).get, ([3, 1, 0, 2]).get] (by decide) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 6 :=
  combine_pieces g15 g16 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    4 2 (by exact @boundg16) (by exact @boundg9) (by decide) (by decide)

def g13p3 : Rule (edge g13) :=
  labelled_rule g13 g1 g15 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg15) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 12 :=
  by_window ([g13p3] : List (Rule (edge g13))).get 12 0 6 (by decide) (by decide)

def g14p1 : Rule (edge g14) :=
  labelled_rule g14 g1 g7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1)]).get
    0 2 (by exact @boundg1) (by exact @boundg7) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 4 :=
  by_window ([g14p1] : List (Rule (edge g14))).get 4 0 2 (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 12 :=
  combine_pieces g12 g13 g14 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

noncomputable def a1roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 10)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inl false, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 10 4 0) (PortOrder.four 0 12 4 0) (PortOrder.four 0 12 14 0)
    (PortOrder.forests g1 g12 g2 g1) (PortOrder.four_bounds g1 g12 g2 g1 (by exact @boundg1) (by exact @boundg12) (by exact @boundg2) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g12 g2 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case013956359 : Universal (edge g11) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g11))).get ([a1] : List (PortOrder.Rule (edge g11))).get 30 15 (by decide) (by decide) (by decide)

def g17 : Edges 10 := [(1,0), (1,2), (1,7), (3,2), (4,2), (5,2), (6,2), (8,7), (9,7)]

def g18 : Edges 4 := [(0,1), (0,2)]

noncomputable def roles013956359 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 10 4 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 10)⟩, .inr ⟨(false,true),(1 : Fin 10)⟩, .inr ⟨(false,true),(2 : Fin 10)⟩, .inr ⟨(false,true),(3 : Fin 10)⟩, .inr ⟨(false,true),(4 : Fin 10)⟩, .inr ⟨(false,true),(5 : Fin 10)⟩, .inr ⟨(false,true),(6 : Fin 10)⟩, .inr ⟨(false,true),(7 : Fin 10)⟩, .inr ⟨(false,true),(8 : Fin 10)⟩, .inr ⟨(false,true),(9 : Fin 10)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩]).get

noncomputable def record013956359 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g17 g18 g1) p)) ((PortOrder.four 0 14 4 0) p)) : PortOrder.Rule (edge g11) :=
  PortOrder.labelled g11 (PortOrder.four 0 10 4 0) (PortOrder.four 0 14 4 0) (PortOrder.four 0 14 14 0) (PortOrder.forests g1 g17 g18 g1) body roles013956359 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g17 g18 g1) p)) (roles013956359 e.1) (roles013956359 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry013956359 : PortOrder.Entry where
  id := "c16-013956359"
  tree := g11
  left := 0
  right := 11
  size := (PortOrder.four 0 10 4 0)
  budget := (PortOrder.four 0 14 4 0)
  pieces := (PortOrder.forests g1 g17 g18 g1)
  marked := fun body => PortOrder.on_balanced_arc (record013956359 body) 0 11 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 14 0) p ≤ 14; decide)
  universal := by exact @case013956359

def g19 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13), (15,13)]

def g20 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,9), (10,9), (11,9)]

def g21 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2)]

def g22 : Edges 4 := [(0,1), (2,1), (3,1)]

def g23 : Edges 7 := [(1,0), (1,2), (6,2)]

def g24 : Edges 4 := [(1,0), (1,2), (3,2)]

def g25 : Edges 3 := []

theorem boundg24 : Universal (edge g24) 4 :=
  PortSmall.certified g24 [(0,1), (1,2), (2,3)] [(0,2), (0,3), (1,3)]
    [([1, 0, 3, 2]).get, ([0, 2, 3, 1]).get, ([1, 3, 0, 2]).get, ([2, 0, 1, 3]).get, ([3, 1, 2, 0]).get] (by decide) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 3 :=
  linear g25 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 7 :=
  combine_pieces g23 g24 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    4 3 (by exact @boundg24) (by exact @boundg25) (by decide) (by decide)

def g21p3 : Rule (edge g21) :=
  labelled_rule g21 g1 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg23) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 14 :=
  by_window ([g21p3] : List (Rule (edge g21))).get 14 0 7 (by decide) (by decide)

def g22p1 : Rule (edge g22) :=
  labelled_rule g22 g25 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2]).get
    3 0 (by exact @boundg25) (by exact @boundg1) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 6 :=
  by_window ([g22p1] : List (Rule (edge g22))).get 6 3 0 (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 14 :=
  combine_pieces g20 g21 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg21) (by exact @boundg22) (by decide) (by decide)

noncomputable def a2roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g20 g9 g1) (PortOrder.four_bounds g1 g20 g9 g1 (by exact @boundg1) (by exact @boundg20) (by exact @boundg9) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g20 g9 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case016043136 : Universal (edge g19) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g19))).get ([a2] : List (PortOrder.Rule (edge g19))).get 30 15 (by decide) (by decide) (by decide)

def g26 : Edges 11 := [(1,0), (3,0), (3,4), (3,8), (4,5), (6,5), (7,5), (9,8), (10,8)]

noncomputable def roles016043136 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def record016043136 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g25 g26 g1) p)) ((PortOrder.four 0 3 12 0) p)) : PortOrder.Rule (edge g19) :=
  PortOrder.labelled g19 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0) (PortOrder.forests g1 g25 g26 g1) body roles016043136 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g25 g26 g1) p)) (roles016043136 e.1) (roles016043136 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry016043136 : PortOrder.Entry where
  id := "c16-016043136"
  tree := g19
  left := 3
  right := 2
  size := (PortOrder.four 0 3 11 0)
  budget := (PortOrder.four 0 3 12 0)
  pieces := (PortOrder.forests g1 g25 g26 g1)
  marked := fun body => PortOrder.on_balanced_arc (record016043136 body) 3 2 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 12 0) p ≤ 14; decide)
  universal := by exact @case016043136

def g27 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13), (15,13)]

def g28 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11)]

def g29 : Edges 4 := [(1,0), (1,2), (1,3)]

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g1 g25 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg1) (by exact @boundg25) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 6 :=
  by_window ([g29p1] : List (Rule (edge g29))).get 6 0 3 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 14 :=
  combine_pieces g28 g21 g29 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 6 (by exact @boundg21) (by exact @boundg29) (by decide) (by decide)

noncomputable def a3roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 12 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 12)⟩, .inr ⟨(false,true),(1 : Fin 12)⟩, .inr ⟨(false,true),(2 : Fin 12)⟩, .inr ⟨(false,true),(3 : Fin 12)⟩, .inr ⟨(false,true),(4 : Fin 12)⟩, .inr ⟨(false,true),(5 : Fin 12)⟩, .inr ⟨(false,true),(6 : Fin 12)⟩, .inr ⟨(false,true),(7 : Fin 12)⟩, .inl false, .inr ⟨(false,true),(8 : Fin 12)⟩, .inr ⟨(false,true),(9 : Fin 12)⟩, .inr ⟨(false,true),(10 : Fin 12)⟩, .inr ⟨(false,true),(11 : Fin 12)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 0 12 2 0) (PortOrder.four 0 14 2 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests g1 g28 g9 g1) (PortOrder.four_bounds g1 g28 g9 g1 (by exact @boundg1) (by exact @boundg28) (by exact @boundg9) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g28 g9 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case016043139 : Universal (edge g27) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g27))).get ([a3] : List (PortOrder.Rule (edge g27))).get 30 15 (by decide) (by decide) (by decide)

def g30 : Edges 11 := [(1,0), (3,0), (3,4), (3,8), (5,4), (5,6), (5,7), (9,8), (10,8)]

noncomputable def roles016043139 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inr ⟨(true,false),(1 : Fin 11)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

noncomputable def record016043139 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g25 g30 g1) p)) ((PortOrder.four 0 3 12 0) p)) : PortOrder.Rule (edge g27) :=
  PortOrder.labelled g27 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0) (PortOrder.forests g1 g25 g30 g1) body roles016043139 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g25 g30 g1) p)) (roles016043139 e.1) (roles016043139 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry016043139 : PortOrder.Entry where
  id := "c16-016043139"
  tree := g27
  left := 3
  right := 2
  size := (PortOrder.four 0 3 11 0)
  budget := (PortOrder.four 0 3 12 0)
  pieces := (PortOrder.forests g1 g25 g30 g1)
  marked := fun body => PortOrder.on_balanced_arc (record016043139 body) 3 2 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 12 0) p ≤ 14; decide)
  universal := by exact @case016043139

def g31 : Edges 16 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14), (15,12)]

def g32 : Edges 10 := [(0,1), (2,1), (2,3), (4,1), (5,6), (7,6), (7,8), (9,6)]

def g33 : Edges 5 := [(0,1), (2,1), (2,3), (4,1)]

def g33p0 : Rule (edge g33) :=
  labelled_rule g33 g1 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg1) (by exact @boundg8) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 8 :=
  by_window ([g33p0] : List (Rule (edge g33))).get 8 0 4 (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 13 :=
  combine_pieces g32 g33 g33 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg33) (by exact @boundg33) (by decide) (by decide)

noncomputable def a4roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g1 g8 g32 g1) (PortOrder.four_bounds g1 g8 g32 g1 (by exact @boundg1) (by exact @boundg8) (by exact @boundg32) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g32 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem marked025938378 (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f 11=x ∧ f 0=y ∧ ∀ u v,edge g31 u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc a4 11 0 rfl rfl (by decide) R ht x y xy dx dy

theorem case025938378 : Universal (edge g31) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g31))).get ([a4] : List (PortOrder.Rule (edge g31))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def roles025938378 : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 10 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 10)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def record025938378 (body : ∀ p,Universal (edge ((PortOrder.forests g1 g8 g32 g1) p)) ((PortOrder.four 0 4 11 0) p)) : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0) (PortOrder.forests g1 g8 g32 g1) body roles025938378 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g8 g32 g1) p)) (roles025938378 e.1) (roles025938378 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def entry025938378 : PortOrder.Entry where
  id := "c16-025938378"
  tree := g31
  left := 11
  right := 0
  size := (PortOrder.four 0 4 10 0)
  budget := (PortOrder.four 0 4 11 0)
  pieces := (PortOrder.forests g1 g8 g32 g1)
  marked := fun body => PortOrder.on_balanced_arc (record025938378 body) 11 0 rfl rfl (by change ∀ p : Adjacent.Port, (PortOrder.four 0 14 11 0) p ≤ 14; decide)
  universal := by exact @case025938378

def g34 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

def g35 : Edges 15 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

def g36 : Edges 11 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

def g37 : Edges 1 := []

theorem boundg37 : Universal (edge g37) 1 :=
  linear g37 ([0]).get (by decide) (by decide)

noncomputable def middle0grade : Fin 11 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g36) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g36) middle0grade 15 6 8 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (10,0,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g36) (edge g37) middle0grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g38 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0)]

def g39 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

def g40 : Edges 4 := [(0,1), (1,2), (3,0)]

def g39p0 : Rule (edge g39) :=
  labelled_rule g39 g37 g25 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 3 (by exact @boundg37) (by exact @boundg25) (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 7 :=
  by_window ([g39p0] : List (Rule (edge g39))).get 7 1 3 (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 4 :=
  linear g40 ([1, 2, 3, 0]).get (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 9 :=
  combine_pieces g38 g39 g40 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg39) (by exact @boundg40) (by decide) (by decide)

def g36p3 : Rule (edge g36) :=
  labelled_rule g36 g38 g37 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg38) (by exact @boundg37) (by decide) (by decide)

def g41 : Edges 9 := [(0,1), (0,3), (1,2), (3,7), (8,0)]

def g42 : Edges 6 := [(0,1), (0,3), (1,2), (3,4), (5,0)]

noncomputable def middle1grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g42) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g42) middle1grade 7 3 3 {0}
    [(1,0,true,0), (3,0,true,0), (2,1,true,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g42) (edge g37) middle1grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g43 : Edges 4 := [(0,1), (2,3)]

def g44 : Edges 2 := [(0,1)]

theorem boundg44 : Universal (edge g44) 2 :=
  linear g44 ([0, 1]).get (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 4 :=
  combine_pieces g43 g44 g44 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg44) (by exact @boundg44) (by decide) (by decide)

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g37 g43 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg43) (by decide) (by decide)

def g42p1 : Rule (edge g42) :=
  labelled_rule g42 g40 g37 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg40) (by exact @boundg37) (by decide) (by decide)

def g45 : Edges 5 := [(0,1), (0,2), (2,3), (4,0)]

theorem boundg45 : Universal (edge g45) 5 :=
  PortSmall.certified g45 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 3, 4, 0]).get, ([1, 4, 2, 3, 0]).get, ([2, 0, 3, 4, 1]).get, ([0, 1, 2, 3, 4]).get, ([0, 2, 4, 1, 3]).get, ([3, 4, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g45 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg45) (by exact @boundg1) (by decide) (by decide)

def g46 : Edges 5 := [(0,1), (0,3), (1,2), (3,4)]

theorem boundg46 : Universal (edge g46) 5 :=
  PortSmall.certified g46 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([2, 0, 1, 3, 4]).get, ([0, 1, 4, 2, 3]).get, ([3, 0, 2, 4, 1]).get] (by decide) (by decide) (by decide)

def g42p5 : Rule (edge g42) :=
  labelled_rule g42 g1 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg1) (by exact @boundg46) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 7 :=
  ScoreSeed.by_scores ([g42p0, g42p1, g42p2, g42p5] : List (Rule (edge g42))).get 7 3 3 (by decide) middle1

theorem boundg41 : Universal (edge g41) 9 :=
  combine_pieces g41 g42 g25 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    7 3 (by exact @boundg42) (by exact @boundg25) (by decide) (by decide)

def g36p4 : Rule (edge g36) :=
  labelled_rule g36 g37 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg37) (by exact @boundg41) (by decide) (by decide)

def g47 : Edges 10 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

noncomputable def middle2grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g47) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g47) middle2grade 14 6 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,2,true,0), (9,0,false,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g47) (edge g37) middle2grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g48 : Edges 8 := [(0,1), (2,3), (2,4), (2,5), (6,2), (7,0)]

def g49 : Edges 3 := [(0,1), (2,0)]

theorem boundg49 : Universal (edge g49) 3 :=
  linear g49 ([1, 2, 0]).get (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 8 :=
  combine_pieces g48 g39 g49 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    7 3 (by exact @boundg39) (by exact @boundg49) (by decide) (by decide)

def g47p2 : Rule (edge g47) :=
  labelled_rule g47 g48 g37 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg48) (by exact @boundg37) (by decide) (by decide)

def g50 : Edges 8 := [(0,1), (0,2), (2,6), (7,0)]

theorem boundg50 : Universal (edge g50) 8 :=
  combine_pieces g50 g45 g25 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg45) (by exact @boundg25) (by decide) (by decide)

def g47p3 : Rule (edge g47) :=
  labelled_rule g47 g37 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg37) (by exact @boundg50) (by decide) (by decide)

def g51 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0)]

noncomputable def middle3grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g51) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g51) middle3grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g51) (edge g37) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52 : Edges 7 := [(1,2), (1,3), (1,4), (5,1), (6,0)]

theorem boundg52 : Universal (edge g52) 7 :=
  combine_pieces g52 g39 g7 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1]).get
    7 2 (by exact @boundg39) (by exact @boundg7) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g52 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg52) (by exact @boundg37) (by decide) (by decide)

def g53 : Edges 7 := [(0,1), (1,5), (6,0)]

theorem boundg53 : Universal (edge g53) 7 :=
  combine_pieces g53 g40 g25 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3]).get
    4 3 (by exact @boundg40) (by exact @boundg25) (by decide) (by decide)

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g37 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg37) (by exact @boundg53) (by decide) (by decide)

def g54 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0)]

noncomputable def middle4grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g54) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g54) middle4grade 10 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g54) (edge g37) middle4grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g55 : Edges 6 := [(1,2), (1,3), (4,1), (5,0)]

def g56 : Edges 4 := [(0,1), (0,2), (3,0)]

def g56p0 : Rule (edge g56) :=
  labelled_rule g56 g37 g9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg37) (by exact @boundg9) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 5 :=
  by_window ([g56p0] : List (Rule (edge g56))).get 5 1 2 (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 6 :=
  combine_pieces g55 g56 g7 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    5 2 (by exact @boundg56) (by exact @boundg7) (by decide) (by decide)

def g54p1 : Rule (edge g54) :=
  labelled_rule g54 g55 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg55) (by exact @boundg37) (by decide) (by decide)

def g57 : Edges 6 := [(0,1), (1,4), (5,0)]

theorem boundg57 : Universal (edge g57) 6 :=
  combine_pieces g57 g40 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg40) (by exact @boundg9) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g37 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg37) (by exact @boundg57) (by decide) (by decide)

def g58 : Edges 7 := [(0,1), (1,5), (2,1), (2,3), (4,2), (6,0)]

noncomputable def middle5grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g58) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g58) middle5grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (6,0,false,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g58) (edge g37) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g59 : Edges 5 := [(0,4), (1,0), (1,2), (3,1)]

theorem boundg59 : Universal (edge g59) 5 :=
  PortSmall.certified g59 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 3, 4, 2, 1]).get, ([1, 0, 3, 4, 2]).get, ([0, 2, 3, 1, 4]).get, ([1, 3, 4, 0, 2]).get, ([3, 1, 2, 0, 4]).get] (by decide) (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g37 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg37) (by exact @boundg59) (by decide) (by decide)

def g60 : Edges 5 := [(1,2), (3,1), (4,0)]

theorem boundg60 : Universal (edge g60) 5 :=
  combine_pieces g60 g7 g49 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg7) (by exact @boundg49) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g60 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg60) (by exact @boundg37) (by decide) (by decide)

def g61 : Edges 6 := [(0,1), (1,4), (2,1), (3,2), (5,0)]

noncomputable def middle6grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g61) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g61) middle6grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,false,0), (3,2,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g61) (edge g37) middle6grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g62 : Edges 4 := [(0,3), (1,0), (2,1)]

theorem boundg62 : Universal (edge g62) 4 :=
  linear g62 ([2, 1, 0, 3]).get (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g37 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg62) (by decide) (by decide)

def g63 : Edges 4 := [(2,1), (3,0)]

theorem boundg63 : Universal (edge g63) 4 :=
  combine_pieces g63 g7 g7 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg7) (by exact @boundg7) (by decide) (by decide)

def g61p1 : Rule (edge g61) :=
  labelled_rule g61 g63 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg63) (by exact @boundg37) (by decide) (by decide)

def g64 : Edges 5 := [(0,1), (1,3), (2,1), (4,0)]

theorem boundg64 : Universal (edge g64) 5 :=
  PortSmall.certified g64 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([1, 3, 2, 4, 0]).get, ([0, 1, 3, 2, 4]).get, ([1, 2, 0, 4, 3]).get, ([0, 1, 3, 4, 2]).get, ([0, 4, 3, 1, 2]).get] (by decide) (by decide) (by decide)

def g61p3 : Rule (edge g61) :=
  labelled_rule g61 g1 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg64) (by decide) (by decide)

def g65 : Edges 5 := [(0,1), (2,1), (3,2), (4,0)]

theorem boundg65 : Universal (edge g65) 5 :=
  PortSmall.certified g65 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([1, 4, 3, 2, 0]).get, ([0, 1, 4, 2, 3]).get, ([2, 4, 3, 0, 1]).get] (by decide) (by decide) (by decide)

def g61p4 : Rule (edge g61) :=
  labelled_rule g61 g65 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg65) (by exact @boundg1) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 7 :=
  ScoreSeed.by_scores ([g61p0, g61p1, g61p3, g61p4] : List (Rule (edge g61))).get 7 3 3 (by decide) middle6

def g58p3 : Rule (edge g58) :=
  labelled_rule g58 g61 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg61) (by exact @boundg1) (by decide) (by decide)

def g66 : Edges 6 := [(0,1), (1,4), (2,1), (2,3), (5,0)]

noncomputable def middle7grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g66) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g66) middle7grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (5,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g66) (edge g37) middle7grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g67 : Edges 4 := [(0,3), (1,0), (1,2)]

def g67p0 : Rule (edge g67) :=
  labelled_rule g67 g44 g37 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0)]).get
    2 1 (by exact @boundg44) (by exact @boundg37) (by decide) (by decide)

def g68 : Edges 3 := [(0,2), (1,0)]

theorem boundg68 : Universal (edge g68) 3 :=
  linear g68 ([1, 0, 2]).get (by decide) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g68 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2]).get
    3 0 (by exact @boundg68) (by exact @boundg1) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 4 :=
  by_window ([g67p0, g67p2] : List (Rule (edge g67))).get 4 2 0 (by decide) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g37 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg37) (by exact @boundg67) (by decide) (by decide)

def g69 : Edges 4 := [(1,2), (3,0)]

theorem boundg69 : Universal (edge g69) 4 :=
  combine_pieces g69 g7 g44 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg7) (by exact @boundg44) (by decide) (by decide)

def g66p1 : Rule (edge g66) :=
  labelled_rule g66 g69 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg69) (by exact @boundg37) (by decide) (by decide)

def g70 : Edges 5 := [(0,1), (1,3), (4,0)]

theorem boundg70 : Universal (edge g70) 5 :=
  combine_pieces g70 g40 g37 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3]).get
    4 1 (by exact @boundg40) (by exact @boundg37) (by decide) (by decide)

def g66p2 : Rule (edge g66) :=
  labelled_rule g66 g1 g70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg70) (by decide) (by decide)

def g66p3 : Rule (edge g66) :=
  labelled_rule g66 g64 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg64) (by exact @boundg1) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 7 :=
  ScoreSeed.by_scores ([g66p0, g66p1, g66p2, g66p3] : List (Rule (edge g66))).get 7 3 3 (by decide) middle7

def g58p4 : Rule (edge g58) :=
  labelled_rule g58 g1 g66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg66) (by decide) (by decide)

theorem boundg58 : Universal (edge g58) 8 :=
  ScoreSeed.by_scores ([g58p0, g58p1, g58p3, g58p4] : List (Rule (edge g58))).get 8 3 4 (by decide) middle5

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g58 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg58) (by exact @boundg1) (by decide) (by decide)

def g71 : Edges 7 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0)]

def g72 : Edges 7 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,1)]

noncomputable def middle8grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g72) 9 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g72) middle8grade 9 3 4 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (6,0,true,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g72) (edge g37) middle8grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g73 : Edges 5 := [(1,2), (1,3), (4,0)]

theorem boundg73 : Universal (edge g73) 5 :=
  combine_pieces g73 g5 g7 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1]).get
    4 2 (by exact @boundg5) (by exact @boundg7) (by decide) (by decide)

def g71p1 : Rule (edge g71) :=
  labelled_rule g71 g73 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg73) (by exact @boundg37) (by decide) (by decide)

def g71p2 : Rule (edge g71) :=
  labelled_rule g71 g1 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg57) (by decide) (by decide)

def g71p3 : Rule (edge g71) :=
  labelled_rule g71 g66 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg66) (by exact @boundg1) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 9 :=
  ScoreSeed.by_scores ([g71p1, g71p2, g71p3] : List (Rule (edge g71))).get 9 4 5 (by decide) (PortOrder.turn_middle (D:=edge g71) (E:=edge g72) (by decide) middle8 (by decide))

def g54p5 : Rule (edge g54) :=
  labelled_rule g54 g1 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg71) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  ScoreSeed.by_scores ([g54p1, g54p2, g54p3, g54p5] : List (Rule (edge g54))).get 10 4 5 (by decide) middle4

def g51p3 : Rule (edge g51) :=
  labelled_rule g51 g54 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg54) (by exact @boundg1) (by decide) (by decide)

def g74 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0)]

def g75 : Edges 8 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

noncomputable def middle9grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g75) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) middle9grade 11 4 5 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,0,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g37) middle9grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 6 := [(1,2), (1,3), (1,4), (5,0)]

def g77 : Edges 4 := [(0,1), (0,2), (0,3)]

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g1 g25 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg1) (by exact @boundg25) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 6 :=
  by_window ([g77p0] : List (Rule (edge g77))).get 6 0 3 (by decide) (by decide)

theorem boundg76 : Universal (edge g76) 6 :=
  combine_pieces g76 g77 g7 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    6 2 (by exact @boundg77) (by exact @boundg7) (by decide) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g76 g37 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg76) (by exact @boundg37) (by decide) (by decide)

def g74p2 : Rule (edge g74) :=
  labelled_rule g74 g1 g53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg53) (by decide) (by decide)

def g74p3 : Rule (edge g74) :=
  labelled_rule g74 g71 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg71) (by exact @boundg1) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 11 :=
  ScoreSeed.by_scores ([g74p1, g74p2, g74p3] : List (Rule (edge g74))).get 11 5 6 (by decide) (PortOrder.turn_middle (D:=edge g74) (E:=edge g75) (by decide) middle9 (by decide))

def g51p6 : Rule (edge g51) :=
  labelled_rule g51 g1 g74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg74) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 12 :=
  ScoreSeed.by_scores ([g51p1, g51p2, g51p3, g51p6] : List (Rule (edge g51))).get 12 5 6 (by decide) middle3

def g47p1 : Rule (edge g47) :=
  labelled_rule g47 g51 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg51) (by exact @boundg1) (by decide) (by decide)

def g78 : Edges 9 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0)]

noncomputable def middle10grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g78) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g78) middle10grade 13 6 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,0,false,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g78) (edge g37) middle10grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg37) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g79 : Edges 7 := [(0,1), (2,3), (2,4), (2,5), (6,0)]

theorem boundg79 : Universal (edge g79) 7 :=
  combine_pieces g79 g77 g49 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    6 3 (by exact @boundg77) (by exact @boundg49) (by decide) (by decide)

def g78p2 : Rule (edge g78) :=
  labelled_rule g78 g79 g37 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg79) (by exact @boundg37) (by decide) (by decide)

def g78p3 : Rule (edge g78) :=
  labelled_rule g78 g1 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg50) (by decide) (by decide)

def g78p1 : Rule (edge g78) :=
  labelled_rule g78 g74 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg74) (by exact @boundg1) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 13 :=
  ScoreSeed.by_scores ([g78p2, g78p3, g78p1] : List (Rule (edge g78))).get 13 6 7 (by decide) middle10

def g47p7 : Rule (edge g47) :=
  labelled_rule g47 g1 g78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg1) (by exact @boundg78) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 14 :=
  ScoreSeed.by_scores ([g47p2, g47p3, g47p1, g47p7] : List (Rule (edge g47))).get 14 6 7 (by decide) middle2

def g36p2 : Rule (edge g36) :=
  labelled_rule g36 g47 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg47) (by exact @boundg1) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch
