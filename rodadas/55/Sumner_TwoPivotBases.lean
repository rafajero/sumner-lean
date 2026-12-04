import Sumner_PortSmall
import Sumner_MatAdaptive
import Sumner_PortTables

namespace SumnerLocal.ThreeArmBounds.Pivot.TwoPivotBases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 17 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (10,9), (11,9), (12,9), (13,9), (14,9), (15,9), (16,0)]

def g1 : Edges 0 := []

def g2 : Edges 16 := [(0,1), (0,8), (9,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,0)]

theorem boundg1 : Universal (edge g1) 0 :=
  linear g1 ([]).get (by decide) (by decide)

def g3 : Edges 10 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0)]

def g4 : Edges 6 := []

def g5 : Edges 9 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0)]

def g6 : Edges 8 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,2), (7,0)]

def g7 : Edges 7 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0)]

def g8 : Edges 1 := []

theorem boundg8 : Universal (edge g8) 1 :=
  linear g8 ([0]).get (by decide) (by decide)

noncomputable def middle0grade : Fin 7 → ℕ := ([5, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g7) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g7) middle0grade 10 4 5 {0}
    [(2,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (1,0,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g7) (edge g8) middle0grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g9 : Edges 6 := [(0,1), (5,0)]

def g10 : Edges 3 := [(0,1), (2,0)]

def g11 : Edges 3 := []

theorem boundg10 : Universal (edge g10) 3 :=
  linear g10 ([1, 2, 0]).get (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 3 :=
  linear g11 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 6 :=
  combine_pieces g9 g10 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    3 3 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g7p2 : Rule (edge g7) :=
  labelled_rule g7 g9 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg9) (by exact @boundg1) (by decide) (by decide)

def g12 : Edges 5 := [(2,1), (3,1), (4,1)]

def g13 : Edges 4 := [(1,0), (2,0), (3,0)]

def g13p0 : Rule (edge g13) :=
  labelled_rule g13 g11 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg11) (by exact @boundg1) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 6 :=
  by_window ([g13p0] : List (Rule (edge g13))).get 6 3 0 (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 6 :=
  combine_pieces g12 g13 g8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg13) (by exact @boundg8) (by decide) (by decide)

def g7p0 : Rule (edge g7) :=
  labelled_rule g7 g8 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 6 (by exact @boundg8) (by exact @boundg12) (by decide) (by decide)

def g14 : Edges 6 := [(0,1), (0,2), (3,2), (4,2), (5,0)]

def g15 : Edges 4 := [(2,1), (3,1)]

def g16 : Edges 3 := [(1,0), (2,0)]

def g17 : Edges 2 := [(1,0)]

theorem boundg17 : Universal (edge g17) 2 :=
  linear g17 ([1, 0]).get (by decide) (by decide)

def g16p1 : Rule (edge g16) :=
  labelled_rule g16 g1 g17 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1)]).get
    0 2 (by exact @boundg1) (by exact @boundg17) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 4 :=
  by_window ([g16p1] : List (Rule (edge g16))).get 4 0 2 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 4 :=
  combine_pieces g15 g16 g8 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg16) (by exact @boundg8) (by decide) (by decide)

def g14p0 : Rule (edge g14) :=
  labelled_rule g14 g8 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg8) (by exact @boundg15) (by decide) (by decide)

def g18 : Edges 5 := [(0,1), (0,2), (3,2), (4,0)]

theorem boundg18 : Universal (edge g18) 5 :=
  PortSmall.certified g18 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([3, 4, 1, 0, 2]).get, ([1, 2, 3, 0, 4]).get, ([0, 2, 1, 4, 3]).get, ([3, 4, 0, 2, 1]).get] (by decide) (by decide) (by decide)

def g14p3 : Rule (edge g14) :=
  labelled_rule g14 g1 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg18) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  by_window ([g14p0, g14p3] : List (Rule (edge g14))).get 8 0 4 (by decide) (by decide)

def g7p3 : Rule (edge g7) :=
  labelled_rule g7 g1 g14 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg1) (by exact @boundg14) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 10 :=
  ScoreSeed.by_scores ([g7p2, g7p0, g7p3] : List (Rule (edge g7))).get 10 4 5 (by decide) middle0

def g6p3 : Rule (edge g6) :=
  labelled_rule g6 g1 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg1) (by exact @boundg7) (by decide) (by decide)

def g19 : Edges 4 := []

theorem boundg19 : Universal (edge g19) 4 :=
  linear g19 ([0, 1, 2, 3]).get (by decide) (by decide)

noncomputable def a0roles : Fin 8 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 1 4 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 1 1 4 0) (PortOrder.four 1 1 4 0) (PortOrder.four 1 6 5 0)
    (PortOrder.forests g8 g8 g19 g1) (PortOrder.four_bounds g8 g8 g19 g1 (by exact @boundg8) (by exact @boundg8) (by exact @boundg19) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g8 g19 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a1roles : Fin 8 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 1 4 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 4)⟩, .inr ⟨(true,false),(2 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 4)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g6) :=
  PortOrder.labelled g6 (PortOrder.four 1 1 4 0) (PortOrder.four 1 1 4 0) (PortOrder.four 6 1 5 0)
    (PortOrder.forests g8 g8 g19 g1) (PortOrder.four_bounds g8 g8 g19 g1 (by exact @boundg8) (by exact @boundg8) (by exact @boundg19) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g8 g19 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 13 :=
  PortOrder.by_crossing ([g6p3] : List (Rule (edge g6))).get ([a0, a1] : List (PortOrder.Rule (edge g6))).get 13 6 (by decide) (by decide) (by decide)

def g5p3 : Rule (edge g5) :=
  labelled_rule g5 g1 g6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 13 (by exact @boundg1) (by exact @boundg6) (by decide) (by decide)

def g20 : Edges 5 := []

theorem boundg20 : Universal (edge g20) 5 :=
  linear g20 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

noncomputable def a2roles : Fin 9 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 1 5 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a2 : PortOrder.Rule (edge g5) :=
  PortOrder.labelled g5 (PortOrder.four 1 1 5 0) (PortOrder.four 1 1 5 0) (PortOrder.four 1 7 6 0)
    (PortOrder.forests g8 g8 g20 g1) (PortOrder.four_bounds g8 g8 g20 g1 (by exact @boundg8) (by exact @boundg8) (by exact @boundg20) (by exact @boundg1))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g8 g20 g1) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a3roles : Fin 9 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 1 5 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a3 : PortOrder.Rule (edge g5) :=
  PortOrder.labelled g5 (PortOrder.four 1 1 5 0) (PortOrder.four 1 1 5 0) (PortOrder.four 7 1 6 0)
    (PortOrder.forests g8 g8 g20 g1) (PortOrder.four_bounds g8 g8 g20 g1 (by exact @boundg8) (by exact @boundg8) (by exact @boundg20) (by exact @boundg1))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g8 g20 g1) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 15 :=
  PortOrder.by_crossing ([g5p3] : List (Rule (edge g5))).get ([a2, a3] : List (PortOrder.Rule (edge g5))).get 15 7 (by decide) (by decide) (by decide)

def g3p3 : Rule (edge g3) :=
  labelled_rule g3 g1 g5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 15 (by exact @boundg1) (by exact @boundg5) (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 6 :=
  linear g4 ([0, 1, 2, 3, 4, 5]).get (by decide) (by decide)

noncomputable def a4roles : Fin 10 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 1 6 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a4 : PortOrder.Rule (edge g3) :=
  PortOrder.labelled g3 (PortOrder.four 1 1 6 0) (PortOrder.four 1 1 6 0) (PortOrder.four 1 8 7 0)
    (PortOrder.forests g8 g8 g4 g1) (PortOrder.four_bounds g8 g8 g4 g1 (by exact @boundg8) (by exact @boundg8) (by exact @boundg4) (by exact @boundg1))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g8 g4 g1) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a5roles : Fin 10 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 1 6 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 1)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a5 : PortOrder.Rule (edge g3) :=
  PortOrder.labelled g3 (PortOrder.four 1 1 6 0) (PortOrder.four 1 1 6 0) (PortOrder.four 8 1 7 0)
    (PortOrder.forests g8 g8 g4 g1) (PortOrder.four_bounds g8 g8 g4 g1 (by exact @boundg8) (by exact @boundg8) (by exact @boundg4) (by exact @boundg1))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g8 g4 g1) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 17 :=
  PortOrder.by_crossing ([g3p3] : List (Rule (edge g3))).get ([a4, a5] : List (PortOrder.Rule (edge g3))).get 17 8 (by decide) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 17 :=
  combine_pieces g2 g3 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 6 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g21 : Edges 8 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]

def g22 : Edges 7 := []

theorem boundg22 : Universal (edge g22) 7 :=
  linear g22 ([0, 1, 2, 3, 4, 5, 6]).get (by decide) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g1 g22 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg22) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 14 :=
  by_window ([g21p1] : List (Rule (edge g21))).get 14 0 7 (by decide) (by decide)

noncomputable def a6roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 6 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a6 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 1 8 6 0) (PortOrder.four 1 14 6 0) (PortOrder.four 1 15 15 0)
    (PortOrder.forests g8 g21 g4 g1) (PortOrder.four_bounds g8 g21 g4 g1 (by exact @boundg8) (by exact @boundg21) (by exact @boundg4) (by exact @boundg1))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g8 g21 g4 g1) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case1 : Universal (edge g0) 32 :=
  PortOrder.by_crossing ([g0p2] : List (Rule (edge g0))).get ([a6] : List (PortOrder.Rule (edge g0))).get 32 16 (by decide) (by decide) (by decide)

abbrev axis1 := g0

def g23 : Edges 18 := [(0,1), (0,9), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (10,9), (11,9), (12,9), (13,9), (14,9), (15,9), (16,0), (17,0)]

def g24 : Edges 17 := [(0,1), (0,8), (9,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,0), (16,0)]

def g25 : Edges 11 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,0), (10,0)]

def g26 : Edges 11 := [(0,9), (0,10), (1,0), (2,0), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8)]

noncomputable def middle1grade : Fin 11 → ℕ := ([0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g26) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g26) middle1grade 18 6 9 {2}
    [(0,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (9,0,true,0), (10,0,true,0), (7,2,true,0), (8,2,true,0), (1,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g26) (edge g8) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g27 : Edges 10 := [(0,1), (8,0), (9,0)]

def g28 : Edges 4 := [(0,1), (2,0), (3,0)]

def g29 : Edges 2 := []

theorem boundg29 : Universal (edge g29) 2 :=
  linear g29 ([0, 1]).get (by decide) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g29 g8 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1]).get
    2 1 (by exact @boundg29) (by exact @boundg8) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 5 :=
  by_window ([g28p0] : List (Rule (edge g28))).get 5 2 1 (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 10 :=
  combine_pieces g27 g28 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3]).get
    5 6 (by exact @boundg28) (by exact @boundg4) (by decide) (by decide)

def g25p2 : Rule (edge g25) :=
  labelled_rule g25 g27 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg27) (by exact @boundg1) (by decide) (by decide)

def g30 : Edges 8 := [(2,1), (3,1), (4,1), (5,1), (6,1), (7,1)]

def g31 : Edges 7 := [(1,0), (2,0), (3,0), (4,0), (5,0), (6,0)]

def g31p0 : Rule (edge g31) :=
  labelled_rule g31 g4 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg4) (by exact @boundg1) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 12 :=
  by_window ([g31p0] : List (Rule (edge g31))).get 12 6 0 (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 12 :=
  combine_pieces g30 g31 g8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 1 (by exact @boundg31) (by exact @boundg8) (by decide) (by decide)

def g25p0 : Rule (edge g25) :=
  labelled_rule g25 g29 g30 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 12 (by exact @boundg29) (by exact @boundg30) (by decide) (by decide)

def g32 : Edges 10 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,0), (9,0)]

def g33 : Edges 10 := [(0,8), (0,9), (1,0), (2,0), (2,3), (2,4), (2,5), (2,6), (2,7)]

noncomputable def middle2grade : Fin 10 → ℕ := ([0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g33) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g33) middle2grade 16 6 8 {2}
    [(0,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (8,0,true,0), (9,0,true,0), (7,2,true,0), (1,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g33) (edge g8) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g34 : Edges 9 := [(0,1), (7,0), (8,0)]

theorem boundg34 : Universal (edge g34) 9 :=
  combine_pieces g34 g28 g20 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3]).get
    5 5 (by exact @boundg28) (by exact @boundg20) (by decide) (by decide)

def g32p2 : Rule (edge g32) :=
  labelled_rule g32 g34 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg34) (by exact @boundg1) (by decide) (by decide)

def g35 : Edges 7 := [(2,1), (3,1), (4,1), (5,1), (6,1)]

def g36 : Edges 6 := [(1,0), (2,0), (3,0), (4,0), (5,0)]

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g20 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg20) (by exact @boundg1) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 10 :=
  by_window ([g36p0] : List (Rule (edge g36))).get 10 5 0 (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 10 :=
  combine_pieces g35 g36 g8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 1 (by exact @boundg36) (by exact @boundg8) (by decide) (by decide)

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g29 g35 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 10 (by exact @boundg29) (by exact @boundg35) (by decide) (by decide)

def g37 : Edges 9 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,2), (7,0), (8,0)]

noncomputable def middle3grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g37) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g37) middle3grade 14 6 7 {2}
    [(0,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (1,0,true,0), (7,0,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g37) (edge g8) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g38 : Edges 8 := [(0,1), (6,0), (7,0)]

theorem boundg38 : Universal (edge g38) 8 :=
  combine_pieces g38 g28 g19 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3]).get
    5 4 (by exact @boundg28) (by exact @boundg19) (by decide) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g38 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg38) (by exact @boundg1) (by decide) (by decide)

def g39 : Edges 6 := [(2,1), (3,1), (4,1), (5,1)]

def g40 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]

def g40p0 : Rule (edge g40) :=
  labelled_rule g40 g19 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg19) (by exact @boundg1) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 8 :=
  by_window ([g40p0] : List (Rule (edge g40))).get 8 4 0 (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 8 :=
  combine_pieces g39 g40 g8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg40) (by exact @boundg8) (by decide) (by decide)

def g37p0 : Rule (edge g37) :=
  labelled_rule g37 g29 g39 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 8 (by exact @boundg29) (by exact @boundg39) (by decide) (by decide)

def g41 : Edges 8 := [(0,1), (0,2), (3,2), (4,2), (5,2), (6,0), (7,0)]

noncomputable def middle4grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g41) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g41) middle4grade 11 4 5 {0}
    [(1,0,true,0), (2,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,0,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g41) (edge g8) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg8) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g42 : Edges 7 := [(0,1), (5,0), (6,0)]

theorem boundg42 : Universal (edge g42) 7 :=
  combine_pieces g42 g28 g11 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3]).get
    5 3 (by exact @boundg28) (by exact @boundg11) (by decide) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g42 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg42) (by exact @boundg1) (by decide) (by decide)

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g29 g12 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @boundg29) (by exact @boundg12) (by decide) (by decide)

def g43 : Edges 7 := [(0,1), (0,2), (3,2), (4,2), (5,0), (6,0)]

def g43p0 : Rule (edge g43) :=
  labelled_rule g43 g29 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg29) (by exact @boundg15) (by decide) (by decide)

def g44 : Edges 6 := [(0,1), (0,2), (3,2), (4,0), (5,0)]

def g45 : Edges 3 := [(2,1)]

theorem boundg45 : Universal (edge g45) 3 :=
  combine_pieces g45 g8 g17 ([.inl 0, .inr 0, .inr 1]).get
    1 2 (by exact @boundg8) (by exact @boundg17) (by decide) (by decide)

def g44p0 : Rule (edge g44) :=
  labelled_rule g44 g29 g45 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg29) (by exact @boundg45) (by decide) (by decide)

def g44p4 : Rule (edge g44) :=
  labelled_rule g44 g1 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg1) (by exact @boundg18) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 7 :=
  by_window ([g44p0, g44p4] : List (Rule (edge g44))).get 7 0 3 (by decide) (by decide)

def g43p3 : Rule (edge g43) :=
  labelled_rule g43 g1 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 9 :=
  by_window ([g43p0, g43p3] : List (Rule (edge g43))).get 9 0 4 (by decide) (by decide)

def g41p3 : Rule (edge g41) :=
  labelled_rule g41 g1 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg43) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 11 :=
  ScoreSeed.by_scores ([g41p2, g41p0, g41p3] : List (Rule (edge g41))).get 11 4 5 (by decide) middle4

def g37p3 : Rule (edge g37) :=
  labelled_rule g37 g1 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg1) (by exact @boundg41) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 14 :=
  ScoreSeed.by_scores ([g37p2, g37p0, g37p3] : List (Rule (edge g37))).get 14 6 7 (by decide) middle3

def g32p3 : Rule (edge g32) :=
  labelled_rule g32 g1 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg1) (by exact @boundg37) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 16 :=
  ScoreSeed.by_scores ([g32p2, g32p0, g32p3] : List (Rule (edge g32))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g32) (E:=edge g33) (by decide) middle2 (by decide))

def g25p3 : Rule (edge g25) :=
  labelled_rule g25 g1 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg1) (by exact @boundg32) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 18 :=
  ScoreSeed.by_scores ([g25p2, g25p0, g25p3] : List (Rule (edge g25))).get 18 8 11 (by decide) (PortOrder.turn_middle (D:=edge g25) (E:=edge g26) (by decide) middle1 (by decide))

theorem boundg24 : Universal (edge g24) 18 :=
  combine_pieces g24 g25 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @boundg25) (by exact @boundg4) (by decide) (by decide)

def g23p2 : Rule (edge g23) :=
  labelled_rule g23 g1 g24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

noncomputable def a7roles : Fin 18 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 8 6 0) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g23) :=
  PortOrder.labelled g23 (PortOrder.four 2 8 6 0) (PortOrder.four 2 14 6 0) (PortOrder.four 2 16 16 0)
    (PortOrder.forests g29 g21 g4 g1) (PortOrder.four_bounds g29 g21 g4 g1 (by exact @boundg29) (by exact @boundg21) (by exact @boundg4) (by exact @boundg1))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g29 g21 g4 g1) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case2 : Universal (edge g23) 34 :=
  PortOrder.by_crossing ([g23p2] : List (Rule (edge g23))).get ([a7] : List (PortOrder.Rule (edge g23))).get 34 17 (by decide) (by decide) (by decide)

abbrev axis2 := g23

def g46 : Edges 9 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8)]

def g47 : Edges 8 := [(0,1)]

def g48 : Edges 2 := [(0,1)]

theorem boundg48 : Universal (edge g48) 2 :=
  linear g48 ([0, 1]).get (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 8 :=
  combine_pieces g47 g48 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    2 6 (by exact @boundg48) (by exact @boundg4) (by decide) (by decide)

def g46p2 : Rule (edge g46) :=
  labelled_rule g46 g1 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg47) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 16 :=
  by_window ([g46p2] : List (Rule (edge g46))).get 16 0 8 (by decide) (by decide)

abbrev branch := g46
theorem branch_bound : Universal (edge branch) 16 := by
  intro V _ R ht room; exact boundg46 R ht (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.TwoPivotBases
