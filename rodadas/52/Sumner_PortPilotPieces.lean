import Sumner_PortTables
import Sumner_PortSmall

namespace SumnerLocal.ThreeArmBounds.Pivot.PortPilot
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 16 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

def g1 : Edges 1 := []

def g2 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1)]

def g3 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

theorem boundg1 : Universal (edge g1) 1 :=
  linear g1 ([0]).get (by decide) (by decide)

def g4 : Edges 5 := [(0,4)]

def g5 : Edges 2 := [(0,1)]

def g6 : Edges 3 := []

theorem boundg5 : Universal (edge g5) 2 :=
  linear g5 ([0, 1]).get (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 3 :=
  linear g6 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg4 : Universal (edge g4) 5 :=
  combine_pieces g4 g5 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg5) (by exact @boundg6) (by decide) (by decide)

def g2p1 : Rule (edge g2) :=
  labelled_rule g2 g1 g4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg1) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 11 :=
  by_window ([g2p1] : List (Rule (edge g2))).get 11 1 5 (by decide) (by decide)

def g3p0 : Rule (edge g3) :=
  labelled_rule g3 g1 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 3 (by exact @boundg1) (by exact @boundg6) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 7 :=
  by_window ([g3p0] : List (Rule (edge g3))).get 7 1 3 (by decide) (by decide)

noncomputable def a0roles : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 7 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g0) :=
  PortOrder.labelled g0 (PortOrder.four 1 7 5 1) (PortOrder.four 1 11 7 1) (PortOrder.four 13 11 14 14)
    (PortOrder.forests g1 g2 g3 g1) (PortOrder.four_bounds g1 g2 g3 g1 (by exact @boundg1) (by exact @boundg2) (by exact @boundg3) (by exact @boundg1))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g2 g3 g1) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g7 : Edges 14 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g8 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0)]

noncomputable def middle0grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g8) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g8) middle0grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g8) (edge g1) middle0grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g9 : Edges 7 := [(1,2), (1,3), (1,4), (5,1), (6,0)]

def g10 : Edges 2 := [(1,0)]

theorem boundg10 : Universal (edge g10) 2 :=
  linear g10 ([1, 0]).get (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 7 :=
  combine_pieces g9 g3 g10 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1]).get
    7 2 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

def g8p1 : Rule (edge g8) :=
  labelled_rule g8 g9 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg9) (by exact @boundg1) (by decide) (by decide)

def g11 : Edges 7 := [(0,1), (1,5), (6,0)]

def g12 : Edges 4 := [(0,1), (1,2), (3,0)]

theorem boundg12 : Universal (edge g12) 4 :=
  linear g12 ([1, 2, 3, 0]).get (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 7 :=
  combine_pieces g11 g12 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3]).get
    4 3 (by exact @boundg12) (by exact @boundg6) (by decide) (by decide)

def g8p2 : Rule (edge g8) :=
  labelled_rule g8 g1 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg1) (by exact @boundg11) (by decide) (by decide)

def g13 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0)]

def g14 : Edges 0 := []

noncomputable def middle1grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g13) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g13) middle1grade 10 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g13) (edge g1) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g15 : Edges 6 := [(1,2), (1,3), (4,1), (5,0)]

def g16 : Edges 4 := [(0,1), (0,2), (3,0)]

def g17 : Edges 2 := []

theorem boundg17 : Universal (edge g17) 2 :=
  linear g17 ([0, 1]).get (by decide) (by decide)

def g16p0 : Rule (edge g16) :=
  labelled_rule g16 g1 g17 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg1) (by exact @boundg17) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 5 :=
  by_window ([g16p0] : List (Rule (edge g16))).get 5 1 2 (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 6 :=
  combine_pieces g15 g16 g10 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    5 2 (by exact @boundg16) (by exact @boundg10) (by decide) (by decide)

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g15 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg15) (by exact @boundg1) (by decide) (by decide)

def g18 : Edges 6 := [(0,1), (1,4), (5,0)]

theorem boundg18 : Universal (edge g18) 6 :=
  combine_pieces g18 g12 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg12) (by exact @boundg17) (by decide) (by decide)

def g13p2 : Rule (edge g13) :=
  labelled_rule g13 g1 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg1) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 7 := [(0,1), (1,5), (2,1), (2,3), (4,2), (6,0)]

noncomputable def middle2grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g19) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g19) middle2grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (6,0,false,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g19) (edge g1) middle2grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g20 : Edges 5 := [(0,4), (1,0), (1,2), (3,1)]

theorem boundg20 : Universal (edge g20) 5 :=
  PortSmall.certified g20 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 3, 4, 2, 1]).get, ([1, 0, 3, 4, 2]).get, ([0, 2, 3, 1, 4]).get, ([1, 3, 4, 0, 2]).get, ([3, 1, 2, 0, 4]).get] (by decide) (by decide) (by decide)

def g19p0 : Rule (edge g19) :=
  labelled_rule g19 g1 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg1) (by exact @boundg20) (by decide) (by decide)

def g21 : Edges 5 := [(1,2), (3,1), (4,0)]

def g22 : Edges 3 := [(0,1), (2,0)]

theorem boundg22 : Universal (edge g22) 3 :=
  linear g22 ([1, 2, 0]).get (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 5 :=
  combine_pieces g21 g10 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg10) (by exact @boundg22) (by decide) (by decide)

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g21 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg21) (by exact @boundg1) (by decide) (by decide)

def g23 : Edges 6 := [(0,1), (1,4), (2,1), (3,2), (5,0)]

noncomputable def middle3grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g23) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g23) middle3grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,false,0), (3,2,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g23) (edge g1) middle3grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g24 : Edges 4 := [(0,3), (1,0), (2,1)]

theorem boundg24 : Universal (edge g24) 4 :=
  linear g24 ([2, 1, 0, 3]).get (by decide) (by decide)

def g23p0 : Rule (edge g23) :=
  labelled_rule g23 g1 g24 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg1) (by exact @boundg24) (by decide) (by decide)

def g25 : Edges 4 := [(2,1), (3,0)]

theorem boundg25 : Universal (edge g25) 4 :=
  combine_pieces g25 g10 g10 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg10) (by exact @boundg10) (by decide) (by decide)

def g23p1 : Rule (edge g23) :=
  labelled_rule g23 g25 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg25) (by exact @boundg1) (by decide) (by decide)

def g26 : Edges 5 := [(0,1), (1,3), (2,1), (4,0)]

theorem boundg14 : Universal (edge g14) 0 :=
  linear g14 ([]).get (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 5 :=
  PortSmall.certified g26 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([1, 3, 2, 4, 0]).get, ([0, 1, 3, 2, 4]).get, ([1, 2, 0, 4, 3]).get, ([0, 1, 3, 4, 2]).get, ([0, 4, 3, 1, 2]).get] (by decide) (by decide) (by decide)

def g23p3 : Rule (edge g23) :=
  labelled_rule g23 g14 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg14) (by exact @boundg26) (by decide) (by decide)

def g27 : Edges 5 := [(0,1), (2,1), (3,2), (4,0)]

theorem boundg27 : Universal (edge g27) 5 :=
  PortSmall.certified g27 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 3, 0]).get, ([1, 4, 3, 2, 0]).get, ([0, 1, 4, 2, 3]).get, ([2, 4, 3, 0, 1]).get] (by decide) (by decide) (by decide)

def g23p4 : Rule (edge g23) :=
  labelled_rule g23 g27 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4]).get
    5 0 (by exact @boundg27) (by exact @boundg14) (by decide) (by decide)

theorem boundg23 : Universal (edge g23) 7 :=
  ScoreSeed.by_scores ([g23p0, g23p1, g23p3, g23p4] : List (Rule (edge g23))).get 7 3 3 (by decide) middle3

def g19p3 : Rule (edge g19) :=
  labelled_rule g19 g23 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg23) (by exact @boundg14) (by decide) (by decide)

def g28 : Edges 6 := [(0,1), (1,4), (2,1), (2,3), (5,0)]

noncomputable def middle4grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g28) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g28) middle4grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (5,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g28) (edge g1) middle4grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g29 : Edges 4 := [(0,3), (1,0), (1,2)]

def g29p0 : Rule (edge g29) :=
  labelled_rule g29 g5 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0)]).get
    2 1 (by exact @boundg5) (by exact @boundg1) (by decide) (by decide)

def g30 : Edges 3 := [(0,2), (1,0)]

theorem boundg30 : Universal (edge g30) 3 :=
  linear g30 ([1, 0, 2]).get (by decide) (by decide)

def g29p2 : Rule (edge g29) :=
  labelled_rule g29 g30 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2]).get
    3 0 (by exact @boundg30) (by exact @boundg14) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 4 :=
  by_window ([g29p0, g29p2] : List (Rule (edge g29))).get 4 2 0 (by decide) (by decide)

def g28p0 : Rule (edge g28) :=
  labelled_rule g28 g1 g29 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg1) (by exact @boundg29) (by decide) (by decide)

def g31 : Edges 4 := [(1,2), (3,0)]

theorem boundg31 : Universal (edge g31) 4 :=
  combine_pieces g31 g10 g5 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg10) (by exact @boundg5) (by decide) (by decide)

def g28p1 : Rule (edge g28) :=
  labelled_rule g28 g31 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg31) (by exact @boundg1) (by decide) (by decide)

def g32 : Edges 5 := [(0,1), (1,3), (4,0)]

theorem boundg32 : Universal (edge g32) 5 :=
  combine_pieces g32 g12 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3]).get
    4 1 (by exact @boundg12) (by exact @boundg1) (by decide) (by decide)

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g14 g32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg14) (by exact @boundg32) (by decide) (by decide)

def g28p3 : Rule (edge g28) :=
  labelled_rule g28 g26 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg26) (by exact @boundg14) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 7 :=
  ScoreSeed.by_scores ([g28p0, g28p1, g28p2, g28p3] : List (Rule (edge g28))).get 7 3 3 (by decide) middle4

def g19p4 : Rule (edge g19) :=
  labelled_rule g19 g14 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg14) (by exact @boundg28) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 8 :=
  ScoreSeed.by_scores ([g19p0, g19p1, g19p3, g19p4] : List (Rule (edge g19))).get 8 3 4 (by decide) middle2

def g13p3 : Rule (edge g13) :=
  labelled_rule g13 g19 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg19) (by exact @boundg14) (by decide) (by decide)

def g33 : Edges 7 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0)]

def g34 : Edges 7 := [(0,6), (1,0), (1,2), (3,2), (4,2), (5,1)]

noncomputable def middle5grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g34) 9 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g34) middle5grade 9 3 4 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (6,0,true,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g34) (edge g1) middle5grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g35 : Edges 5 := [(1,2), (1,3), (4,0)]

def g36 : Edges 3 := [(0,1), (0,2)]

def g36p0 : Rule (edge g36) :=
  labelled_rule g36 g14 g17 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg14) (by exact @boundg17) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 4 :=
  by_window ([g36p0] : List (Rule (edge g36))).get 4 0 2 (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 5 :=
  combine_pieces g35 g36 g10 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1]).get
    4 2 (by exact @boundg36) (by exact @boundg10) (by decide) (by decide)

def g33p1 : Rule (edge g33) :=
  labelled_rule g33 g35 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg35) (by exact @boundg1) (by decide) (by decide)

def g33p2 : Rule (edge g33) :=
  labelled_rule g33 g14 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg14) (by exact @boundg18) (by decide) (by decide)

def g33p3 : Rule (edge g33) :=
  labelled_rule g33 g28 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg28) (by exact @boundg14) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 9 :=
  ScoreSeed.by_scores ([g33p1, g33p2, g33p3] : List (Rule (edge g33))).get 9 4 5 (by decide) (PortOrder.turn_middle (D:=edge g33) (E:=edge g34) (by decide) middle5 (by decide))

def g13p5 : Rule (edge g13) :=
  labelled_rule g13 g14 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg14) (by exact @boundg33) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 10 :=
  ScoreSeed.by_scores ([g13p1, g13p2, g13p3, g13p5] : List (Rule (edge g13))).get 10 4 5 (by decide) middle1

def g8p3 : Rule (edge g8) :=
  labelled_rule g8 g13 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg13) (by exact @boundg14) (by decide) (by decide)

def g37 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0)]

def g38 : Edges 8 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

noncomputable def middle6grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g38) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g38) middle6grade 11 4 5 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,0,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g38) (edge g1) middle6grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g39 : Edges 6 := [(1,2), (1,3), (1,4), (5,0)]

def g40 : Edges 4 := [(0,1), (0,2), (0,3)]

def g40p0 : Rule (edge g40) :=
  labelled_rule g40 g14 g6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg14) (by exact @boundg6) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 6 :=
  by_window ([g40p0] : List (Rule (edge g40))).get 6 0 3 (by decide) (by decide)

theorem boundg39 : Universal (edge g39) 6 :=
  combine_pieces g39 g40 g10 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    6 2 (by exact @boundg40) (by exact @boundg10) (by decide) (by decide)

def g37p1 : Rule (edge g37) :=
  labelled_rule g37 g39 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg39) (by exact @boundg1) (by decide) (by decide)

def g37p2 : Rule (edge g37) :=
  labelled_rule g37 g14 g11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg14) (by exact @boundg11) (by decide) (by decide)

def g37p3 : Rule (edge g37) :=
  labelled_rule g37 g33 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg33) (by exact @boundg14) (by decide) (by decide)

theorem boundg37 : Universal (edge g37) 11 :=
  ScoreSeed.by_scores ([g37p1, g37p2, g37p3] : List (Rule (edge g37))).get 11 5 6 (by decide) (PortOrder.turn_middle (D:=edge g37) (E:=edge g38) (by decide) middle6 (by decide))

def g8p6 : Rule (edge g8) :=
  labelled_rule g8 g14 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg14) (by exact @boundg37) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 12 :=
  ScoreSeed.by_scores ([g8p1, g8p2, g8p3, g8p6] : List (Rule (edge g8))).get 12 5 6 (by decide) middle0

theorem boundg7 : Universal (edge g7) 16 :=
  combine_pieces g7 g8 g3 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg8) (by exact @boundg3) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g7 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg7) (by exact @boundg1) (by decide) (by decide)

def g41 : Edges 14 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g42 : Edges 11 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle7grade : Fin 11 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g42) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g42) middle7grade 15 6 8 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (10,0,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g42) (edge g1) middle7grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g43 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg43 : Universal (edge g43) 9 :=
  combine_pieces g43 g3 g12 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg3) (by exact @boundg12) (by decide) (by decide)

def g42p3 : Rule (edge g42) :=
  labelled_rule g42 g43 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg43) (by exact @boundg1) (by decide) (by decide)

def g44 : Edges 9 := [(0,1), (0,3), (1,2), (3,7), (8,0)]

def g45 : Edges 6 := [(0,1), (0,3), (1,2), (3,4), (5,0)]

noncomputable def middle8grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g45) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g45) middle8grade 7 3 3 {0}
    [(1,0,true,0), (3,0,true,0), (2,1,true,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g45) (edge g1) middle8grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g46 : Edges 4 := [(0,1), (2,3)]

theorem boundg46 : Universal (edge g46) 4 :=
  combine_pieces g46 g5 g5 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg5) (by exact @boundg5) (by decide) (by decide)

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g1 g46 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg1) (by exact @boundg46) (by decide) (by decide)

def g45p1 : Rule (edge g45) :=
  labelled_rule g45 g12 g1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg12) (by exact @boundg1) (by decide) (by decide)

def g47 : Edges 5 := [(0,1), (0,2), (2,3), (4,0)]

theorem boundg47 : Universal (edge g47) 5 :=
  PortSmall.certified g47 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 3, 4, 0]).get, ([1, 4, 2, 3, 0]).get, ([2, 0, 3, 4, 1]).get, ([0, 1, 2, 3, 4]).get, ([0, 2, 4, 1, 3]).get, ([3, 4, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g45p2 : Rule (edge g45) :=
  labelled_rule g45 g47 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg47) (by exact @boundg14) (by decide) (by decide)

def g48 : Edges 5 := [(0,1), (0,3), (1,2), (3,4)]

theorem boundg48 : Universal (edge g48) 5 :=
  PortSmall.certified g48 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([2, 0, 1, 3, 4]).get, ([0, 1, 4, 2, 3]).get, ([3, 0, 2, 4, 1]).get] (by decide) (by decide) (by decide)

def g45p5 : Rule (edge g45) :=
  labelled_rule g45 g14 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg14) (by exact @boundg48) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 7 :=
  ScoreSeed.by_scores ([g45p0, g45p1, g45p2, g45p5] : List (Rule (edge g45))).get 7 3 3 (by decide) middle8

theorem boundg44 : Universal (edge g44) 9 :=
  combine_pieces g44 g45 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    7 3 (by exact @boundg45) (by exact @boundg6) (by decide) (by decide)

def g42p4 : Rule (edge g42) :=
  labelled_rule g42 g1 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg1) (by exact @boundg44) (by decide) (by decide)

def g49 : Edges 10 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

noncomputable def middle9grade : Fin 10 → ℕ := ([0, 0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g49) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g49) middle9grade 14 6 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,2,true,0), (9,0,false,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g49) (edge g1) middle9grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g50 : Edges 8 := [(0,1), (2,3), (2,4), (2,5), (6,2), (7,0)]

theorem boundg50 : Universal (edge g50) 8 :=
  combine_pieces g50 g3 g22 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    7 3 (by exact @boundg3) (by exact @boundg22) (by decide) (by decide)

def g49p2 : Rule (edge g49) :=
  labelled_rule g49 g50 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg50) (by exact @boundg1) (by decide) (by decide)

def g51 : Edges 8 := [(0,1), (0,2), (2,6), (7,0)]

theorem boundg51 : Universal (edge g51) 8 :=
  combine_pieces g51 g47 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg47) (by exact @boundg6) (by decide) (by decide)

def g49p3 : Rule (edge g49) :=
  labelled_rule g49 g1 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg1) (by exact @boundg51) (by decide) (by decide)

def g49p1 : Rule (edge g49) :=
  labelled_rule g49 g8 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg8) (by exact @boundg14) (by decide) (by decide)

def g52 : Edges 9 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0)]

noncomputable def middle10grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g52) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g52) middle10grade 13 6 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,0,false,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g52) (edge g1) middle10grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g53 : Edges 7 := [(0,1), (2,3), (2,4), (2,5), (6,0)]

theorem boundg53 : Universal (edge g53) 7 :=
  combine_pieces g53 g40 g22 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    6 3 (by exact @boundg40) (by exact @boundg22) (by decide) (by decide)

def g52p2 : Rule (edge g52) :=
  labelled_rule g52 g53 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg53) (by exact @boundg1) (by decide) (by decide)

def g52p3 : Rule (edge g52) :=
  labelled_rule g52 g14 g51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg51) (by decide) (by decide)

def g52p1 : Rule (edge g52) :=
  labelled_rule g52 g37 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg37) (by exact @boundg14) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 13 :=
  ScoreSeed.by_scores ([g52p2, g52p3, g52p1] : List (Rule (edge g52))).get 13 6 7 (by decide) middle10

def g49p7 : Rule (edge g49) :=
  labelled_rule g49 g14 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg14) (by exact @boundg52) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 14 :=
  ScoreSeed.by_scores ([g49p2, g49p3, g49p1, g49p7] : List (Rule (edge g49))).get 14 6 7 (by decide) middle9

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g49 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg49) (by exact @boundg14) (by decide) (by decide)

def g54 : Edges 10 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

def g55 : Edges 10 := [(0,9), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3)]

noncomputable def middle11grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g55) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g55) middle11grade 14 5 7 {0}
    [(1,0,false,0), (3,0,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (2,1,false,0), (8,3,false,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g55) (edge g1) middle11grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g56 : Edges 8 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg56 : Universal (edge g56) 8 :=
  combine_pieces g56 g40 g12 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    6 4 (by exact @boundg40) (by exact @boundg12) (by decide) (by decide)

def g54p3 : Rule (edge g54) :=
  labelled_rule g54 g56 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg56) (by exact @boundg1) (by decide) (by decide)

def g54p4 : Rule (edge g54) :=
  labelled_rule g54 g14 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg44) (by decide) (by decide)

def g54p2 : Rule (edge g54) :=
  labelled_rule g54 g52 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @boundg52) (by exact @boundg14) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 14 :=
  ScoreSeed.by_scores ([g54p3, g54p4, g54p2] : List (Rule (edge g54))).get 14 6 8 (by decide) (PortOrder.turn_middle (D:=edge g54) (E:=edge g55) (by decide) middle11 (by decide))

def g42p8 : Rule (edge g42) :=
  labelled_rule g42 g14 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg14) (by exact @boundg54) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 15 :=
  ScoreSeed.by_scores ([g42p3, g42p4, g42p2, g42p8] : List (Rule (edge g42))).get 15 6 8 (by decide) middle7

theorem boundg41 : Universal (edge g41) 15 :=
  combine_pieces g41 g42 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 3 (by exact @boundg42) (by exact @boundg6) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g1 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 15 (by exact @boundg1) (by exact @boundg41) (by decide) (by decide)

def g57 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

noncomputable def middle12grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g57) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g57) middle12grade 24 10 13 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (13,7,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (14,0,false,0), (6,1,true,0), (5,2,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g57) (edge g1) middle12grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g58 : Edges 13 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg58 : Universal (edge g58) 14 :=
  combine_pieces g58 g8 g16 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 5 (by exact @boundg8) (by exact @boundg16) (by decide) (by decide)

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g58 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg58) (by exact @boundg1) (by decide) (by decide)

def g59 : Edges 13 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,11), (12,0)]

def g60 : Edges 10 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,0)]

noncomputable def middle13grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g60) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g60) middle13grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (6,1,true,0), (7,0,true,0), (8,7,true,0), (9,0,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g60) (edge g1) middle13grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g61 : Edges 8 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,7)]

def g62 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (4,1)]

def g63 : Edges 4 := [(0,3)]

theorem boundg63 : Universal (edge g63) 4 :=
  combine_pieces g63 g5 g17 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg5) (by exact @boundg17) (by decide) (by decide)

def g62p1 : Rule (edge g62) :=
  labelled_rule g62 g1 g63 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg1) (by exact @boundg63) (by decide) (by decide)

def g64 : Edges 5 := [(0,4), (1,0), (1,2), (1,3)]

def g64p2 : Rule (edge g64) :=
  labelled_rule g64 g29 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3]).get
    4 0 (by exact @boundg29) (by exact @boundg14) (by decide) (by decide)

noncomputable def a1roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 0 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

noncomputable def a1 : PortOrder.Rule (edge g64) :=
  PortOrder.labelled g64 (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 3)
    (PortOrder.forests g14 g17 g14 g1) (PortOrder.four_bounds g14 g17 g14 g1 (by exact @boundg14) (by exact @boundg17) (by exact @boundg14) (by exact @boundg1))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g64.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g17 g14 g1) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 7 :=
  PortOrder.by_crossing ([g64p2] : List (Rule (edge g64))).get ([a1] : List (PortOrder.Rule (edge g64))).get 7 3 (by decide) (by decide) (by decide)

def g62p4 : Rule (edge g62) :=
  labelled_rule g62 g14 g64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 7 (by exact @boundg14) (by exact @boundg64) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 8 :=
  by_window ([g62p1, g62p4] : List (Rule (edge g62))).get 8 0 4 (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 8 :=
  combine_pieces g61 g62 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg62) (by exact @boundg5) (by decide) (by decide)

def g60p0 : Rule (edge g60) :=
  labelled_rule g60 g1 g61 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg1) (by exact @boundg61) (by decide) (by decide)

def g65 : Edges 8 := [(0,5), (1,2), (1,3), (4,1), (5,6), (7,0)]

theorem boundg65 : Universal (edge g65) 8 :=
  combine_pieces g65 g16 g12 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    5 4 (by exact @boundg16) (by exact @boundg12) (by decide) (by decide)

def g60p1 : Rule (edge g60) :=
  labelled_rule g60 g65 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg65) (by exact @boundg1) (by decide) (by decide)

def g66 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7), (8,0)]

noncomputable def middle14grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g66) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g66) middle14grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (8,0,false,0), (3,2,true,0), (7,6,true,0), (4,2,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g66) (edge g1) middle14grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g67 : Edges 7 := [(0,4), (1,0), (1,2), (3,1), (5,6)]

theorem boundg67 : Universal (edge g67) 7 :=
  combine_pieces g67 g20 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg20) (by exact @boundg5) (by decide) (by decide)

def g66p0 : Rule (edge g66) :=
  labelled_rule g66 g1 g67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg1) (by exact @boundg67) (by decide) (by decide)

def g68 : Edges 7 := [(0,4), (1,2), (3,1), (4,5), (6,0)]

theorem boundg68 : Universal (edge g68) 7 :=
  combine_pieces g68 g12 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @boundg12) (by exact @boundg22) (by decide) (by decide)

def g66p1 : Rule (edge g66) :=
  labelled_rule g66 g68 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg68) (by exact @boundg1) (by decide) (by decide)

def g69 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,6), (7,0)]

noncomputable def middle15grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g69) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g69) middle15grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,false,0), (6,5,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g69) (edge g1) middle15grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g70 : Edges 6 := [(0,3), (1,0), (2,1), (4,5)]

theorem boundg70 : Universal (edge g70) 6 :=
  combine_pieces g70 g24 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    4 2 (by exact @boundg24) (by exact @boundg5) (by decide) (by decide)

def g69p0 : Rule (edge g69) :=
  labelled_rule g69 g1 g70 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg1) (by exact @boundg70) (by decide) (by decide)

def g71 : Edges 6 := [(0,3), (2,1), (3,4), (5,0)]

theorem boundg71 : Universal (edge g71) 6 :=
  combine_pieces g71 g12 g10 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg12) (by exact @boundg10) (by decide) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g71 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg71) (by exact @boundg1) (by decide) (by decide)

def g72 : Edges 7 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0)]

noncomputable def middle16grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g72) 8 3 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g72) middle16grade 8 3 4 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,true,0), (6,0,false,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g72) (edge g1) middle16grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g73 : Edges 5 := [(0,2), (1,0), (3,4)]

theorem boundg73 : Universal (edge g73) 5 :=
  combine_pieces g73 g30 g5 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    3 2 (by exact @boundg30) (by exact @boundg5) (by decide) (by decide)

def g72p0 : Rule (edge g72) :=
  labelled_rule g72 g1 g73 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg1) (by exact @boundg73) (by decide) (by decide)

def g74 : Edges 5 := [(0,2), (2,3), (4,0)]

theorem boundg74 : Universal (edge g74) 5 :=
  combine_pieces g74 g12 g1 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg12) (by exact @boundg1) (by decide) (by decide)

def g72p1 : Rule (edge g72) :=
  labelled_rule g72 g74 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg74) (by exact @boundg1) (by decide) (by decide)

def g72p2 : Rule (edge g72) :=
  labelled_rule g72 g14 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg14) (by exact @boundg45) (by decide) (by decide)

def g75 : Edges 6 := [(0,1), (0,3), (2,1), (3,4), (5,0)]

noncomputable def middle17grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g75) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g75) middle17grade 7 3 3 {0}
    [(1,0,true,0), (3,0,true,0), (2,1,false,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g75) (edge g1) middle17grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g76 : Edges 4 := [(1,0), (2,3)]

theorem boundg76 : Universal (edge g76) 4 :=
  combine_pieces g76 g10 g5 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg10) (by exact @boundg5) (by decide) (by decide)

def g75p0 : Rule (edge g75) :=
  labelled_rule g75 g1 g76 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg1) (by exact @boundg76) (by decide) (by decide)

def g75p1 : Rule (edge g75) :=
  labelled_rule g75 g74 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg74) (by exact @boundg14) (by decide) (by decide)

def g75p2 : Rule (edge g75) :=
  labelled_rule g75 g14 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg14) (by exact @boundg47) (by decide) (by decide)

def g77 : Edges 4 := [(0,1), (2,1), (3,0)]

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g1 g10 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg1) (by exact @boundg10) (by decide) (by decide)

def g77p2 : Rule (edge g77) :=
  labelled_rule g77 g14 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2)]).get
    0 3 (by exact @boundg14) (by exact @boundg22) (by decide) (by decide)

theorem boundg77 : Universal (edge g77) 4 :=
  by_window ([g77p0, g77p2] : List (Rule (edge g77))).get 4 0 2 (by decide) (by decide)

def g75p3 : Rule (edge g75) :=
  labelled_rule g75 g77 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg77) (by exact @boundg1) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 7 :=
  ScoreSeed.by_scores ([g75p0, g75p1, g75p2, g75p3] : List (Rule (edge g75))).get 7 3 3 (by decide) middle17

def g72p3 : Rule (edge g72) :=
  labelled_rule g72 g75 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg75) (by exact @boundg14) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 8 :=
  ScoreSeed.by_scores ([g72p0, g72p1, g72p2, g72p3] : List (Rule (edge g72))).get 8 3 4 (by decide) middle16

def g69p3 : Rule (edge g69) :=
  labelled_rule g69 g14 g72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg14) (by exact @boundg72) (by decide) (by decide)

def g78 : Edges 7 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0)]

noncomputable def middle18grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g78) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g78) middle18grade 9 4 4 {0}
    [(1,0,true,0), (4,0,true,0), (2,1,false,0), (5,4,true,0), (3,2,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g78) (edge g1) middle18grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g79 : Edges 5 := [(1,0), (2,1), (3,4)]

def g80 : Edges 3 := [(1,0), (2,1)]

theorem boundg80 : Universal (edge g80) 3 :=
  linear g80 ([2, 1, 0]).get (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 5 :=
  combine_pieces g79 g80 g5 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1]).get
    3 2 (by exact @boundg80) (by exact @boundg5) (by decide) (by decide)

def g78p0 : Rule (edge g78) :=
  labelled_rule g78 g1 g79 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg1) (by exact @boundg79) (by decide) (by decide)

def g78p1 : Rule (edge g78) :=
  labelled_rule g78 g71 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg71) (by exact @boundg14) (by decide) (by decide)

def g78p3 : Rule (edge g78) :=
  labelled_rule g78 g14 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg14) (by exact @boundg75) (by decide) (by decide)

def g78p4 : Rule (edge g78) :=
  labelled_rule g78 g27 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg27) (by exact @boundg1) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 9 :=
  ScoreSeed.by_scores ([g78p0, g78p1, g78p3, g78p4] : List (Rule (edge g78))).get 9 4 4 (by decide) middle18

def g69p4 : Rule (edge g69) :=
  labelled_rule g69 g78 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg78) (by exact @boundg14) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 10 :=
  ScoreSeed.by_scores ([g69p0, g69p1, g69p3, g69p4] : List (Rule (edge g69))).get 10 4 5 (by decide) middle15

def g66p3 : Rule (edge g66) :=
  labelled_rule g66 g69 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg69) (by exact @boundg14) (by decide) (by decide)

def g81 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0)]

noncomputable def middle19grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g81) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g81) middle19grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g81) (edge g1) middle19grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g82 : Edges 6 := [(0,3), (1,0), (1,2), (4,5)]

theorem boundg82 : Universal (edge g82) 6 :=
  combine_pieces g82 g29 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    4 2 (by exact @boundg29) (by exact @boundg5) (by decide) (by decide)

def g81p0 : Rule (edge g81) :=
  labelled_rule g81 g1 g82 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg1) (by exact @boundg82) (by decide) (by decide)

def g83 : Edges 6 := [(0,3), (1,2), (3,4), (5,0)]

theorem boundg83 : Universal (edge g83) 6 :=
  combine_pieces g83 g12 g5 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3]).get
    4 2 (by exact @boundg12) (by exact @boundg5) (by decide) (by decide)

def g81p1 : Rule (edge g81) :=
  labelled_rule g81 g83 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg83) (by exact @boundg1) (by decide) (by decide)

def g84 : Edges 7 := [(0,1), (0,4), (1,3), (4,5), (6,0)]

theorem boundg84 : Universal (edge g84) 7 :=
  combine_pieces g84 g45 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg45) (by exact @boundg1) (by decide) (by decide)

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g14 g84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg14) (by exact @boundg84) (by decide) (by decide)

def g81p3 : Rule (edge g81) :=
  labelled_rule g81 g72 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg72) (by exact @boundg14) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 10 :=
  ScoreSeed.by_scores ([g81p0, g81p1, g81p2, g81p3] : List (Rule (edge g81))).get 10 4 5 (by decide) middle19

def g66p4 : Rule (edge g66) :=
  labelled_rule g66 g14 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg14) (by exact @boundg81) (by decide) (by decide)

theorem boundg66 : Universal (edge g66) 12 :=
  ScoreSeed.by_scores ([g66p0, g66p1, g66p3, g66p4] : List (Rule (edge g66))).get 12 5 6 (by decide) middle14

def g60p3 : Rule (edge g60) :=
  labelled_rule g60 g66 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg66) (by exact @boundg14) (by decide) (by decide)

def g85 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0)]

noncomputable def middle20grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g85) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g85) middle20grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g85) (edge g1) middle20grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g86 : Edges 7 := [(0,4), (1,0), (1,2), (1,3), (5,6)]

theorem boundg86 : Universal (edge g86) 7 :=
  combine_pieces g86 g64 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg64) (by exact @boundg5) (by decide) (by decide)

def g85p0 : Rule (edge g85) :=
  labelled_rule g85 g1 g86 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg1) (by exact @boundg86) (by decide) (by decide)

def g87 : Edges 7 := [(0,4), (1,2), (1,3), (4,5), (6,0)]

theorem boundg87 : Universal (edge g87) 7 :=
  combine_pieces g87 g36 g12 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3]).get
    4 4 (by exact @boundg36) (by exact @boundg12) (by decide) (by decide)

def g85p1 : Rule (edge g85) :=
  labelled_rule g85 g87 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg87) (by exact @boundg1) (by decide) (by decide)

def g88 : Edges 8 := [(0,1), (0,5), (1,4), (5,6), (7,0)]

theorem boundg88 : Universal (edge g88) 8 :=
  combine_pieces g88 g45 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg45) (by exact @boundg17) (by decide) (by decide)

def g85p2 : Rule (edge g85) :=
  labelled_rule g85 g14 g88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg88) (by decide) (by decide)

def g85p3 : Rule (edge g85) :=
  labelled_rule g85 g81 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg81) (by exact @boundg14) (by decide) (by decide)

theorem boundg85 : Universal (edge g85) 12 :=
  ScoreSeed.by_scores ([g85p0, g85p1, g85p2, g85p3] : List (Rule (edge g85))).get 12 5 6 (by decide) middle20

def g60p5 : Rule (edge g60) :=
  labelled_rule g60 g14 g85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg14) (by exact @boundg85) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 14 :=
  ScoreSeed.by_scores ([g60p0, g60p1, g60p3, g60p5] : List (Rule (edge g60))).get 14 6 7 (by decide) middle13

theorem boundg59 : Universal (edge g59) 14 :=
  combine_pieces g59 g60 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9]).get
    14 3 (by exact @boundg60) (by exact @boundg6) (by decide) (by decide)

def g57p8 : Rule (edge g57) :=
  labelled_rule g57 g1 g59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg1) (by exact @boundg59) (by decide) (by decide)

def g89 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle21grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g89) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g89) middle21grade 21 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (13,0,false,0), (3,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,false,0), (12,6,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g89) (edge g1) middle21grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g90 : Edges 12 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

theorem boundg90 : Universal (edge g90) 12 :=
  combine_pieces g90 g2 g20 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 5 (by exact @boundg2) (by exact @boundg20) (by decide) (by decide)

def g89p0 : Rule (edge g89) :=
  labelled_rule g89 g1 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 12 (by exact @boundg1) (by exact @boundg90) (by decide) (by decide)

def g91 : Edges 12 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg91 : Universal (edge g91) 12 :=
  combine_pieces g91 g8 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg8) (by exact @boundg22) (by decide) (by decide)

def g89p1 : Rule (edge g89) :=
  labelled_rule g89 g91 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg91) (by exact @boundg1) (by decide) (by decide)

def g92 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle22grade : Fin 13 → ℕ := ([0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g92) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g92) middle22grade 19 7 10 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (3,2,false,0), (11,5,true,0), (12,0,false,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g92) (edge g1) middle22grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93 : Edges 11 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg93 : Universal (edge g93) 11 :=
  combine_pieces g93 g2 g24 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg2) (by exact @boundg24) (by decide) (by decide)

def g92p0 : Rule (edge g92) :=
  labelled_rule g92 g1 g93 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg1) (by exact @boundg93) (by decide) (by decide)

def g94 : Edges 11 := [(0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg94 : Universal (edge g94) 12 :=
  combine_pieces g94 g8 g10 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg8) (by exact @boundg10) (by decide) (by decide)

def g92p1 : Rule (edge g92) :=
  labelled_rule g92 g94 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg94) (by exact @boundg1) (by decide) (by decide)

def g95 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle23grade : Fin 12 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g95) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g95) middle23grade 17 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,0,false,0), (10,4,true,0), (3,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g95) (edge g1) middle23grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g96 : Edges 10 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (8,4), (9,0)]

theorem boundg96 : Universal (edge g96) 10 :=
  combine_pieces g96 g3 g26 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg3) (by exact @boundg26) (by decide) (by decide)

def g95p4 : Rule (edge g95) :=
  labelled_rule g95 g96 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg96) (by exact @boundg1) (by decide) (by decide)

def g97 : Edges 10 := [(0,1), (0,4), (1,3), (2,1), (4,8), (9,0)]

theorem boundg97 : Universal (edge g97) 10 :=
  combine_pieces g97 g72 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    8 3 (by exact @boundg72) (by exact @boundg6) (by decide) (by decide)

def g95p5 : Rule (edge g95) :=
  labelled_rule g95 g1 g97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg1) (by exact @boundg97) (by decide) (by decide)

def g95p2 : Rule (edge g95) :=
  labelled_rule g95 g14 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg14) (by exact @boundg42) (by decide) (by decide)

def g98 : Edges 11 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle24grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g98) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g98) middle24grade 16 7 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (9,3,true,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g98) (edge g1) middle24grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g99 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg99 : Universal (edge g99) 9 :=
  combine_pieces g99 g3 g77 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg3) (by exact @boundg77) (by decide) (by decide)

def g98p3 : Rule (edge g98) :=
  labelled_rule g98 g99 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg99) (by exact @boundg1) (by decide) (by decide)

def g100 : Edges 9 := [(0,1), (0,3), (2,1), (3,7), (8,0)]

theorem boundg100 : Universal (edge g100) 9 :=
  combine_pieces g100 g75 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    7 3 (by exact @boundg75) (by exact @boundg6) (by decide) (by decide)

def g98p4 : Rule (edge g98) :=
  labelled_rule g98 g1 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg1) (by exact @boundg100) (by decide) (by decide)

def g101 : Edges 10 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

theorem boundg101 : Universal (edge g101) 12 :=
  combine_pieces g101 g8 g1 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg8) (by exact @boundg1) (by decide) (by decide)

def g98p1 : Rule (edge g98) :=
  labelled_rule g98 g101 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg101) (by exact @boundg14) (by decide) (by decide)

def g98p2 : Rule (edge g98) :=
  labelled_rule g98 g14 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg14) (by exact @boundg49) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 16 :=
  ScoreSeed.by_scores ([g98p3, g98p4, g98p1, g98p2] : List (Rule (edge g98))).get 16 7 8 (by decide) middle24

def g95p3 : Rule (edge g95) :=
  labelled_rule g95 g98 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg98) (by exact @boundg14) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 17 :=
  ScoreSeed.by_scores ([g95p4, g95p5, g95p2, g95p3] : List (Rule (edge g95))).get 17 7 9 (by decide) middle23

def g92p3 : Rule (edge g92) :=
  labelled_rule g92 g14 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg14) (by exact @boundg95) (by decide) (by decide)

def g102 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle25grade : Fin 12 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle25 : PortOrder.Middle (edge g102) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g102) middle25grade 17 7 9 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (3,2,false,0), (11,0,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g102) (edge g1) middle25grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g103 : Edges 10 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,4), (9,0)]

theorem boundg103 : Universal (edge g103) 10 :=
  combine_pieces g103 g3 g27 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg3) (by exact @boundg27) (by decide) (by decide)

def g102p4 : Rule (edge g102) :=
  labelled_rule g102 g103 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg103) (by exact @boundg1) (by decide) (by decide)

def g104 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (4,8), (9,0)]

theorem boundg104 : Universal (edge g104) 10 :=
  combine_pieces g104 g78 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    9 3 (by exact @boundg78) (by exact @boundg6) (by decide) (by decide)

def g102p5 : Rule (edge g102) :=
  labelled_rule g102 g1 g104 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg1) (by exact @boundg104) (by decide) (by decide)

def g102p1 : Rule (edge g102) :=
  labelled_rule g102 g94 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg94) (by exact @boundg14) (by decide) (by decide)

def g102p3 : Rule (edge g102) :=
  labelled_rule g102 g14 g98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg14) (by exact @boundg98) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 17 :=
  ScoreSeed.by_scores ([g102p4, g102p5, g102p1, g102p3] : List (Rule (edge g102))).get 17 7 9 (by decide) middle25

def g92p4 : Rule (edge g92) :=
  labelled_rule g92 g102 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg102) (by exact @boundg14) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 19 :=
  ScoreSeed.by_scores ([g92p0, g92p1, g92p3, g92p4] : List (Rule (edge g92))).get 19 7 10 (by decide) middle22

def g89p3 : Rule (edge g89) :=
  labelled_rule g89 g92 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg92) (by exact @boundg14) (by decide) (by decide)

def g105 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle26grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle26 : PortOrder.Middle (edge g105) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g105) middle26grade 20 8 10 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (12,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g105) (edge g1) middle26grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g106 : Edges 11 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg106 : Universal (edge g106) 11 :=
  combine_pieces g106 g2 g29 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @boundg2) (by exact @boundg29) (by decide) (by decide)

def g105p0 : Rule (edge g105) :=
  labelled_rule g105 g1 g106 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg1) (by exact @boundg106) (by decide) (by decide)

def g107 : Edges 11 := [(0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg107 : Universal (edge g107) 12 :=
  combine_pieces g107 g8 g5 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @boundg8) (by exact @boundg5) (by decide) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g107 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg107) (by exact @boundg1) (by decide) (by decide)

def g108 : Edges 12 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg108 : Universal (edge g108) 15 :=
  combine_pieces g108 g42 g1 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg42) (by exact @boundg1) (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g14 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg14) (by exact @boundg108) (by decide) (by decide)

def g105p3 : Rule (edge g105) :=
  labelled_rule g105 g95 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg95) (by exact @boundg14) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 20 :=
  ScoreSeed.by_scores ([g105p0, g105p1, g105p2, g105p3] : List (Rule (edge g105))).get 20 8 10 (by decide) middle26

def g89p4 : Rule (edge g89) :=
  labelled_rule g89 g14 g105 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg14) (by exact @boundg105) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 21 :=
  ScoreSeed.by_scores ([g89p0, g89p1, g89p3, g89p4] : List (Rule (edge g89))).get 21 9 11 (by decide) middle21

def g57p3 : Rule (edge g57) :=
  labelled_rule g57 g89 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg89) (by exact @boundg14) (by decide) (by decide)

def g109 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle27grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle27 : PortOrder.Middle (edge g109) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g109) middle27grade 22 9 11 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (13,0,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g109) (edge g1) middle27grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g110 : Edges 12 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0)]

theorem boundg110 : Universal (edge g110) 12 :=
  combine_pieces g110 g85 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    12 3 (by exact @boundg85) (by exact @boundg6) (by decide) (by decide)

def g109p7 : Rule (edge g109) :=
  labelled_rule g109 g1 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg1) (by exact @boundg110) (by decide) (by decide)

def g111 : Edges 12 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg111 : Universal (edge g111) 13 :=
  combine_pieces g111 g8 g36 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 4 (by exact @boundg8) (by exact @boundg36) (by decide) (by decide)

def g109p1 : Rule (edge g109) :=
  labelled_rule g109 g111 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg111) (by exact @boundg1) (by decide) (by decide)

def g112 : Edges 13 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg112 : Universal (edge g112) 15 :=
  combine_pieces g112 g42 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg42) (by exact @boundg17) (by decide) (by decide)

def g109p2 : Rule (edge g109) :=
  labelled_rule g109 g14 g112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg14) (by exact @boundg112) (by decide) (by decide)

def g109p3 : Rule (edge g109) :=
  labelled_rule g109 g105 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg105) (by exact @boundg14) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 22 :=
  ScoreSeed.by_scores ([g109p7, g109p1, g109p2, g109p3] : List (Rule (edge g109))).get 22 9 11 (by decide) middle27

def g57p5 : Rule (edge g57) :=
  labelled_rule g57 g14 g109 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg14) (by exact @boundg109) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 24 :=
  ScoreSeed.by_scores ([g57p1, g57p8, g57p3, g57p5] : List (Rule (edge g57))).get 24 10 13 (by decide) middle12

def g0p3 : Rule (edge g0) :=
  labelled_rule g0 g57 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg57) (by exact @boundg14) (by decide) (by decide)

def g113 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

noncomputable def middle28grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle28 : PortOrder.Middle (edge g113) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g113) middle28grade 25 10 13 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (14,0,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g113) (edge g1) middle28grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113p2 : Rule (edge g113) :=
  labelled_rule g113 g14 g41 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg14) (by exact @boundg41) (by decide) (by decide)

def g114 : Edges 13 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg114 : Universal (edge g114) 15 :=
  combine_pieces g114 g8 g40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg8) (by exact @boundg40) (by decide) (by decide)

def g113p1 : Rule (edge g113) :=
  labelled_rule g113 g114 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg114) (by exact @boundg1) (by decide) (by decide)

def g113p3 : Rule (edge g113) :=
  labelled_rule g113 g109 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg109) (by exact @boundg14) (by decide) (by decide)

def g115 : Edges 13 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,11), (12,0)]

def g116 : Edges 10 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0)]

def g117 : Edges 10 := [(0,9), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (8,7)]

noncomputable def middle29grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle29 : PortOrder.Middle (edge g117) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g117) middle29grade 14 5 7 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,false,0), (6,1,false,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g117) (edge g1) middle29grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg1) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g118 : Edges 8 := [(0,5), (1,2), (1,3), (1,4), (5,6), (7,0)]

theorem boundg118 : Universal (edge g118) 8 :=
  combine_pieces g118 g40 g12 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg40) (by exact @boundg12) (by decide) (by decide)

def g116p1 : Rule (edge g116) :=
  labelled_rule g116 g118 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg118) (by exact @boundg1) (by decide) (by decide)

def g119 : Edges 9 := [(0,1), (0,6), (1,5), (6,7), (8,0)]

theorem boundg119 : Universal (edge g119) 9 :=
  combine_pieces g119 g45 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg45) (by exact @boundg6) (by decide) (by decide)

def g116p2 : Rule (edge g116) :=
  labelled_rule g116 g14 g119 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg119) (by decide) (by decide)

def g116p3 : Rule (edge g116) :=
  labelled_rule g116 g85 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg85) (by exact @boundg14) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 14 :=
  ScoreSeed.by_scores ([g116p1, g116p2, g116p3] : List (Rule (edge g116))).get 14 6 8 (by decide) (PortOrder.turn_middle (D:=edge g116) (E:=edge g117) (by decide) middle29 (by decide))

theorem boundg115 : Universal (edge g115) 14 :=
  combine_pieces g115 g116 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9]).get
    14 3 (by exact @boundg116) (by exact @boundg6) (by decide) (by decide)

def g113p8 : Rule (edge g113) :=
  labelled_rule g113 g1 g115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg1) (by exact @boundg115) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 25 :=
  ScoreSeed.by_scores ([g113p2, g113p1, g113p3, g113p8] : List (Rule (edge g113))).get 25 10 13 (by decide) middle28

def g0p6 : Rule (edge g0) :=
  labelled_rule g0 g14 g113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg14) (by exact @boundg113) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PortPilot
