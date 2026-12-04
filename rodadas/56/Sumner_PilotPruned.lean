import Sumner_PortPilot

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotPruned
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g0 : Edges 14 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8)]

def g1 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1)]

def g2 : Edges 1 := []

def g3 : Edges 5 := [(0,4)]

theorem boundg2 : Universal (edge g2) 1 :=
  linear g2 ([0]).get (by decide) (by decide)

def g4 : Edges 2 := [(0,1)]

def g5 : Edges 3 := []

theorem boundg4 : Universal (edge g4) 2 :=
  linear g4 ([0, 1]).get (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 3 :=
  linear g5 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 5 :=
  combine_pieces g3 g4 g5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

def g1p1 : Rule (edge g1) :=
  labelled_rule g1 g2 g3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg3) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 11 :=
  by_window ([g1p1] : List (Rule (edge g1))).get 11 1 5 (by decide) (by decide)

theorem boundg0 : Universal (edge g0) 18 :=
  combine_pieces g0 g1 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    11 11 (by exact @boundg1) (by exact @boundg1) (by decide) (by decide)

abbrev forest := g0
theorem forest_bound : Universal (edge forest) 18 := by
  intro V _ R ht room; exact boundg0 R ht (by omega)

def g6 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9)]

def g7 : Edges 13 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

def g8 : Edges 10 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

noncomputable def middle0grade : Fin 10 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle0 : PortOrder.Middle (edge g8) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g8) middle0grade 14 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g8) (edge g2) middle0grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g9 : Edges 8 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3)]

def g10 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

def g11 : Edges 3 := [(0,1), (1,2)]

def g10p0 : Rule (edge g10) :=
  labelled_rule g10 g2 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0]).get
    1 3 (by exact @boundg2) (by exact @boundg5) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 7 :=
  by_window ([g10p0] : List (Rule (edge g10))).get 7 1 3 (by decide) (by decide)

theorem boundg11 : Universal (edge g11) 3 :=
  linear g11 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 8 :=
  combine_pieces g9 g10 g11 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 3 (by exact @boundg10) (by exact @boundg11) (by decide) (by decide)

def g8p3 : Rule (edge g8) :=
  labelled_rule g8 g9 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0)]).get
    8 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g12 : Edges 8 := [(0,1), (0,3), (1,2), (3,7)]

def g13 : Edges 5 := [(0,1), (0,3), (1,2), (3,4)]

theorem boundg13 : Universal (edge g13) 5 :=
  PortSmall.certified g13 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([2, 0, 1, 3, 4]).get, ([0, 1, 4, 2, 3]).get, ([3, 0, 2, 4, 1]).get] (by decide) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 8 :=
  combine_pieces g12 g13 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4]).get
    5 3 (by exact @boundg13) (by exact @boundg5) (by decide) (by decide)

def g8p4 : Rule (edge g8) :=
  labelled_rule g8 g2 g12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg12) (by decide) (by decide)

def g14 : Edges 0 := []

def g15 : Edges 9 := [(0,1), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3)]

theorem boundg14 : Universal (edge g14) 0 :=
  linear g14 ([]).get (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 11 :=
  combine_pieces g15 g1 g4 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @boundg1) (by exact @boundg4) (by decide) (by decide)

def g8p0 : Rule (edge g8) :=
  labelled_rule g8 g14 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

def g16 : Edges 9 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3)]

noncomputable def middle1grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle1 : PortOrder.Middle (edge g16) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g16) middle1grade 12 5 6 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (6,3,true,0), (8,2,true,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g16) (edge g2) middle1grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g17 : Edges 7 := [(0,1), (2,3), (2,4), (2,5), (6,2)]

theorem boundg17 : Universal (edge g17) 7 :=
  combine_pieces g17 g10 g4 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @boundg10) (by exact @boundg4) (by decide) (by decide)

def g16p2 : Rule (edge g16) :=
  labelled_rule g16 g17 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0)]).get
    7 1 (by exact @boundg17) (by exact @boundg2) (by decide) (by decide)

def g18 : Edges 7 := [(0,1), (0,2), (2,6)]

def g19 : Edges 4 := [(0,1), (0,2), (2,3)]

def g19p1 : Rule (edge g19) :=
  labelled_rule g19 g11 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2]).get
    3 0 (by exact @boundg11) (by exact @boundg14) (by decide) (by decide)

def g19p2 : Rule (edge g19) :=
  labelled_rule g19 g4 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0)]).get
    2 1 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 4 :=
  by_window ([g19p1, g19p2] : List (Rule (edge g19))).get 4 2 0 (by decide) (by decide)

theorem boundg18 : Universal (edge g18) 7 :=
  combine_pieces g18 g19 g5 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    4 3 (by exact @boundg19) (by exact @boundg5) (by decide) (by decide)

def g16p3 : Rule (edge g16) :=
  labelled_rule g16 g2 g18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg18) (by decide) (by decide)

def g20 : Edges 8 := [(1,7), (2,1), (2,3), (2,4), (2,5), (6,2)]

theorem boundg20 : Universal (edge g20) 11 :=
  combine_pieces g20 g1 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g16p0 : Rule (edge g16) :=
  labelled_rule g16 g14 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg14) (by exact @boundg20) (by decide) (by decide)

def g21 : Edges 8 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2)]

noncomputable def middle2grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g21) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g21) middle2grade 11 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g21) (edge g2) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g22 : Edges 6 := [(0,1), (1,5)]

theorem boundg22 : Universal (edge g22) 6 :=
  combine_pieces g22 g11 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2]).get
    3 3 (by exact @boundg11) (by exact @boundg5) (by decide) (by decide)

def g21p2 : Rule (edge g21) :=
  labelled_rule g21 g2 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg22) (by decide) (by decide)

def g23 : Edges 6 := [(1,2), (1,3), (1,4), (5,1)]

theorem boundg23 : Universal (edge g23) 7 :=
  combine_pieces g23 g10 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 1 (by exact @boundg10) (by exact @boundg2) (by decide) (by decide)

def g21p1 : Rule (edge g21) :=
  labelled_rule g21 g23 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    7 1 (by exact @boundg23) (by exact @boundg2) (by decide) (by decide)

def g24 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2)]

noncomputable def middle3grade : Fin 7 → ℕ := ([0, 0, 4, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g24) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g24) middle3grade 9 4 4 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (5,2,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g24) (edge g2) middle3grade {2} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g25 : Edges 5 := [(1,2), (1,3), (4,1)]

def g26 : Edges 4 := [(0,1), (0,2), (3,0)]

def g27 : Edges 2 := []

theorem boundg27 : Universal (edge g27) 2 :=
  linear g27 ([0, 1]).get (by decide) (by decide)

def g26p0 : Rule (edge g26) :=
  labelled_rule g26 g2 g27 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg2) (by exact @boundg27) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 5 :=
  by_window ([g26p0] : List (Rule (edge g26))).get 5 1 2 (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 5 :=
  combine_pieces g25 g26 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 1 (by exact @boundg26) (by exact @boundg2) (by decide) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g25 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg25) (by exact @boundg2) (by decide) (by decide)

def g28 : Edges 5 := [(0,1), (1,4)]

theorem boundg28 : Universal (edge g28) 5 :=
  combine_pieces g28 g11 g27 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    3 2 (by exact @boundg11) (by exact @boundg27) (by decide) (by decide)

def g24p2 : Rule (edge g24) :=
  labelled_rule g24 g2 g28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg28) (by decide) (by decide)

def g29 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (4,1)]

def g30 : Edges 4 := [(0,3)]

theorem boundg30 : Universal (edge g30) 4 :=
  combine_pieces g30 g4 g27 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg4) (by exact @boundg27) (by decide) (by decide)

def g29p1 : Rule (edge g29) :=
  labelled_rule g29 g2 g30 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg30) (by decide) (by decide)

def g31 : Edges 5 := [(0,4), (1,0), (1,2), (1,3)]

def g32 : Edges 4 := [(0,3), (1,0), (1,2)]

def g32p0 : Rule (edge g32) :=
  labelled_rule g32 g4 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inr (.inl 0)]).get
    2 1 (by exact @boundg4) (by exact @boundg2) (by decide) (by decide)

def g33 : Edges 3 := [(0,2), (1,0)]

theorem boundg33 : Universal (edge g33) 3 :=
  linear g33 ([1, 0, 2]).get (by decide) (by decide)

def g32p2 : Rule (edge g32) :=
  labelled_rule g32 g33 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2]).get
    3 0 (by exact @boundg33) (by exact @boundg14) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 4 :=
  by_window ([g32p0, g32p2] : List (Rule (edge g32))).get 4 2 0 (by decide) (by decide)

def g31p2 : Rule (edge g31) :=
  labelled_rule g31 g32 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3]).get
    4 0 (by exact @boundg32) (by exact @boundg14) (by decide) (by decide)

noncomputable def a0roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 0 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g31) :=
  PortOrder.labelled g31 (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 3)
    (PortOrder.forests g14 g27 g14 g2) (PortOrder.four_bounds g14 g27 g14 g2 (by exact @boundg14) (by exact @boundg27) (by exact @boundg14) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g27 g14 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg31 : Universal (edge g31) 7 :=
  PortOrder.by_crossing ([g31p2] : List (Rule (edge g31))).get ([a0] : List (PortOrder.Rule (edge g31))).get 7 3 (by decide) (by decide) (by decide)

def g29p4 : Rule (edge g29) :=
  labelled_rule g29 g14 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 7 (by exact @boundg14) (by exact @boundg31) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 8 :=
  by_window ([g29p1, g29p4] : List (Rule (edge g29))).get 8 0 4 (by decide) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g14 g29 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg14) (by exact @boundg29) (by decide) (by decide)

def g34 : Edges 6 := [(0,1), (1,5), (2,1), (2,3), (4,2)]

noncomputable def middle4grade : Fin 6 → ℕ := ([0, 3, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g34) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g34) middle4grade 7 3 3 {1}
    [(0,1,false,0), (2,1,false,0), (3,2,true,0), (5,1,true,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g34) (edge g2) middle4grade {1} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g35 : Edges 5 := [(0,4), (1,0), (1,2), (3,1)]

theorem boundg35 : Universal (edge g35) 5 :=
  PortSmall.certified g35 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 3, 4, 2, 1]).get, ([1, 0, 3, 4, 2]).get, ([0, 2, 3, 1, 4]).get, ([1, 3, 4, 0, 2]).get, ([3, 1, 2, 0, 4]).get] (by decide) (by decide) (by decide)

def g34p0 : Rule (edge g34) :=
  labelled_rule g34 g14 g35 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg14) (by exact @boundg35) (by decide) (by decide)

def g36 : Edges 4 := [(1,2), (3,1)]

def g37 : Edges 3 := [(0,1), (2,0)]

theorem boundg37 : Universal (edge g37) 3 :=
  linear g37 ([1, 2, 0]).get (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 4 :=
  combine_pieces g36 g2 g37 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg2) (by exact @boundg37) (by decide) (by decide)

def g34p1 : Rule (edge g34) :=
  labelled_rule g34 g36 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg36) (by exact @boundg2) (by decide) (by decide)

def g38 : Edges 4 := [(0,1), (1,3)]

theorem boundg38 : Universal (edge g38) 4 :=
  combine_pieces g38 g11 g2 ([.inl 0, .inl 1, .inr 0, .inl 2]).get
    3 1 (by exact @boundg11) (by exact @boundg2) (by decide) (by decide)

def g34p2 : Rule (edge g34) :=
  labelled_rule g34 g2 g38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg38) (by decide) (by decide)

def g39 : Edges 5 := [(0,1), (1,4), (2,1), (3,2)]

theorem boundg39 : Universal (edge g39) 5 :=
  PortSmall.certified g39 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 3, 2]).get, ([0, 1, 3, 2, 4]).get, ([2, 3, 1, 0, 4]).get] (by decide) (by decide) (by decide)

def g34p3 : Rule (edge g34) :=
  labelled_rule g34 g39 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg39) (by exact @boundg14) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 7 :=
  ScoreSeed.by_scores ([g34p0, g34p1, g34p2, g34p3] : List (Rule (edge g34))).get 7 3 3 (by decide) middle4

def g24p3 : Rule (edge g24) :=
  labelled_rule g24 g34 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg34) (by exact @boundg14) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 9 :=
  ScoreSeed.by_scores ([g24p1, g24p2, g24p0, g24p3] : List (Rule (edge g24))).get 9 4 4 (by decide) middle3

def g21p3 : Rule (edge g21) :=
  labelled_rule g21 g24 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg24) (by exact @boundg14) (by decide) (by decide)

def g40 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5)]

noncomputable def middle5grade : Fin 7 → ℕ := ([0, 0, 5, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g40) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g40) middle5grade 10 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (5,2,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g40) (edge g2) middle5grade {2} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g40p2 : Rule (edge g40) :=
  labelled_rule g40 g14 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg14) (by exact @boundg22) (by decide) (by decide)

def g41 : Edges 5 := [(1,2), (1,3), (1,4)]

def g42 : Edges 4 := [(0,1), (0,2), (0,3)]

def g42p0 : Rule (edge g42) :=
  labelled_rule g42 g14 g5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg14) (by exact @boundg5) (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 6 :=
  by_window ([g42p0] : List (Rule (edge g42))).get 6 0 3 (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 6 :=
  combine_pieces g41 g42 g2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg42) (by exact @boundg2) (by decide) (by decide)

def g40p1 : Rule (edge g40) :=
  labelled_rule g40 g41 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    6 1 (by exact @boundg41) (by exact @boundg2) (by decide) (by decide)

def g43 : Edges 6 := [(0,1), (1,5), (2,1), (2,3), (2,4)]

def g44 : Edges 4 := [(1,2), (1,3)]

def g45 : Edges 3 := [(0,1), (0,2)]

def g45p0 : Rule (edge g45) :=
  labelled_rule g45 g14 g27 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg14) (by exact @boundg27) (by decide) (by decide)

theorem boundg45 : Universal (edge g45) 4 :=
  by_window ([g45p0] : List (Rule (edge g45))).get 4 0 2 (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 4 :=
  combine_pieces g44 g45 g2 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg45) (by exact @boundg2) (by decide) (by decide)

def g43p1 : Rule (edge g43) :=
  labelled_rule g43 g44 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg44) (by exact @boundg2) (by decide) (by decide)

def g46 : Edges 5 := [(0,1), (1,4), (2,1), (2,3)]

theorem boundg46 : Universal (edge g46) 5 :=
  PortSmall.certified g46 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 3, 4, 2]).get, ([0, 3, 1, 2, 4]).get, ([1, 3, 2, 0, 4]).get, ([0, 2, 1, 3, 4]).get, ([4, 2, 0, 1, 3]).get] (by decide) (by decide) (by decide)

def g43p3 : Rule (edge g43) :=
  labelled_rule g43 g46 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg46) (by exact @boundg14) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 8 :=
  by_window ([g43p1, g43p3] : List (Rule (edge g43))).get 8 4 0 (by decide) (by decide)

def g40p3 : Rule (edge g40) :=
  labelled_rule g40 g43 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg43) (by exact @boundg14) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 10 :=
  ScoreSeed.by_scores ([g40p2, g40p1, g40p3] : List (Rule (edge g40))).get 10 4 5 (by decide) middle5

def g21p6 : Rule (edge g21) :=
  labelled_rule g21 g14 g40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 10 (by exact @boundg14) (by exact @boundg40) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 11 :=
  ScoreSeed.by_scores ([g21p2, g21p1, g21p3, g21p6] : List (Rule (edge g21))).get 11 4 5 (by decide) middle2

def g16p1 : Rule (edge g16) :=
  labelled_rule g16 g21 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg21) (by exact @boundg14) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 12 :=
  ScoreSeed.by_scores ([g16p2, g16p3, g16p0, g16p1] : List (Rule (edge g16))).get 12 5 6 (by decide) middle1

def g8p2 : Rule (edge g8) :=
  labelled_rule g8 g16 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg16) (by exact @boundg14) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 14 :=
  ScoreSeed.by_scores ([g8p3, g8p4, g8p0, g8p2] : List (Rule (edge g8))).get 14 6 7 (by decide) middle0

theorem boundg7 : Universal (edge g7) 14 :=
  combine_pieces g7 g8 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg8) (by exact @boundg5) (by decide) (by decide)

def g6p2 : Rule (edge g6) :=
  labelled_rule g6 g2 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg7) (by decide) (by decide)

def g6p0 : Rule (edge g6) :=
  labelled_rule g6 g14 g0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg14) (by exact @boundg0) (by decide) (by decide)

abbrev core := g6
theorem core_bound : Universal (edge core) 28 :=
  PortOrder.by_crossing ([g6p2, g6p0] : List (Rule (edge g6))).get ([] : List (PortOrder.Rule (edge g6))).get 28 14 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotPruned
