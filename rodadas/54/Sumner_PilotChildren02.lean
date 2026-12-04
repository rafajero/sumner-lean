import Sumner_PilotChildren01

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g47 : Edges 8 := [(0,7), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1)]

noncomputable def middle8grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g47) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g47) middle8grade 11 4 5 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,0,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g47) (edge g2) middle8grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g48 : Edges 6 := [(1,2), (1,3), (1,4), (5,0)]

def g49 : Edges 4 := [(0,1), (0,2), (0,3)]

def g49p0 : Rule (edge g49) :=
  labelled_rule g49 g10 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg10) (by exact @boundg7) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 6 :=
  by_window ([g49p0] : List (Rule (edge g49))).get 6 0 3 (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 6 :=
  combine_pieces g48 g49 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    6 2 (by exact @boundg49) (by exact @boundg14) (by decide) (by decide)

def g46p1 : Rule (edge g46) :=
  labelled_rule g46 g48 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg48) (by exact @boundg2) (by decide) (by decide)

def g46p2 : Rule (edge g46) :=
  labelled_rule g46 g10 g45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg45) (by decide) (by decide)

def g46p3 : Rule (edge g46) :=
  labelled_rule g46 g39 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg39) (by exact @boundg10) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 11 :=
  ScoreSeed.by_scores ([g46p1, g46p2, g46p3] : List (Rule (edge g46))).get 11 5 6 (by decide) (PortOrder.turn_middle (D:=edge g46) (E:=edge g47) (by decide) middle8 (by decide))

def g43p6 : Rule (edge g43) :=
  labelled_rule g43 g10 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg10) (by exact @boundg46) (by decide) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  ScoreSeed.by_scores ([g43p1, g43p2, g43p3, g43p6] : List (Rule (edge g43))).get 12 5 6 (by decide) middle7

def g3p8 : Rule (edge g3) :=
  labelled_rule g3 g10 g43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg43) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 14 :=
  ScoreSeed.by_scores ([g3p2, g3p1, g3p3, g3p8] : List (Rule (edge g3))).get 14 5 7 (by decide) middle0

theorem boundg1 : Universal (edge g1) 17 :=
  combine_pieces g1 g3 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 7 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

def g0p1 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g50 : Edges 15 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,0)]

def g51 : Edges 12 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,0)]

noncomputable def middle9grade : Fin 12 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g51) 17 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g51) middle9grade 17 6 9 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (10,0,false,0), (11,0,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g51) (edge g2) middle9grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52 : Edges 10 := [(0,1), (0,3), (1,2), (3,7), (8,0), (9,0)]

def g53 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,0), (6,0)]

def g54 : Edges 4 := [(0,1), (2,3)]

theorem boundg54 : Universal (edge g54) 4 :=
  combine_pieces g54 g9 g9 ([.inl 0, .inl 1, .inr 0, .inr 1]).get
    2 2 (by exact @boundg9) (by exact @boundg9) (by decide) (by decide)

def g53p0 : Rule (edge g53) :=
  labelled_rule g53 g8 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg8) (by exact @boundg54) (by decide) (by decide)

def g55 : Edges 6 := [(0,1), (0,3), (1,2), (3,4), (5,0)]

noncomputable def middle10grade : Fin 6 → ℕ := ([3, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g55) 7 3 3 := by
  intro R ht deg
  apply ScoreSeed.run (edge g55) middle10grade 7 3 3 {0}
    [(1,0,true,0), (3,0,true,0), (2,1,true,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g55) (edge g2) middle10grade {0} ([0, 0, 0, 0, 0, 0]).get
    1 3 3 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g55p0 : Rule (edge g55) :=
  labelled_rule g55 g2 g54 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg54) (by decide) (by decide)

def g55p1 : Rule (edge g55) :=
  labelled_rule g55 g11 g2 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg11) (by exact @boundg2) (by decide) (by decide)

def g56 : Edges 5 := [(0,1), (0,2), (2,3), (4,0)]

theorem boundg56 : Universal (edge g56) 5 :=
  PortSmall.certified g56 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 3, 4, 0]).get, ([1, 4, 2, 3, 0]).get, ([2, 0, 3, 4, 1]).get, ([0, 1, 2, 3, 4]).get, ([0, 2, 4, 1, 3]).get, ([3, 4, 1, 2, 0]).get] (by decide) (by decide) (by decide)

def g55p2 : Rule (edge g55) :=
  labelled_rule g55 g56 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg56) (by exact @boundg10) (by decide) (by decide)

def g57 : Edges 5 := [(0,1), (0,3), (1,2), (3,4)]

theorem boundg57 : Universal (edge g57) 5 :=
  PortSmall.certified g57 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([2, 0, 1, 3, 4]).get, ([0, 1, 4, 2, 3]).get, ([3, 0, 2, 4, 1]).get] (by decide) (by decide) (by decide)

def g55p5 : Rule (edge g55) :=
  labelled_rule g55 g10 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg10) (by exact @boundg57) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 7 :=
  ScoreSeed.by_scores ([g55p0, g55p1, g55p2, g55p5] : List (Rule (edge g55))).get 7 3 3 (by decide) middle10

def g53p5 : Rule (edge g53) :=
  labelled_rule g53 g10 g55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg55) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 9 :=
  by_window ([g53p0, g53p5] : List (Rule (edge g53))).get 9 0 4 (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 10 :=
  combine_pieces g52 g53 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg53) (by exact @boundg7) (by decide) (by decide)

def g51p4 : Rule (edge g51) :=
  labelled_rule g51 g2 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg52) (by decide) (by decide)

def g58 : Edges 10 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0), (9,0)]

theorem boundg58 : Universal (edge g58) 11 :=
  combine_pieces g58 g4 g6 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 6 (by exact @boundg4) (by exact @boundg6) (by decide) (by decide)

def g51p3 : Rule (edge g51) :=
  labelled_rule g51 g58 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    11 1 (by exact @boundg58) (by exact @boundg2) (by decide) (by decide)

def g59 : Edges 11 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0), (10,0)]

noncomputable def middle11grade : Fin 11 → ℕ := ([0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g59) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g59) middle11grade 16 6 8 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (0,2,false,0), (1,0,true,0), (8,2,true,0), (9,0,false,0), (10,0,false,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g59) (edge g2) middle11grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g60 : Edges 9 := [(0,1), (0,2), (2,6), (7,0), (8,0)]

def g61 : Edges 6 := [(0,1), (0,2), (2,3), (4,0), (5,0)]

def g62 : Edges 3 := [(1,2)]

theorem boundg62 : Universal (edge g62) 3 :=
  combine_pieces g62 g2 g9 ([.inl 0, .inr 0, .inr 1]).get
    1 2 (by exact @boundg2) (by exact @boundg9) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g8 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg8) (by exact @boundg62) (by decide) (by decide)

def g61p4 : Rule (edge g61) :=
  labelled_rule g61 g10 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg56) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 7 :=
  by_window ([g61p0, g61p4] : List (Rule (edge g61))).get 7 0 3 (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 9 :=
  combine_pieces g60 g61 g7 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg61) (by exact @boundg7) (by decide) (by decide)

def g59p3 : Rule (edge g59) :=
  labelled_rule g59 g2 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg60) (by decide) (by decide)

def g63 : Edges 9 := [(0,1), (2,3), (2,4), (2,5), (6,2), (7,0), (8,0)]

def g64 : Edges 4 := [(0,1), (2,0), (3,0)]

def g64p0 : Rule (edge g64) :=
  labelled_rule g64 g8 g2 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1]).get
    2 1 (by exact @boundg8) (by exact @boundg2) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 5 :=
  by_window ([g64p0] : List (Rule (edge g64))).get 5 2 1 (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 10 :=
  combine_pieces g63 g4 g64 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    7 5 (by exact @boundg4) (by exact @boundg64) (by decide) (by decide)

def g59p2 : Rule (edge g59) :=
  labelled_rule g59 g63 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    10 1 (by exact @boundg63) (by exact @boundg2) (by decide) (by decide)

def g59p1 : Rule (edge g59) :=
  labelled_rule g59 g3 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg3) (by exact @boundg10) (by decide) (by decide)

def g65 : Edges 10 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0), (9,0)]

noncomputable def middle12grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g65) 15 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g65) middle12grade 15 6 8 {0}
    [(2,0,true,0), (8,0,false,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,0,false,0), (7,2,true,0), (1,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g65) (edge g2) middle12grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g65p3 : Rule (edge g65) :=
  labelled_rule g65 g10 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg60) (by decide) (by decide)

def g66 : Edges 8 := [(0,1), (2,3), (2,4), (2,5), (6,0), (7,0)]

theorem boundg66 : Universal (edge g66) 9 :=
  combine_pieces g66 g49 g64 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3]).get
    6 5 (by exact @boundg49) (by exact @boundg64) (by decide) (by decide)

def g65p2 : Rule (edge g65) :=
  labelled_rule g65 g66 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    9 1 (by exact @boundg66) (by exact @boundg2) (by decide) (by decide)

def g67 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0), (8,0)]

noncomputable def middle13grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g67) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g67) middle13grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,false,0), (8,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g67) (edge g2) middle13grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g10 g5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg5) (by decide) (by decide)

def g68 : Edges 7 := [(1,2), (1,3), (1,4), (5,0), (6,0)]

theorem boundg68 : Universal (edge g68) 8 :=
  combine_pieces g68 g49 g13 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    6 4 (by exact @boundg49) (by exact @boundg13) (by decide) (by decide)

def g67p1 : Rule (edge g67) :=
  labelled_rule g67 g68 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg68) (by exact @boundg2) (by decide) (by decide)

def g69 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0), (7,0)]

noncomputable def middle14grade : Fin 8 → ℕ := ([6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g69) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g69) middle14grade 12 5 6 {0}
    [(1,0,true,0), (6,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (7,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g69) (edge g2) middle14grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g69p2 : Rule (edge g69) :=
  labelled_rule g69 g10 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg16) (by decide) (by decide)

def g70 : Edges 6 := [(1,2), (1,3), (4,0), (5,0)]

theorem boundg70 : Universal (edge g70) 7 :=
  combine_pieces g70 g13 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 4 (by exact @boundg13) (by exact @boundg42) (by decide) (by decide)

def g69p1 : Rule (edge g69) :=
  labelled_rule g69 g70 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    7 1 (by exact @boundg70) (by exact @boundg2) (by decide) (by decide)

def g69p3 : Rule (edge g69) :=
  labelled_rule g69 g21 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg21) (by exact @boundg10) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 12 :=
  ScoreSeed.by_scores ([g69p2, g69p1, g69p3] : List (Rule (edge g69))).get 12 5 6 (by decide) middle14

def g67p3 : Rule (edge g67) :=
  labelled_rule g67 g69 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @boundg69) (by exact @boundg10) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 14 :=
  ScoreSeed.by_scores ([g67p2, g67p1, g67p3] : List (Rule (edge g67))).get 14 6 7 (by decide) middle13

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g67 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @boundg67) (by exact @boundg10) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 15 :=
  ScoreSeed.by_scores ([g65p3, g65p2, g65p1] : List (Rule (edge g65))).get 15 6 8 (by decide) middle12

def g59p7 : Rule (edge g59) :=
  labelled_rule g59 g10 g65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg10) (by exact @boundg65) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 16 :=
  ScoreSeed.by_scores ([g59p3, g59p2, g59p1, g59p7] : List (Rule (edge g59))).get 16 6 8 (by decide) middle11

def g51p2 : Rule (edge g51) :=
  labelled_rule g51 g59 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg59) (by exact @boundg10) (by decide) (by decide)

def g71 : Edges 11 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0), (10,0)]

def g72 : Edges 11 := [(0,9), (0,10), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3)]

noncomputable def middle15grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g72) 16 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g72) middle15grade 16 6 9 {0}
    [(1,0,false,0), (3,0,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (2,1,false,0), (8,3,false,0), (9,0,true,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g72) (edge g2) middle15grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g71p4 : Rule (edge g71) :=
  labelled_rule g71 g10 g52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg52) (by decide) (by decide)

def g73 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0), (8,0)]

theorem boundg73 : Universal (edge g73) 10 :=
  combine_pieces g73 g49 g6 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 6 (by exact @boundg49) (by exact @boundg6) (by decide) (by decide)

def g71p3 : Rule (edge g71) :=
  labelled_rule g71 g73 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    10 1 (by exact @boundg73) (by exact @boundg2) (by decide) (by decide)

def g71p2 : Rule (edge g71) :=
  labelled_rule g71 g65 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg65) (by exact @boundg10) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 16 :=
  ScoreSeed.by_scores ([g71p4, g71p3, g71p2] : List (Rule (edge g71))).get 16 6 9 (by decide) (PortOrder.turn_middle (D:=edge g71) (E:=edge g72) (by decide) middle15 (by decide))

def g51p8 : Rule (edge g51) :=
  labelled_rule g51 g10 g71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg71) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 17 :=
  ScoreSeed.by_scores ([g51p4, g51p3, g51p2, g51p8] : List (Rule (edge g51))).get 17 6 9 (by decide) middle9

theorem boundg50 : Universal (edge g50) 17 :=
  combine_pieces g50 g51 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg51) (by exact @boundg7) (by decide) (by decide)

def g0p2 : Rule (edge g0) :=
  labelled_rule g0 g2 g50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @boundg2) (by exact @boundg50) (by decide) (by decide)

def g74 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,0)]

noncomputable def middle16grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g74) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g74) middle16grade 26 11 14 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (13,7,true,0), (1,0,true,0), (14,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (15,0,false,0), (6,1,true,0), (5,2,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g74) (edge g2) middle16grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g75 : Edges 14 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,0)]

theorem boundg75 : Universal (edge g75) 15 :=
  combine_pieces g75 g3 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 5 (by exact @boundg3) (by exact @boundg18) (by decide) (by decide)

def g74p1 : Rule (edge g74) :=
  labelled_rule g74 g75 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 1 (by exact @boundg75) (by exact @boundg2) (by decide) (by decide)

def g76 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,11), (12,0), (13,0)]

def g77 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,0), (10,0)]

noncomputable def middle17grade : Fin 11 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g77) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g77) middle17grade 15 5 7 {0}
    [(1,0,true,0), (7,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (8,7,true,0), (6,1,true,0), (9,0,false,0), (10,0,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g77) (edge g2) middle17grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g78 : Edges 8 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,7)]

def g79 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (4,1)]

def g80 : Edges 4 := [(0,3)]

theorem boundg80 : Universal (edge g80) 4 :=
  combine_pieces g80 g9 g8 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg9) (by exact @boundg8) (by decide) (by decide)

def g79p1 : Rule (edge g79) :=
  labelled_rule g79 g2 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg80) (by decide) (by decide)

def g81 : Edges 5 := [(0,4), (1,0), (1,2), (1,3)]

def g81p2 : Rule (edge g81) :=
  labelled_rule g81 g22 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3]).get
    4 0 (by exact @boundg22) (by exact @boundg10) (by decide) (by decide)

noncomputable def a0roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 0 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

noncomputable def a0 : PortOrder.Rule (edge g81) :=
  PortOrder.labelled g81 (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 3)
    (PortOrder.forests g10 g8 g10 g2) (PortOrder.four_bounds g10 g8 g10 g2 (by exact @boundg10) (by exact @boundg8) (by exact @boundg10) (by exact @boundg2))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g81.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g8 g10 g2) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 7 :=
  PortOrder.by_crossing ([g81p2] : List (Rule (edge g81))).get ([a0] : List (PortOrder.Rule (edge g81))).get 7 3 (by decide) (by decide) (by decide)

def g79p4 : Rule (edge g79) :=
  labelled_rule g79 g10 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 7 (by exact @boundg10) (by exact @boundg81) (by decide) (by decide)

theorem boundg79 : Universal (edge g79) 8 :=
  by_window ([g79p1, g79p4] : List (Rule (edge g79))).get 8 0 4 (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 8 :=
  combine_pieces g78 g79 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg79) (by exact @boundg9) (by decide) (by decide)

def g77p0 : Rule (edge g77) :=
  labelled_rule g77 g8 g78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg8) (by exact @boundg78) (by decide) (by decide)

def g82 : Edges 9 := [(0,5), (1,2), (1,3), (4,1), (5,6), (7,0), (8,0)]

theorem boundg82 : Universal (edge g82) 10 :=
  combine_pieces g82 g6 g18 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @boundg6) (by exact @boundg18) (by decide) (by decide)

def g77p1 : Rule (edge g77) :=
  labelled_rule g77 g82 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg82) (by exact @boundg2) (by decide) (by decide)

def g83 : Edges 9 := [(0,1), (0,5), (1,4), (5,6), (7,0), (8,0)]

theorem boundg83 : Universal (edge g83) 9 :=
  combine_pieces g83 g53 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @boundg53) (by exact @boundg8) (by decide) (by decide)

def g77p2 : Rule (edge g77) :=
  labelled_rule g77 g2 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg83) (by decide) (by decide)

def g84 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7), (8,0), (9,0)]

def g85 : Edges 7 := [(0,4), (1,0), (1,2), (3,1), (5,6)]

theorem boundg85 : Universal (edge g85) 7 :=
  combine_pieces g85 g20 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    5 2 (by exact @boundg20) (by exact @boundg9) (by decide) (by decide)

def g84p0 : Rule (edge g84) :=
  labelled_rule g84 g8 g85 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg8) (by exact @boundg85) (by decide) (by decide)

def g86 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0), (8,0)]

def g87 : Edges 6 := [(0,3), (1,0), (1,2), (4,5)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
