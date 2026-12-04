import Sumner_PilotChildren16

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g619p1 : Rule (edge g619) :=
  labelled_rule g619 g621 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg621) (by exact @boundg2) (by decide) (by decide)

def g622 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (2,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle163grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle163 : PortOrder.Middle (edge g622) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g622) middle163grade 22 9 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (13,2,true,0), (11,5,true,0), (4,1,true,0), (12,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g622) (edge g2) middle163grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g623 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (2,3), (2,11), (5,9), (10,0)]

def g624 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (2,8), (5,6), (7,0)]

noncomputable def middle164grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle164 : PortOrder.Middle (edge g624) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g624) middle164grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (8,2,true,0), (6,5,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g624) (edge g2) middle164grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g625 : Edges 7 := [(0,3), (1,0), (1,2), (1,6), (4,5)]

def g626 : Edges 5 := [(0,3), (1,0), (1,2), (1,4)]

def g626p2 : Rule (edge g626) :=
  labelled_rule g626 g616 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3]).get
    4 0 (by exact @boundg616) (by exact @boundg10) (by decide) (by decide)

noncomputable def a7roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 0 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

noncomputable def a7 : PortOrder.Rule (edge g626) :=
  PortOrder.labelled g626 (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 3)
    (PortOrder.forests g10 g8 g10 g2) (PortOrder.four_bounds g10 g8 g10 g2 (by exact @boundg10) (by exact @boundg8) (by exact @boundg10) (by exact @boundg2))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g626.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g8 g10 g2) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg626 : Universal (edge g626) 7 :=
  PortOrder.by_crossing ([g626p2] : List (Rule (edge g626))).get ([a7] : List (PortOrder.Rule (edge g626))).get 7 3 (by decide) (by decide) (by decide)

theorem boundg625 : Universal (edge g625) 7 :=
  combine_pieces g625 g626 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    7 2 (by exact @boundg626) (by exact @boundg9) (by decide) (by decide)

def g624p0 : Rule (edge g624) :=
  labelled_rule g624 g2 g625 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg625) (by decide) (by decide)

def g627 : Edges 7 := [(0,3), (1,2), (1,6), (3,4), (5,0)]

theorem boundg627 : Universal (edge g627) 7 :=
  combine_pieces g627 g42 g11 ([.inr 0, .inl 0, .inl 1, .inr 1, .inr 2, .inr 3, .inl 2]).get
    4 4 (by exact @boundg42) (by exact @boundg11) (by decide) (by decide)

def g624p1 : Rule (edge g624) :=
  labelled_rule g624 g627 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg627) (by exact @boundg2) (by decide) (by decide)

def g628 : Edges 8 := [(0,1), (0,4), (1,3), (4,5), (6,0)]

theorem boundg628 : Universal (edge g628) 8 :=
  combine_pieces g628 g55 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1]).get
    7 2 (by exact @boundg55) (by exact @boundg8) (by decide) (by decide)

def g624p2 : Rule (edge g624) :=
  labelled_rule g624 g10 g628 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg628) (by decide) (by decide)

def g629 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (2,7), (4,5), (6,0)]

noncomputable def middle165grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle165 : PortOrder.Middle (edge g629) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g629) middle165grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (7,2,true,0), (5,4,true,0), (6,0,false,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g629) (edge g2) middle165grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g630 : Edges 6 := [(0,2), (1,0), (1,5), (3,4)]

theorem boundg630 : Universal (edge g630) 6 :=
  combine_pieces g630 g616 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    4 2 (by exact @boundg616) (by exact @boundg9) (by decide) (by decide)

def g629p0 : Rule (edge g629) :=
  labelled_rule g629 g2 g630 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg630) (by decide) (by decide)

def g631 : Edges 6 := [(0,2), (1,5), (2,3), (4,0)]

theorem boundg631 : Universal (edge g631) 6 :=
  combine_pieces g631 g11 g9 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inr 1]).get
    4 2 (by exact @boundg11) (by exact @boundg9) (by decide) (by decide)

def g629p1 : Rule (edge g629) :=
  labelled_rule g629 g631 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg631) (by exact @boundg2) (by decide) (by decide)

def g632 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,0)]

theorem boundg632 : Universal (edge g632) 7 :=
  combine_pieces g632 g55 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg55) (by exact @boundg2) (by decide) (by decide)

def g629p2 : Rule (edge g629) :=
  labelled_rule g629 g10 g632 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg632) (by decide) (by decide)

def g633 : Edges 7 := [(0,1), (0,3), (2,1), (2,6), (3,4), (5,0)]

noncomputable def middle166grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle166 : PortOrder.Middle (edge g633) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g633) middle166grade 9 4 4 {0}
    [(1,0,true,0), (3,0,true,0), (2,1,false,0), (6,2,true,0), (4,3,true,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g633) (edge g2) middle166grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g634 : Edges 5 := [(1,0), (1,4), (2,3)]

def g635 : Edges 3 := [(1,0), (1,2)]

def g635p1 : Rule (edge g635) :=
  labelled_rule g635 g10 g8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1)]).get
    0 2 (by exact @boundg10) (by exact @boundg8) (by decide) (by decide)

theorem boundg635 : Universal (edge g635) 4 :=
  by_window ([g635p1] : List (Rule (edge g635))).get 4 0 2 (by decide) (by decide)

theorem boundg634 : Universal (edge g634) 5 :=
  combine_pieces g634 g635 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]).get
    4 2 (by exact @boundg635) (by exact @boundg9) (by decide) (by decide)

def g633p0 : Rule (edge g633) :=
  labelled_rule g633 g2 g634 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg634) (by decide) (by decide)

def g633p1 : Rule (edge g633) :=
  labelled_rule g633 g631 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg631) (by exact @boundg10) (by decide) (by decide)

def g636 : Edges 6 := [(0,1), (0,2), (2,3), (4,0)]

theorem boundg636 : Universal (edge g636) 6 :=
  combine_pieces g636 g56 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg56) (by exact @boundg2) (by decide) (by decide)

def g633p2 : Rule (edge g633) :=
  labelled_rule g633 g10 g636 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg636) (by decide) (by decide)

def g633p3 : Rule (edge g633) :=
  labelled_rule g633 g618 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg618) (by exact @boundg2) (by decide) (by decide)

theorem boundg633 : Universal (edge g633) 9 :=
  ScoreSeed.by_scores ([g633p0, g633p1, g633p2, g633p3] : List (Rule (edge g633))).get 9 4 4 (by decide) middle166

def g629p3 : Rule (edge g629) :=
  labelled_rule g629 g633 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg633) (by exact @boundg10) (by decide) (by decide)

theorem boundg629 : Universal (edge g629) 10 :=
  ScoreSeed.by_scores ([g629p0, g629p1, g629p2, g629p3] : List (Rule (edge g629))).get 10 4 5 (by decide) middle165

def g624p3 : Rule (edge g624) :=
  labelled_rule g624 g629 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg629) (by exact @boundg10) (by decide) (by decide)

theorem boundg624 : Universal (edge g624) 12 :=
  ScoreSeed.by_scores ([g624p0, g624p1, g624p2, g624p3] : List (Rule (edge g624))).get 12 5 6 (by decide) middle164

theorem boundg623 : Universal (edge g623) 12 :=
  combine_pieces g623 g624 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg624) (by exact @boundg7) (by decide) (by decide)

def g622p6 : Rule (edge g622) :=
  labelled_rule g622 g2 g623 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg623) (by decide) (by decide)

def g637 : Edges 12 := [(0,3), (1,2), (1,11), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg637 : Universal (edge g637) 13 :=
  combine_pieces g637 g43 g42 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 2]).get
    12 4 (by exact @boundg43) (by exact @boundg42) (by decide) (by decide)

def g622p1 : Rule (edge g622) :=
  labelled_rule g622 g637 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg637) (by exact @boundg2) (by decide) (by decide)

def g638 : Edges 13 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg638 : Universal (edge g638) 15 :=
  combine_pieces g638 g536 g8 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 1]).get
    15 2 (by exact @boundg536) (by exact @boundg8) (by decide) (by decide)

def g622p2 : Rule (edge g622) :=
  labelled_rule g622 g10 g638 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg10) (by exact @boundg638) (by decide) (by decide)

def g639 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (2,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle167grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle167 : PortOrder.Middle (edge g639) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g639) middle167grade 20 8 10 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (2,1,false,0), (12,2,true,0), (10,4,true,0), (3,1,true,0), (11,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g639) (edge g2) middle167grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g640 : Edges 11 := [(0,2), (1,0), (1,10), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg640 : Universal (edge g640) 11 :=
  combine_pieces g640 g93 g616 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg616) (by decide) (by decide)

def g639p0 : Rule (edge g639) :=
  labelled_rule g639 g2 g640 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg640) (by decide) (by decide)

def g641 : Edges 11 := [(0,2), (1,10), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

theorem boundg641 : Universal (edge g641) 12 :=
  combine_pieces g641 g43 g9 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1]).get
    12 2 (by exact @boundg43) (by exact @boundg9) (by decide) (by decide)

def g639p1 : Rule (edge g639) :=
  labelled_rule g639 g641 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg641) (by exact @boundg2) (by decide) (by decide)

def g642 : Edges 12 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg642 : Universal (edge g642) 15 :=
  combine_pieces g642 g536 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    15 1 (by exact @boundg536) (by exact @boundg2) (by decide) (by decide)

def g639p2 : Rule (edge g639) :=
  labelled_rule g639 g10 g642 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg10) (by exact @boundg642) (by decide) (by decide)

def g643 : Edges 12 := [(0,1), (0,3), (2,1), (2,11), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle168grade : Fin 12 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle168 : PortOrder.Middle (edge g643) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g643) middle168grade 18 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (11,2,true,0), (9,3,true,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g643) (edge g2) middle168grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g644 : Edges 10 := [(0,1), (2,1), (2,9), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg644 : Universal (edge g644) 10 :=
  combine_pieces g644 g4 g618 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg618) (by decide) (by decide)

def g643p3 : Rule (edge g643) :=
  labelled_rule g643 g644 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg644) (by exact @boundg2) (by decide) (by decide)

def g645 : Edges 10 := [(0,1), (0,3), (2,1), (2,9), (3,7), (8,0)]

theorem boundg645 : Universal (edge g645) 10 :=
  combine_pieces g645 g633 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @boundg633) (by exact @boundg7) (by decide) (by decide)

def g643p4 : Rule (edge g643) :=
  labelled_rule g643 g2 g645 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg645) (by decide) (by decide)

def g643p1 : Rule (edge g643) :=
  labelled_rule g643 g641 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg641) (by exact @boundg10) (by decide) (by decide)

def g646 : Edges 11 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

theorem boundg646 : Universal (edge g646) 14 :=
  combine_pieces g646 g539 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0]).get
    14 1 (by exact @boundg539) (by exact @boundg2) (by decide) (by decide)

def g643p2 : Rule (edge g643) :=
  labelled_rule g643 g10 g646 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg10) (by exact @boundg646) (by decide) (by decide)

theorem boundg643 : Universal (edge g643) 18 :=
  ScoreSeed.by_scores ([g643p3, g643p4, g643p1, g643p2] : List (Rule (edge g643))).get 18 8 9 (by decide) middle168

def g639p3 : Rule (edge g639) :=
  labelled_rule g639 g643 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg643) (by exact @boundg10) (by decide) (by decide)

theorem boundg639 : Universal (edge g639) 20 :=
  ScoreSeed.by_scores ([g639p0, g639p1, g639p2, g639p3] : List (Rule (edge g639))).get 20 8 10 (by decide) middle167

def g622p3 : Rule (edge g622) :=
  labelled_rule g622 g639 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg639) (by exact @boundg10) (by decide) (by decide)

theorem boundg622 : Universal (edge g622) 22 :=
  ScoreSeed.by_scores ([g622p6, g622p1, g622p2, g622p3] : List (Rule (edge g622))).get 22 9 11 (by decide) middle163

def g619p3 : Rule (edge g619) :=
  labelled_rule g619 g622 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg622) (by exact @boundg10) (by decide) (by decide)

def g647 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (2,12), (6,10), (11,0)]

def g648 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (2,9), (6,7), (8,0)]

def g649 : Edges 10 := [(0,8), (1,0), (1,2), (3,2), (4,2), (5,1), (6,0), (7,6), (9,2)]

noncomputable def middle169grade : Fin 10 → ℕ := ([7, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle169 : PortOrder.Middle (edge g649) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g649) middle169grade 14 5 7 {0}
    [(1,0,false,0), (6,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (9,2,false,0), (7,6,false,0), (5,1,false,0), (8,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g649) (edge g2) middle169grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g650 : Edges 8 := [(0,4), (1,2), (1,3), (1,7), (4,5), (6,0)]

theorem boundg650 : Universal (edge g650) 8 :=
  combine_pieces g650 g49 g11 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inl 3]).get
    6 4 (by exact @boundg49) (by exact @boundg11) (by decide) (by decide)

def g648p1 : Rule (edge g648) :=
  labelled_rule g648 g650 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg650) (by exact @boundg2) (by decide) (by decide)

def g651 : Edges 9 := [(0,1), (0,5), (1,4), (5,6), (7,0)]

theorem boundg651 : Universal (edge g651) 9 :=
  combine_pieces g651 g55 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    7 3 (by exact @boundg55) (by exact @boundg7) (by decide) (by decide)

def g648p2 : Rule (edge g648) :=
  labelled_rule g648 g10 g651 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg651) (by decide) (by decide)

def g648p3 : Rule (edge g648) :=
  labelled_rule g648 g624 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg624) (by exact @boundg10) (by decide) (by decide)

theorem boundg648 : Universal (edge g648) 14 :=
  ScoreSeed.by_scores ([g648p1, g648p2, g648p3] : List (Rule (edge g648))).get 14 6 8 (by decide) (PortOrder.turn_middle (D:=edge g648) (E:=edge g649) (by decide) middle169 (by decide))

theorem boundg647 : Universal (edge g647) 14 :=
  combine_pieces g647 g648 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg648) (by exact @boundg7) (by decide) (by decide)

def g619p7 : Rule (edge g619) :=
  labelled_rule g619 g2 g647 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg647) (by decide) (by decide)

theorem boundg619 : Universal (edge g619) 25 :=
  ScoreSeed.by_scores ([g619p2, g619p1, g619p3, g619p7] : List (Rule (edge g619))).get 25 10 13 (by decide) middle162

def g601p3 : Rule (edge g601) :=
  labelled_rule g601 g619 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    25 0 (by exact @boundg619) (by exact @boundg10) (by decide) (by decide)

theorem boundg601 : Universal (edge g601) 27 :=
  ScoreSeed.by_scores ([g601p2, g601p7, g601p3] : List (Rule (edge g601))).get 27 11 14 (by decide) middle157

def g598p6 : Rule (edge g598) :=
  labelled_rule g598 g10 g601 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @boundg10) (by exact @boundg601) (by decide) (by decide)

def g652 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (1,7), (5,1)]

def g653 : Edges 6 := [(0,4)]

theorem boundg653 : Universal (edge g653) 6 :=
  combine_pieces g653 g9 g600 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inr 3]).get
    2 4 (by exact @boundg9) (by exact @boundg600) (by decide) (by decide)

def g652p1 : Rule (edge g652) :=
  labelled_rule g652 g2 g653 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg653) (by decide) (by decide)

theorem boundg652 : Universal (edge g652) 13 :=
  by_window ([g652p1] : List (Rule (edge g652))).get 13 1 6 (by decide) (by decide)

noncomputable def a8roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a8 : PortOrder.Rule (edge g598) :=
  PortOrder.labelled g598 (PortOrder.four 1 8 5 1) (PortOrder.four 1 13 7 1) (PortOrder.four 14 13 15 15)
    (PortOrder.forests g2 g652 g4 g2) (PortOrder.four_bounds g2 g652 g4 g2 (by exact @boundg2) (by exact @boundg652) (by exact @boundg4) (by exact @boundg2))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g598.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g652 g4 g2) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case2Out : Universal (edge g598) 32 :=
  PortOrder.by_crossing ([g598p2, g598p6] : List (Rule (edge g598))).get ([a8] : List (PortOrder.Rule (edge g598))).get 32 16 (by decide) (by decide) (by decide)

def g654 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0), (16,3)]

def g655 : Edges 15 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,2)]

def g656 : Edges 4 := [(3,0)]

theorem boundg656 : Universal (edge g656) 4 :=
  combine_pieces g656 g14 g8 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg14) (by exact @boundg8) (by decide) (by decide)

theorem boundg655 : Universal (edge g655) 15 :=
  combine_pieces g655 g536 g656 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3]).get
    15 4 (by exact @boundg536) (by exact @boundg656) (by decide) (by decide)

def g654p2 : Rule (edge g654) :=
  labelled_rule g654 g2 g655 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 15 (by exact @boundg2) (by exact @boundg655) (by decide) (by decide)

def g657 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,3)]

noncomputable def middle170grade : Fin 16 → ℕ := ([0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle170 : PortOrder.Middle (edge g657) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g657) middle170grade 26 10 14 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (15,3,false,0), (13,7,true,0), (14,0,false,0), (6,1,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g657) (edge g2) middle170grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g657p2 : Rule (edge g657) :=
  labelled_rule g657 g10 g655 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg10) (by exact @boundg655) (by decide) (by decide)

def g658 : Edges 14 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (7,9), (7,10), (11,7), (12,0), (13,3)]

def g659 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0), (8,3)]

noncomputable def middle171grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle171 : PortOrder.Middle (edge g659) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g659) middle171grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,3,false,0), (7,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g659) (edge g2) middle171grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g660 : Edges 8 := [(0,1), (1,5), (6,0), (7,2)]

theorem boundg660 : Universal (edge g660) 8 :=
  combine_pieces g660 g11 g656 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inr 3]).get
    4 4 (by exact @boundg11) (by exact @boundg656) (by decide) (by decide)

def g659p2 : Rule (edge g659) :=
  labelled_rule g659 g10 g660 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg660) (by decide) (by decide)

def g661 : Edges 7 := [(1,2), (1,3), (1,4), (5,0), (6,2)]

def g662 : Edges 5 := [(0,1), (0,2), (0,3), (4,1)]

def g662p0 : Rule (edge g662) :=
  labelled_rule g662 g10 g656 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg10) (by exact @boundg656) (by decide) (by decide)

theorem boundg662 : Universal (edge g662) 8 :=
  by_window ([g662p0] : List (Rule (edge g662))).get 8 0 4 (by decide) (by decide)

theorem boundg661 : Universal (edge g661) 8 :=
  combine_pieces g661 g662 g14 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inl 4]).get
    8 2 (by exact @boundg662) (by exact @boundg14) (by decide) (by decide)

def g659p1 : Rule (edge g659) :=
  labelled_rule g659 g661 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    8 1 (by exact @boundg661) (by exact @boundg2) (by decide) (by decide)

def g663 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (2,4), (6,0)]

theorem boundg663 : Universal (edge g663) 9 :=
  combine_pieces g663 g39 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg39) (by exact @boundg2) (by decide) (by decide)

def g659p3 : Rule (edge g659) :=
  labelled_rule g659 g663 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg663) (by exact @boundg10) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
