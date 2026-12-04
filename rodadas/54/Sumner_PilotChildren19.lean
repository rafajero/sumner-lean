import Sumner_PilotChildren18

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g697p2 : Rule (edge g697) :=
  labelled_rule g697 g10 g700 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg10) (by exact @boundg700) (by decide) (by decide)

theorem boundg697 : Universal (edge g697) 20 :=
  ScoreSeed.by_scores ([g697p0, g697p1, g697p2] : List (Rule (edge g697))).get 20 8 10 (by decide) middle181

def g692p4 : Rule (edge g692) :=
  labelled_rule g692 g697 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg697) (by exact @boundg10) (by decide) (by decide)

theorem boundg692 : Universal (edge g692) 21 :=
  ScoreSeed.by_scores ([g692p0, g692p1, g692p2, g692p4] : List (Rule (edge g692))).get 21 9 11 (by decide) middle180

def g689p4 : Rule (edge g689) :=
  labelled_rule g689 g692 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg692) (by exact @boundg10) (by decide) (by decide)

def g701 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (3,12), (6,10), (11,0)]

def g702 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (3,9), (6,7), (8,0)]

noncomputable def middle182grade : Fin 10 → ℕ := ([0, 7, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle182 : PortOrder.Middle (edge g702) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g702) middle182grade 14 6 7 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (9,3,true,0), (8,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g702) (edge g2) middle182grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g703 : Edges 8 := [(0,4), (1,0), (1,2), (1,3), (2,7), (5,6)]

def g704 : Edges 6 := [(0,4), (1,0), (1,2), (1,3), (2,5)]

def g704p0 : Rule (edge g704) :=
  labelled_rule g704 g688 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3]).get
    4 1 (by exact @boundg688) (by exact @boundg2) (by decide) (by decide)

def g704p3 : Rule (edge g704) :=
  labelled_rule g704 g694 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4]).get
    5 0 (by exact @boundg694) (by exact @boundg10) (by decide) (by decide)

theorem boundg704 : Universal (edge g704) 8 :=
  by_window ([g704p0, g704p3] : List (Rule (edge g704))).get 8 4 0 (by decide) (by decide)

theorem boundg703 : Universal (edge g703) 8 :=
  combine_pieces g703 g704 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    8 2 (by exact @boundg704) (by exact @boundg9) (by decide) (by decide)

def g702p0 : Rule (edge g702) :=
  labelled_rule g702 g2 g703 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg703) (by decide) (by decide)

def g705 : Edges 8 := [(0,4), (1,2), (1,3), (2,7), (4,5), (6,0)]

theorem boundg705 : Universal (edge g705) 8 :=
  combine_pieces g705 g11 g688 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inr 3]).get
    4 4 (by exact @boundg11) (by exact @boundg688) (by decide) (by decide)

def g702p1 : Rule (edge g702) :=
  labelled_rule g702 g705 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @boundg705) (by exact @boundg2) (by decide) (by decide)

def g706 : Edges 9 := [(0,1), (0,5), (1,4), (2,8), (5,6), (7,0)]

theorem boundg706 : Universal (edge g706) 9 :=
  combine_pieces g706 g55 g504 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2]).get
    7 3 (by exact @boundg55) (by exact @boundg504) (by decide) (by decide)

def g702p2 : Rule (edge g702) :=
  labelled_rule g702 g10 g706 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg706) (by decide) (by decide)

def g707 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (3,8), (5,6), (7,0)]

noncomputable def middle183grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle183 : PortOrder.Middle (edge g707) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g707) middle183grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,true,0), (8,3,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g707) (edge g2) middle183grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g708 : Edges 7 := [(0,3), (1,0), (1,2), (2,6), (4,5)]

theorem boundg708 : Universal (edge g708) 7 :=
  combine_pieces g708 g694 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg694) (by exact @boundg9) (by decide) (by decide)

def g707p0 : Rule (edge g707) :=
  labelled_rule g707 g2 g708 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg708) (by decide) (by decide)

def g709 : Edges 7 := [(0,3), (1,2), (2,6), (3,4), (5,0)]

theorem boundg709 : Universal (edge g709) 7 :=
  combine_pieces g709 g11 g181 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inr 2]).get
    4 3 (by exact @boundg11) (by exact @boundg181) (by decide) (by decide)

def g707p1 : Rule (edge g707) :=
  labelled_rule g707 g709 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg709) (by exact @boundg2) (by decide) (by decide)

def g710 : Edges 8 := [(0,1), (0,4), (1,3), (2,7), (4,5), (6,0)]

theorem boundg710 : Universal (edge g710) 8 :=
  combine_pieces g710 g55 g9 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1]).get
    7 2 (by exact @boundg55) (by exact @boundg9) (by decide) (by decide)

def g707p2 : Rule (edge g707) :=
  labelled_rule g707 g10 g710 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg710) (by decide) (by decide)

def g711 : Edges 8 := [(0,1), (0,4), (2,1), (2,3), (3,7), (4,5), (6,0)]

noncomputable def middle184grade : Fin 8 → ℕ := ([0, 0, 0, 5, 0, 0, 0, 0]).get

theorem middle184 : PortOrder.Middle (edge g711) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g711) middle184grade 11 4 5 {3}
    [(2,3,false,0), (1,2,true,0), (0,1,false,0), (4,0,true,0), (5,4,true,0), (7,3,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g711) (edge g2) middle184grade {3} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g712 : Edges 6 := [(1,0), (1,2), (2,5), (3,4)]

theorem boundg712 : Universal (edge g712) 6 :=
  combine_pieces g712 g699 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    4 2 (by exact @boundg699) (by exact @boundg9) (by decide) (by decide)

def g711p0 : Rule (edge g711) :=
  labelled_rule g711 g2 g712 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg712) (by decide) (by decide)

def g711p1 : Rule (edge g711) :=
  labelled_rule g711 g709 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg709) (by exact @boundg10) (by decide) (by decide)

def g713 : Edges 7 := [(0,1), (0,3), (2,6), (3,4), (5,0)]

theorem boundg713 : Universal (edge g713) 7 :=
  combine_pieces g713 g56 g9 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inr 1]).get
    5 2 (by exact @boundg56) (by exact @boundg9) (by decide) (by decide)

def g711p2 : Rule (edge g711) :=
  labelled_rule g711 g10 g713 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg713) (by decide) (by decide)

theorem boundg711 : Universal (edge g711) 11 :=
  ScoreSeed.by_scores ([g711p0, g711p1, g711p2] : List (Rule (edge g711))).get 11 4 5 (by decide) middle184

def g707p4 : Rule (edge g707) :=
  labelled_rule g707 g711 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg711) (by exact @boundg10) (by decide) (by decide)

theorem boundg707 : Universal (edge g707) 12 :=
  ScoreSeed.by_scores ([g707p0, g707p1, g707p2, g707p4] : List (Rule (edge g707))).get 12 5 6 (by decide) middle183

def g702p4 : Rule (edge g702) :=
  labelled_rule g702 g707 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg707) (by exact @boundg10) (by decide) (by decide)

theorem boundg702 : Universal (edge g702) 14 :=
  ScoreSeed.by_scores ([g702p0, g702p1, g702p2, g702p4] : List (Rule (edge g702))).get 14 6 7 (by decide) middle182

theorem boundg701 : Universal (edge g701) 14 :=
  combine_pieces g701 g702 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg702) (by exact @boundg7) (by decide) (by decide)

def g689p7 : Rule (edge g689) :=
  labelled_rule g689 g2 g701 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg701) (by decide) (by decide)

theorem boundg689 : Universal (edge g689) 24 :=
  ScoreSeed.by_scores ([g689p1, g689p2, g689p4, g689p7] : List (Rule (edge g689))).get 24 11 13 (by decide) middle179

def g685p4 : Rule (edge g685) :=
  labelled_rule g685 g689 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg689) (by exact @boundg10) (by decide) (by decide)

theorem boundg685 : Universal (edge g685) 26 :=
  ScoreSeed.by_scores ([g685p2, g685p1, g685p4] : List (Rule (edge g685))).get 26 10 14 (by decide) middle178

def g683p6 : Rule (edge g683) :=
  labelled_rule g683 g10 g685 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @boundg10) (by exact @boundg685) (by decide) (by decide)

def g714 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (2,7), (5,1)]

def g715 : Edges 6 := [(0,4), (1,5)]

theorem boundg715 : Universal (edge g715) 6 :=
  combine_pieces g715 g9 g80 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inr 3]).get
    2 4 (by exact @boundg9) (by exact @boundg80) (by decide) (by decide)

def g714p1 : Rule (edge g714) :=
  labelled_rule g714 g2 g715 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg715) (by decide) (by decide)

def g716 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (1,4), (2,6)]

noncomputable def middle185grade : Fin 7 → ℕ := ([5, 0, 0, 0, 0, 0, 0]).get

theorem middle185 : PortOrder.Middle (edge g716) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g716) middle185grade 11 4 5 {0}
    [(1,0,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (6,2,true,0), (5,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g716) (edge g2) middle185grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g716p1 : Rule (edge g716) :=
  labelled_rule g716 g10 g715 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg715) (by decide) (by decide)

def g716p0 : Rule (edge g716) :=
  labelled_rule g716 g687 g2 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4]).get
    7 1 (by exact @boundg687) (by exact @boundg2) (by decide) (by decide)

def g716p3 : Rule (edge g716) :=
  labelled_rule g716 g704 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg704) (by exact @boundg10) (by decide) (by decide)

theorem boundg716 : Universal (edge g716) 11 :=
  ScoreSeed.by_scores ([g716p1, g716p0, g716p3] : List (Rule (edge g716))).get 11 4 5 (by decide) middle185

def g714p5 : Rule (edge g714) :=
  labelled_rule g714 g10 g716 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 11 (by exact @boundg10) (by exact @boundg716) (by decide) (by decide)

theorem boundg714 : Universal (edge g714) 12 :=
  by_window ([g714p1, g714p5] : List (Rule (edge g714))).get 12 0 6 (by decide) (by decide)

noncomputable def a13roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g683) :=
  PortOrder.labelled g683 (PortOrder.four 1 8 5 1) (PortOrder.four 1 12 7 1) (PortOrder.four 14 12 15 15)
    (PortOrder.forests g2 g714 g4 g2) (PortOrder.four_bounds g2 g714 g4 g2 (by exact @boundg2) (by exact @boundg714) (by exact @boundg4) (by exact @boundg2))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g683.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g714 g4 g2) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case3Out : Universal (edge g683) 32 :=
  PortOrder.by_crossing ([g683p2, g683p6] : List (Rule (edge g683))).get ([a13] : List (PortOrder.Rule (edge g683))).get 32 16 (by decide) (by decide) (by decide)

def g717 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0), (16,6)]

def g718 : Edges 15 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,5)]

def g719 : Edges 6 := [(0,1), (0,2), (0,3), (4,0), (5,4)]

def g719p0 : Rule (edge g719) :=
  labelled_rule g719 g14 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg7) (by decide) (by decide)

def g719p4 : Rule (edge g719) :=
  labelled_rule g719 g2 g49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 6 (by exact @boundg2) (by exact @boundg49) (by decide) (by decide)

theorem boundg719 : Universal (edge g719) 8 :=
  by_window ([g719p0, g719p4] : List (Rule (edge g719))).get 8 1 3 (by decide) (by decide)

theorem boundg718 : Universal (edge g718) 17 :=
  combine_pieces g718 g43 g719 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 5]).get
    12 8 (by exact @boundg43) (by exact @boundg719) (by decide) (by decide)

def g717p1 : Rule (edge g717) :=
  labelled_rule g717 g718 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg718) (by exact @boundg2) (by decide) (by decide)

def g717p2 : Rule (edge g717) :=
  labelled_rule g717 g14 g535 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 1]).get
    2 15 (by exact @boundg14) (by exact @boundg535) (by decide) (by decide)

def g720 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,5)]

noncomputable def middle186grade : Fin 16 → ℕ := ([0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle186 : PortOrder.Middle (edge g720) 26 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g720) middle186grade 26 11 14 {2}
    [(1,2,true,0), (3,2,true,0), (5,2,false,0), (0,1,false,0), (6,1,true,0), (15,5,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (14,0,false,0), (13,7,true,0), (4,2,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g720) (edge g2) middle186grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g721 : Edges 14 := [(0,5), (1,2), (1,3), (4,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,4)]

def g722 : Edges 5 := [(0,1), (0,2), (3,0), (4,3)]

def g722p0 : Rule (edge g722) :=
  labelled_rule g722 g14 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1]).get
    2 2 (by exact @boundg14) (by exact @boundg8) (by decide) (by decide)

def g722p3 : Rule (edge g722) :=
  labelled_rule g722 g2 g42 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg42) (by decide) (by decide)

theorem boundg722 : Universal (edge g722) 6 :=
  by_window ([g722p0, g722p3] : List (Rule (edge g722))).get 6 1 2 (by decide) (by decide)

theorem boundg721 : Universal (edge g721) 15 :=
  combine_pieces g721 g43 g722 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 4]).get
    12 6 (by exact @boundg43) (by exact @boundg722) (by decide) (by decide)

def g720p1 : Rule (edge g720) :=
  labelled_rule g720 g721 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 1 (by exact @boundg721) (by exact @boundg2) (by decide) (by decide)

def g723 : Edges 14 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,4)]

def g724 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,4)]

def g724p1 : Rule (edge g724) :=
  labelled_rule g724 g14 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg80) (by decide) (by decide)

def g724p4 : Rule (edge g724) :=
  labelled_rule g724 g2 g81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg81) (by decide) (by decide)

theorem boundg724 : Universal (edge g724) 9 :=
  by_window ([g724p1, g724p4] : List (Rule (edge g724))).get 9 1 4 (by decide) (by decide)

theorem boundg723 : Universal (edge g723) 16 :=
  combine_pieces g723 g93 g724 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6]).get
    11 9 (by exact @boundg93) (by exact @boundg724) (by decide) (by decide)

def g720p0 : Rule (edge g720) :=
  labelled_rule g720 g2 g723 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
    1 16 (by exact @boundg2) (by exact @boundg723) (by decide) (by decide)

def g720p2 : Rule (edge g720) :=
  labelled_rule g720 g14 g670 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 1]).get
    2 15 (by exact @boundg14) (by exact @boundg670) (by decide) (by decide)

def g725 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,4)]

noncomputable def middle187grade : Fin 15 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle187 : PortOrder.Middle (edge g725) 23 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g725) middle187grade 23 10 12 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (13,0,false,0), (3,2,true,0), (4,2,false,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,4,false,0), (12,6,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g725) (edge g2) middle187grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g726 : Edges 13 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,3)]

def g727 : Edges 6 := [(0,4), (1,0), (1,2), (3,1), (5,3)]

def g727p1 : Rule (edge g727) :=
  labelled_rule g727 g14 g504 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg504) (by decide) (by decide)

def g727p3 : Rule (edge g727) :=
  labelled_rule g727 g2 g22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg2) (by exact @boundg22) (by decide) (by decide)

def g727p5 : Rule (edge g727) :=
  labelled_rule g727 g10 g20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @boundg10) (by exact @boundg20) (by decide) (by decide)

theorem boundg727 : Universal (edge g727) 6 :=
  by_window ([g727p1, g727p3, g727p5] : List (Rule (edge g727))).get 6 0 3 (by decide) (by decide)

theorem boundg726 : Universal (edge g726) 13 :=
  combine_pieces g726 g93 g727 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 6 (by exact @boundg93) (by exact @boundg727) (by decide) (by decide)

def g725p0 : Rule (edge g725) :=
  labelled_rule g725 g2 g726 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 13 (by exact @boundg2) (by exact @boundg726) (by decide) (by decide)

def g728 : Edges 13 := [(0,4), (1,2), (3,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,3)]

def g729 : Edges 4 := [(0,1), (2,0), (3,2)]

theorem boundg729 : Universal (edge g729) 4 :=
  linear g729 ([2, 3, 1, 0]).get (by decide) (by decide)

theorem boundg728 : Universal (edge g728) 13 :=
  combine_pieces g728 g43 g729 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 3]).get
    12 4 (by exact @boundg43) (by exact @boundg729) (by decide) (by decide)

def g725p1 : Rule (edge g725) :=
  labelled_rule g725 g728 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 1 (by exact @boundg728) (by exact @boundg2) (by decide) (by decide)

def g730 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,3)]

noncomputable def middle188grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle188 : PortOrder.Middle (edge g730) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g730) middle188grade 21 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (12,0,false,0), (3,2,false,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (13,3,false,0), (11,5,true,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g730) (edge g2) middle188grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g731 : Edges 12 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,2)]

def g732 : Edges 5 := [(0,3), (1,0), (2,1), (4,2)]

theorem boundg732 : Universal (edge g732) 5 :=
  linear g732 ([3, 2, 1, 4, 0]).get (by decide) (by decide)

theorem boundg731 : Universal (edge g731) 12 :=
  combine_pieces g731 g93 g732 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg732) (by decide) (by decide)

def g730p0 : Rule (edge g730) :=
  labelled_rule g730 g2 g731 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg731) (by decide) (by decide)

def g733 : Edges 12 := [(0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,2)]

theorem boundg733 : Universal (edge g733) 12 :=
  combine_pieces g733 g43 g122 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 2]).get
    12 3 (by exact @boundg43) (by exact @boundg122) (by decide) (by decide)

def g730p1 : Rule (edge g730) :=
  labelled_rule g730 g733 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg733) (by exact @boundg2) (by decide) (by decide)

def g734 : Edges 13 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,3)]

noncomputable def middle189grade : Fin 13 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle189 : PortOrder.Middle (edge g734) 19 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g734) middle189grade 19 8 10 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (3,2,false,0), (12,3,false,0), (11,0,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g734) (edge g2) middle189grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g735 : Edges 11 := [(1,0), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,2)]

def g736 : Edges 4 := [(1,0), (2,1), (3,2)]

theorem boundg736 : Universal (edge g736) 4 :=
  linear g736 ([3, 2, 1, 0]).get (by decide) (by decide)

theorem boundg735 : Universal (edge g735) 11 :=
  combine_pieces g735 g93 g736 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg736) (by decide) (by decide)

def g734p0 : Rule (edge g734) :=
  labelled_rule g734 g2 g735 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg735) (by decide) (by decide)

def g734p1 : Rule (edge g734) :=
  labelled_rule g734 g733 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg733) (by exact @boundg10) (by decide) (by decide)

def g737 : Edges 11 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,4), (9,0), (10,3)]

def g738 : Edges 6 := [(0,1), (2,1), (3,2), (4,0), (5,3)]

def g738p0 : Rule (edge g738) :=
  labelled_rule g738 g2 g736 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg736) (by decide) (by decide)

def g738p2 : Rule (edge g738) :=
  labelled_rule g738 g14 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg14) (by exact @boundg30) (by decide) (by decide)

def g739 : Edges 5 := [(0,1), (2,1), (3,2), (4,3)]

theorem boundg739 : Universal (edge g739) 5 :=
  PortSmall.certified g739 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 4, 3, 2]).get, ([0, 4, 3, 2, 1]).get, ([1, 2, 0, 4, 3]).get, ([3, 4, 1, 0, 2]).get] (by decide) (by decide) (by decide)

def g738p4 : Rule (edge g738) :=
  labelled_rule g738 g10 g739 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg739) (by decide) (by decide)

theorem boundg738 : Universal (edge g738) 6 :=
  by_window ([g738p0, g738p2, g738p4] : List (Rule (edge g738))).get 6 0 3 (by decide) (by decide)

theorem boundg737 : Universal (edge g737) 11 :=
  combine_pieces g737 g4 g738 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 6 (by exact @boundg4) (by exact @boundg738) (by decide) (by decide)

def g734p4 : Rule (edge g734) :=
  labelled_rule g734 g737 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    11 1 (by exact @boundg737) (by exact @boundg2) (by decide) (by decide)

def g740 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (4,9), (5,4), (5,6), (5,7), (5,8), (10,0), (11,3)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
