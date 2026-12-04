import Sumner_PilotChildren19

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def middle190grade : Fin 12 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle190 : PortOrder.Middle (edge g740) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g740) middle190grade 18 8 9 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (3,2,false,0), (11,3,false,0), (10,0,false,0), (9,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g740) (edge g2) middle190grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g741 : Edges 10 := [(1,0), (2,1), (3,8), (4,3), (4,5), (4,6), (4,7), (9,2)]

theorem boundg741 : Universal (edge g741) 10 :=
  combine_pieces g741 g583 g736 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3]).get
    10 4 (by exact @boundg583) (by exact @boundg736) (by decide) (by decide)

def g740p0 : Rule (edge g740) :=
  labelled_rule g740 g2 g741 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg741) (by decide) (by decide)

def g742 : Edges 11 := [(0,3), (2,1), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0), (10,2)]

theorem boundg742 : Universal (edge g742) 11 :=
  combine_pieces g742 g46 g122 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 2]).get
    11 3 (by exact @boundg46) (by exact @boundg122) (by decide) (by decide)

def g740p1 : Rule (edge g740) :=
  labelled_rule g740 g742 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg742) (by exact @boundg10) (by decide) (by decide)

def g743 : Edges 10 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,0), (9,3)]

theorem boundg743 : Universal (edge g743) 10 :=
  combine_pieces g743 g49 g738 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5]).get
    6 6 (by exact @boundg49) (by exact @boundg738) (by decide) (by decide)

def g740p4 : Rule (edge g740) :=
  labelled_rule g740 g743 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg743) (by exact @boundg2) (by decide) (by decide)

def g744 : Edges 11 := [(0,1), (0,4), (2,1), (3,2), (4,8), (9,0), (10,3)]

def g745 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0), (7,3)]

def g746 : Edges 6 := [(1,0), (2,1), (3,4), (5,2)]

theorem boundg746 : Universal (edge g746) 6 :=
  combine_pieces g746 g736 g9 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).get
    4 2 (by exact @boundg736) (by exact @boundg9) (by decide) (by decide)

def g745p0 : Rule (edge g745) :=
  labelled_rule g745 g2 g746 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg746) (by decide) (by decide)

def g745p2 : Rule (edge g745) :=
  labelled_rule g745 g14 g56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg56) (by decide) (by decide)

def g747 : Edges 7 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,3)]

def g747p0 : Rule (edge g747) :=
  labelled_rule g747 g10 g746 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg746) (by decide) (by decide)

def g747p2 : Rule (edge g747) :=
  labelled_rule g747 g14 g497 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg497) (by decide) (by decide)

theorem boundg747 : Universal (edge g747) 8 :=
  by_window ([g747p0, g747p2] : List (Rule (edge g747))).get 8 0 4 (by decide) (by decide)

def g745p6 : Rule (edge g745) :=
  labelled_rule g745 g10 g747 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg747) (by decide) (by decide)

theorem boundg745 : Universal (edge g745) 10 :=
  by_window ([g745p0, g745p2, g745p6] : List (Rule (edge g745))).get 10 0 5 (by decide) (by decide)

theorem boundg744 : Universal (edge g744) 11 :=
  combine_pieces g744 g745 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @boundg745) (by exact @boundg7) (by decide) (by decide)

def g740p5 : Rule (edge g740) :=
  labelled_rule g740 g10 g744 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg10) (by exact @boundg744) (by decide) (by decide)

theorem boundg740 : Universal (edge g740) 18 :=
  ScoreSeed.by_scores ([g740p0, g740p1, g740p4, g740p5] : List (Rule (edge g740))).get 18 8 9 (by decide) middle190

def g734p9 : Rule (edge g734) :=
  labelled_rule g734 g10 g740 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg10) (by exact @boundg740) (by decide) (by decide)

theorem boundg734 : Universal (edge g734) 19 :=
  ScoreSeed.by_scores ([g734p0, g734p1, g734p4, g734p9] : List (Rule (edge g734))).get 19 8 10 (by decide) middle189

def g730p4 : Rule (edge g730) :=
  labelled_rule g730 g734 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg734) (by exact @boundg10) (by decide) (by decide)

def g748 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,10), (6,5), (6,7), (6,8), (6,9), (11,0), (12,3)]

noncomputable def middle191grade : Fin 13 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle191 : PortOrder.Middle (edge g748) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g748) middle191grade 20 9 10 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (11,0,false,0), (3,2,false,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (12,3,false,0), (10,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g748) (edge g2) middle191grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g749 : Edges 11 := [(0,3), (1,0), (2,1), (4,9), (5,4), (5,6), (5,7), (5,8), (10,2)]

theorem boundg749 : Universal (edge g749) 11 :=
  combine_pieces g749 g583 g732 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4]).get
    10 5 (by exact @boundg583) (by exact @boundg732) (by decide) (by decide)

def g748p0 : Rule (edge g748) :=
  labelled_rule g748 g2 g749 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg749) (by decide) (by decide)

def g748p1 : Rule (edge g748) :=
  labelled_rule g748 g742 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 1 (by exact @boundg742) (by exact @boundg2) (by decide) (by decide)

def g748p4 : Rule (edge g748) :=
  labelled_rule g748 g740 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg740) (by exact @boundg10) (by decide) (by decide)

def g750 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,9), (10,0), (11,3)]

def g751 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,6), (7,0), (8,3)]

noncomputable def middle192grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle192 : PortOrder.Middle (edge g751) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g751) middle192grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,false,0), (6,5,true,0), (8,3,false,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g751) (edge g2) middle192grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g752 : Edges 7 := [(0,3), (1,0), (2,1), (4,5), (6,2)]

theorem boundg752 : Universal (edge g752) 7 :=
  combine_pieces g752 g732 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg732) (by exact @boundg9) (by decide) (by decide)

def g751p0 : Rule (edge g751) :=
  labelled_rule g751 g2 g752 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg752) (by decide) (by decide)

def g753 : Edges 7 := [(0,3), (2,1), (3,4), (5,0), (6,2)]

theorem boundg753 : Universal (edge g753) 7 :=
  combine_pieces g753 g11 g122 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inr 2]).get
    4 3 (by exact @boundg11) (by exact @boundg122) (by decide) (by decide)

def g751p1 : Rule (edge g751) :=
  labelled_rule g751 g753 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg753) (by exact @boundg2) (by decide) (by decide)

def g751p4 : Rule (edge g751) :=
  labelled_rule g751 g745 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg745) (by exact @boundg10) (by decide) (by decide)

def g754 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,6), (7,3)]

def g754p0 : Rule (edge g754) :=
  labelled_rule g754 g10 g752 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg752) (by decide) (by decide)

def g754p2 : Rule (edge g754) :=
  labelled_rule g754 g14 g57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg57) (by decide) (by decide)

theorem boundg754 : Universal (edge g754) 10 :=
  by_window ([g754p0, g754p2] : List (Rule (edge g754))).get 10 0 5 (by decide) (by decide)

def g751p7 : Rule (edge g751) :=
  labelled_rule g751 g10 g754 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @boundg10) (by exact @boundg754) (by decide) (by decide)

theorem boundg751 : Universal (edge g751) 12 :=
  ScoreSeed.by_scores ([g751p0, g751p1, g751p4, g751p7] : List (Rule (edge g751))).get 12 5 6 (by decide) middle192

theorem boundg750 : Universal (edge g750) 12 :=
  combine_pieces g750 g751 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @boundg751) (by exact @boundg7) (by decide) (by decide)

def g748p6 : Rule (edge g748) :=
  labelled_rule g748 g10 g750 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg10) (by exact @boundg750) (by decide) (by decide)

theorem boundg748 : Universal (edge g748) 20 :=
  ScoreSeed.by_scores ([g748p0, g748p1, g748p4, g748p6] : List (Rule (edge g748))).get 20 9 10 (by decide) middle191

def g730p10 : Rule (edge g730) :=
  labelled_rule g730 g10 g748 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg10) (by exact @boundg748) (by decide) (by decide)

theorem boundg730 : Universal (edge g730) 21 :=
  ScoreSeed.by_scores ([g730p0, g730p1, g730p4, g730p10] : List (Rule (edge g730))).get 21 9 11 (by decide) middle188

def g725p3 : Rule (edge g725) :=
  labelled_rule g725 g730 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg730) (by exact @boundg10) (by decide) (by decide)

def g755 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,11), (7,6), (7,8), (7,9), (7,10), (12,0), (13,4)]

noncomputable def middle193grade : Fin 14 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle193 : PortOrder.Middle (edge g755) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g755) middle193grade 22 10 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (12,0,false,0), (3,2,true,0), (4,2,false,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,4,false,0), (11,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g755) (edge g2) middle193grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g756 : Edges 12 := [(0,4), (1,0), (1,2), (3,1), (5,10), (6,5), (6,7), (6,8), (6,9), (11,3)]

theorem boundg756 : Universal (edge g756) 12 :=
  combine_pieces g756 g583 g727 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5]).get
    10 6 (by exact @boundg583) (by exact @boundg727) (by decide) (by decide)

def g755p0 : Rule (edge g755) :=
  labelled_rule g755 g2 g756 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg756) (by decide) (by decide)

def g757 : Edges 12 := [(0,4), (1,2), (3,1), (4,9), (5,4), (5,6), (5,7), (5,8), (10,0), (11,3)]

theorem boundg757 : Universal (edge g757) 12 :=
  combine_pieces g757 g46 g729 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 3]).get
    11 4 (by exact @boundg46) (by exact @boundg729) (by decide) (by decide)

def g755p1 : Rule (edge g755) :=
  labelled_rule g755 g757 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg757) (by exact @boundg2) (by decide) (by decide)

def g755p3 : Rule (edge g755) :=
  labelled_rule g755 g748 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg748) (by exact @boundg10) (by decide) (by decide)

def g758 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,10), (11,0), (12,4)]

def g759 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7), (8,0), (9,4)]

def g760 : Edges 8 := [(0,4), (1,0), (1,2), (3,1), (5,6), (7,3)]

theorem boundg760 : Universal (edge g760) 8 :=
  combine_pieces g760 g727 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    6 2 (by exact @boundg727) (by exact @boundg9) (by decide) (by decide)

def g759p0 : Rule (edge g759) :=
  labelled_rule g759 g2 g760 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg760) (by decide) (by decide)

def g759p2 : Rule (edge g759) :=
  labelled_rule g759 g14 g669 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 1]).get
    2 7 (by exact @boundg14) (by exact @boundg669) (by decide) (by decide)

def g761 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7), (8,4)]

def g761p0 : Rule (edge g761) :=
  labelled_rule g761 g10 g760 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg760) (by decide) (by decide)

def g761p2 : Rule (edge g761) :=
  labelled_rule g761 g14 g506 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1]).get
    2 6 (by exact @boundg14) (by exact @boundg506) (by decide) (by decide)

theorem boundg761 : Universal (edge g761) 12 :=
  by_window ([g761p0, g761p2] : List (Rule (edge g761))).get 12 0 6 (by decide) (by decide)

def g759p8 : Rule (edge g759) :=
  labelled_rule g759 g10 g761 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg761) (by decide) (by decide)

theorem boundg759 : Universal (edge g759) 14 :=
  by_window ([g759p0, g759p2, g759p8] : List (Rule (edge g759))).get 14 0 7 (by decide) (by decide)

theorem boundg758 : Universal (edge g758) 14 :=
  combine_pieces g758 g759 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg759) (by exact @boundg7) (by decide) (by decide)

def g755p7 : Rule (edge g755) :=
  labelled_rule g755 g10 g758 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg10) (by exact @boundg758) (by decide) (by decide)

theorem boundg755 : Universal (edge g755) 22 :=
  ScoreSeed.by_scores ([g755p0, g755p1, g755p3, g755p7] : List (Rule (edge g755))).get 22 10 11 (by decide) middle193

def g725p11 : Rule (edge g725) :=
  labelled_rule g725 g10 g755 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg10) (by exact @boundg755) (by decide) (by decide)

theorem boundg725 : Universal (edge g725) 23 :=
  ScoreSeed.by_scores ([g725p0, g725p1, g725p3, g725p11] : List (Rule (edge g725))).get 23 10 12 (by decide) middle187

def g720p3 : Rule (edge g720) :=
  labelled_rule g720 g725 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg725) (by exact @boundg10) (by decide) (by decide)

def g762 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,12), (8,7), (8,9), (8,10), (8,11), (13,0), (14,5)]

noncomputable def middle194grade : Fin 15 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle194 : PortOrder.Middle (edge g762) 25 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g762) middle194grade 25 11 13 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (13,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,false,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (14,5,false,0), (12,7,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g762) (edge g2) middle194grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g763 : Edges 13 := [(0,5), (1,2), (1,3), (4,1), (5,10), (6,5), (6,7), (6,8), (6,9), (11,0), (12,4)]

theorem boundg763 : Universal (edge g763) 14 :=
  combine_pieces g763 g46 g722 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 4]).get
    11 6 (by exact @boundg46) (by exact @boundg722) (by decide) (by decide)

def g762p1 : Rule (edge g762) :=
  labelled_rule g762 g763 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 1 (by exact @boundg763) (by exact @boundg2) (by decide) (by decide)

def g764 : Edges 13 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,11), (7,6), (7,8), (7,9), (7,10), (12,4)]

theorem boundg764 : Universal (edge g764) 15 :=
  combine_pieces g764 g583 g724 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 6]).get
    10 9 (by exact @boundg583) (by exact @boundg724) (by decide) (by decide)

def g762p0 : Rule (edge g762) :=
  labelled_rule g762 g2 g764 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 15 (by exact @boundg2) (by exact @boundg764) (by decide) (by decide)

def g765 : Edges 12 := [(0,1), (0,5), (1,4), (5,10), (6,5), (6,7), (6,8), (6,9), (11,0)]

theorem boundg765 : Universal (edge g765) 14 :=
  combine_pieces g765 g544 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg544) (by exact @boundg8) (by decide) (by decide)

def g762p2 : Rule (edge g762) :=
  labelled_rule g762 g14 g765 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 1]).get
    2 14 (by exact @boundg14) (by exact @boundg765) (by decide) (by decide)

def g762p3 : Rule (edge g762) :=
  labelled_rule g762 g755 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg755) (by exact @boundg10) (by decide) (by decide)

def g766 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,11), (12,0), (13,5)]

def g767 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,0), (10,5)]

def g768 : Edges 9 := [(0,5), (1,0), (1,2), (1,3), (4,1), (6,7), (8,4)]

theorem boundg768 : Universal (edge g768) 9 :=
  combine_pieces g768 g724 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg724) (by exact @boundg9) (by decide) (by decide)

def g767p0 : Rule (edge g767) :=
  labelled_rule g767 g2 g768 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg768) (by decide) (by decide)

def g767p2 : Rule (edge g767) :=
  labelled_rule g767 g14 g487 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1]).get
    2 8 (by exact @boundg14) (by exact @boundg487) (by decide) (by decide)

def g769 : Edges 10 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,5)]

def g769p0 : Rule (edge g769) :=
  labelled_rule g769 g10 g768 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg768) (by decide) (by decide)

def g769p2 : Rule (edge g769) :=
  labelled_rule g769 g14 g500 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 1]).get
    2 7 (by exact @boundg14) (by exact @boundg500) (by decide) (by decide)

theorem boundg769 : Universal (edge g769) 14 :=
  by_window ([g769p0, g769p2] : List (Rule (edge g769))).get 14 0 7 (by decide) (by decide)

def g767p9 : Rule (edge g767) :=
  labelled_rule g767 g10 g769 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg769) (by decide) (by decide)

theorem boundg767 : Universal (edge g767) 16 :=
  by_window ([g767p0, g767p2, g767p9] : List (Rule (edge g767))).get 16 0 8 (by decide) (by decide)

theorem boundg766 : Universal (edge g766) 16 :=
  combine_pieces g766 g767 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg767) (by exact @boundg7) (by decide) (by decide)

def g762p8 : Rule (edge g762) :=
  labelled_rule g762 g10 g766 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg10) (by exact @boundg766) (by decide) (by decide)

theorem boundg762 : Universal (edge g762) 25 :=
  ScoreSeed.by_scores ([g762p1, g762p0, g762p2, g762p3, g762p8] : List (Rule (edge g762))).get 25 11 13 (by decide) middle194

def g720p12 : Rule (edge g720) :=
  labelled_rule g720 g10 g762 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @boundg10) (by exact @boundg762) (by decide) (by decide)

theorem boundg720 : Universal (edge g720) 26 :=
  ScoreSeed.by_scores ([g720p1, g720p0, g720p2, g720p3, g720p12] : List (Rule (edge g720))).get 26 11 14 (by decide) middle186

def g717p3 : Rule (edge g717) :=
  labelled_rule g717 g720 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg720) (by exact @boundg10) (by decide) (by decide)

def g770 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,5)]

def g770p1 : Rule (edge g770) :=
  labelled_rule g770 g14 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg94) (by decide) (by decide)

def g770p5 : Rule (edge g770) :=
  labelled_rule g770 g2 g583 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0]).get
    1 10 (by exact @boundg2) (by exact @boundg583) (by decide) (by decide)

theorem boundg770 : Universal (edge g770) 12 :=
  by_window ([g770p1, g770p5] : List (Rule (edge g770))).get 12 1 5 (by decide) (by decide)

noncomputable def a14roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g717) :=
  PortOrder.labelled g717 (PortOrder.four 1 8 5 1) (PortOrder.four 1 12 7 1) (PortOrder.four 14 12 15 15)
    (PortOrder.forests g2 g770 g4 g2) (PortOrder.four_bounds g2 g770 g4 g2 (by exact @boundg2) (by exact @boundg770) (by exact @boundg4) (by exact @boundg2))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g717.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g770 g4 g2) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case6In : Universal (edge g717) 32 :=
  PortOrder.by_crossing ([g717p1, g717p2, g717p3] : List (Rule (edge g717))).get ([a14] : List (PortOrder.Rule (edge g717))).get 32 16 (by decide) (by decide) (by decide)

def g771 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (6,16), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

def g772 : Edges 15 := [(0,6), (1,2), (1,3), (1,4), (5,1), (5,14), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g773 : Edges 6 := [(0,1), (0,2), (0,3), (4,0), (4,5)]

def g773p0 : Rule (edge g773) :=
  labelled_rule g773 g9 g7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg7) (by decide) (by decide)

def g773p4 : Rule (edge g773) :=
  labelled_rule g773 g10 g330 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 6 (by exact @boundg10) (by exact @boundg330) (by decide) (by decide)

theorem boundg773 : Universal (edge g773) 8 :=
  by_window ([g773p0, g773p4] : List (Rule (edge g773))).get 8 0 3 (by decide) (by decide)

theorem boundg772 : Universal (edge g772) 17 :=
  combine_pieces g772 g43 g773 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 5]).get
    12 8 (by exact @boundg43) (by exact @boundg773) (by decide) (by decide)

def g771p1 : Rule (edge g771) :=
  labelled_rule g771 g772 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 1 (by exact @boundg772) (by exact @boundg2) (by decide) (by decide)

def g771p2 : Rule (edge g771) :=
  labelled_rule g771 g9 g535 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 1]).get
    2 15 (by exact @boundg9) (by exact @boundg535) (by decide) (by decide)

def g774 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (5,15), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

noncomputable def middle195grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle195 : PortOrder.Middle (edge g774) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g774) middle195grade 26 12 14 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (13,7,true,0), (1,0,true,0), (14,0,false,0), (2,1,false,0), (3,2,true,0), (5,2,false,0), (15,5,true,0), (4,2,true,0), (6,1,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g774) (edge g2) middle195grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g775 : Edges 14 := [(0,5), (1,2), (1,3), (4,1), (4,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

def g776 : Edges 5 := [(0,1), (0,2), (3,0), (3,4)]

theorem boundg776 : Universal (edge g776) 5 :=
  PortSmall.certified g776 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 1, 2, 3, 4]).get, ([0, 1, 4, 2, 3]).get, ([1, 2, 4, 0, 3]).get, ([1, 2, 3, 4, 0]).get, ([3, 1, 4, 2, 0]).get, ([3, 1, 4, 0, 2]).get, ([1, 2, 3, 0, 4]).get, ([2, 0, 3, 1, 4]).get] (by decide) (by decide) (by decide)

theorem boundg775 : Universal (edge g775) 14 :=
  combine_pieces g775 g43 g776 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 4]).get
    12 5 (by exact @boundg43) (by exact @boundg776) (by decide) (by decide)

def g774p1 : Rule (edge g774) :=
  labelled_rule g774 g775 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 1 (by exact @boundg775) (by exact @boundg2) (by decide) (by decide)

def g777 : Edges 14 := [(0,5), (1,0), (1,2), (1,3), (4,1), (4,13), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

def g778 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (4,1), (4,6)]

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
