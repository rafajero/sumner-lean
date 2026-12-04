import Sumner_PilotChildren17

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg659 : Universal (edge g659) 14 :=
  ScoreSeed.by_scores ([g659p2, g659p1, g659p3] : List (Rule (edge g659))).get 14 6 7 (by decide) middle171

theorem boundg658 : Universal (edge g658) 16 :=
  combine_pieces g658 g659 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8]).get
    14 7 (by exact @boundg659) (by exact @boundg4) (by decide) (by decide)

def g657p7 : Rule (edge g657) :=
  labelled_rule g657 g658 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12, .inl 13]).get
    16 1 (by exact @boundg658) (by exact @boundg2) (by decide) (by decide)

def g664 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g665 : Edges 14 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle172grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]).get

theorem middle172 : PortOrder.Middle (edge g665) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g665) middle172grade 22 9 11 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (13,0,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g665) (edge g2) middle172grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g666 : Edges 12 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0)]

def g667 : Edges 9 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0)]

noncomputable def middle173grade : Fin 9 → ℕ := ([0, 6, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle173 : PortOrder.Middle (edge g667) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g667) middle173grade 12 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g667) (edge g2) middle173grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g667p0 : Rule (edge g667) :=
  labelled_rule g667 g2 g90 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg2) (by exact @boundg90) (by decide) (by decide)

def g667p1 : Rule (edge g667) :=
  labelled_rule g667 g376 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @boundg376) (by exact @boundg2) (by decide) (by decide)

def g667p2 : Rule (edge g667) :=
  labelled_rule g667 g10 g487 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg487) (by decide) (by decide)

def g668 : Edges 8 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0)]

noncomputable def middle174grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle174 : PortOrder.Middle (edge g668) 10 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g668) middle174grade 10 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,true,0), (7,0,false,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g668) (edge g2) middle174grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g668p0 : Rule (edge g668) :=
  labelled_rule g668 g2 g87 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg2) (by exact @boundg87) (by decide) (by decide)

def g668p1 : Rule (edge g668) :=
  labelled_rule g668 g378 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5]).get
    6 1 (by exact @boundg378) (by exact @boundg2) (by decide) (by decide)

def g669 : Edges 7 := [(0,1), (0,4), (1,3), (4,5), (6,0)]

theorem boundg669 : Universal (edge g669) 7 :=
  combine_pieces g669 g55 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 1 (by exact @boundg55) (by exact @boundg2) (by decide) (by decide)

def g668p2 : Rule (edge g668) :=
  labelled_rule g668 g10 g669 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg669) (by decide) (by decide)

def g668p3 : Rule (edge g668) :=
  labelled_rule g668 g106 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg106) (by exact @boundg10) (by decide) (by decide)

theorem boundg668 : Universal (edge g668) 10 :=
  ScoreSeed.by_scores ([g668p0, g668p1, g668p2, g668p3] : List (Rule (edge g668))).get 10 4 5 (by decide) middle174

def g667p3 : Rule (edge g667) :=
  labelled_rule g667 g668 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg668) (by exact @boundg10) (by decide) (by decide)

theorem boundg667 : Universal (edge g667) 12 :=
  ScoreSeed.by_scores ([g667p0, g667p1, g667p2, g667p3] : List (Rule (edge g667))).get 12 5 6 (by decide) middle173

theorem boundg666 : Universal (edge g666) 12 :=
  combine_pieces g666 g667 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    12 3 (by exact @boundg667) (by exact @boundg7) (by decide) (by decide)

def g665p7 : Rule (edge g665) :=
  labelled_rule g665 g2 g666 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg666) (by decide) (by decide)

def g665p1 : Rule (edge g665) :=
  labelled_rule g665 g468 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg468) (by exact @boundg2) (by decide) (by decide)

def g670 : Edges 13 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg670 : Universal (edge g670) 15 :=
  combine_pieces g670 g536 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg536) (by exact @boundg8) (by decide) (by decide)

def g665p2 : Rule (edge g665) :=
  labelled_rule g665 g10 g670 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg10) (by exact @boundg670) (by decide) (by decide)

def g671 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle175grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0]).get

theorem middle175 : PortOrder.Middle (edge g671) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g671) middle175grade 20 8 10 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (12,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g671) (edge g2) middle175grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g671p0 : Rule (edge g671) :=
  labelled_rule g671 g2 g127 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 11 (by exact @boundg2) (by exact @boundg127) (by decide) (by decide)

def g671p1 : Rule (edge g671) :=
  labelled_rule g671 g465 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg465) (by exact @boundg2) (by decide) (by decide)

def g672 : Edges 12 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg672 : Universal (edge g672) 15 :=
  combine_pieces g672 g536 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg536) (by exact @boundg2) (by decide) (by decide)

def g671p2 : Rule (edge g671) :=
  labelled_rule g671 g10 g672 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @boundg10) (by exact @boundg672) (by decide) (by decide)

def g673 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle176grade : Fin 12 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle176 : PortOrder.Middle (edge g673) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g673) middle176grade 17 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,0,false,0), (10,4,true,0), (3,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g673) (edge g2) middle176grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g674 : Edges 10 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (8,4), (9,0)]

theorem boundg674 : Universal (edge g674) 10 :=
  combine_pieces g674 g4 g34 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg34) (by decide) (by decide)

def g673p4 : Rule (edge g673) :=
  labelled_rule g673 g674 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg674) (by exact @boundg2) (by decide) (by decide)

def g675 : Edges 10 := [(0,1), (0,4), (1,3), (2,1), (4,8), (9,0)]

theorem boundg675 : Universal (edge g675) 10 :=
  combine_pieces g675 g106 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    8 3 (by exact @boundg106) (by exact @boundg7) (by decide) (by decide)

def g673p5 : Rule (edge g673) :=
  labelled_rule g673 g2 g675 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg675) (by decide) (by decide)

def g673p2 : Rule (edge g673) :=
  labelled_rule g673 g10 g536 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg10) (by exact @boundg536) (by decide) (by decide)

def g676 : Edges 11 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

noncomputable def middle177grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle177 : PortOrder.Middle (edge g676) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g676) middle177grade 16 7 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (9,3,true,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g676) (edge g2) middle177grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g677 : Edges 9 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg677 : Universal (edge g677) 9 :=
  combine_pieces g677 g4 g110 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    7 4 (by exact @boundg4) (by exact @boundg110) (by decide) (by decide)

def g676p3 : Rule (edge g676) :=
  labelled_rule g676 g677 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg677) (by exact @boundg2) (by decide) (by decide)

def g678 : Edges 9 := [(0,1), (0,3), (2,1), (3,7), (8,0)]

theorem boundg678 : Universal (edge g678) 9 :=
  combine_pieces g678 g108 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    7 3 (by exact @boundg108) (by exact @boundg7) (by decide) (by decide)

def g676p4 : Rule (edge g676) :=
  labelled_rule g676 g2 g678 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg2) (by exact @boundg678) (by decide) (by decide)

def g679 : Edges 10 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

theorem boundg679 : Universal (edge g679) 12 :=
  combine_pieces g679 g43 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg43) (by exact @boundg2) (by decide) (by decide)

def g676p1 : Rule (edge g676) :=
  labelled_rule g676 g679 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg679) (by exact @boundg10) (by decide) (by decide)

def g676p2 : Rule (edge g676) :=
  labelled_rule g676 g10 g539 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg539) (by decide) (by decide)

theorem boundg676 : Universal (edge g676) 16 :=
  ScoreSeed.by_scores ([g676p3, g676p4, g676p1, g676p2] : List (Rule (edge g676))).get 16 7 8 (by decide) middle177

def g673p3 : Rule (edge g673) :=
  labelled_rule g673 g676 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg676) (by exact @boundg10) (by decide) (by decide)

theorem boundg673 : Universal (edge g673) 17 :=
  ScoreSeed.by_scores ([g673p4, g673p5, g673p2, g673p3] : List (Rule (edge g673))).get 17 7 9 (by decide) middle176

def g671p3 : Rule (edge g671) :=
  labelled_rule g671 g673 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg673) (by exact @boundg10) (by decide) (by decide)

theorem boundg671 : Universal (edge g671) 20 :=
  ScoreSeed.by_scores ([g671p0, g671p1, g671p2, g671p3] : List (Rule (edge g671))).get 20 8 10 (by decide) middle175

def g665p3 : Rule (edge g665) :=
  labelled_rule g665 g671 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg671) (by exact @boundg10) (by decide) (by decide)

theorem boundg665 : Universal (edge g665) 22 :=
  ScoreSeed.by_scores ([g665p7, g665p1, g665p2, g665p3] : List (Rule (edge g665))).get 22 9 11 (by decide) middle172

theorem boundg664 : Universal (edge g664) 22 :=
  combine_pieces g664 g665 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr 0]).get
    22 1 (by exact @boundg665) (by exact @boundg2) (by decide) (by decide)

def g657p3 : Rule (edge g657) :=
  labelled_rule g657 g664 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg664) (by exact @boundg10) (by decide) (by decide)

theorem boundg657 : Universal (edge g657) 26 :=
  ScoreSeed.by_scores ([g657p2, g657p7, g657p3] : List (Rule (edge g657))).get 26 10 14 (by decide) middle170

def g654p6 : Rule (edge g654) :=
  labelled_rule g654 g10 g657 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @boundg10) (by exact @boundg657) (by decide) (by decide)

def g680 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (7,2)]

def g681 : Edges 6 := [(0,4), (5,1)]

theorem boundg681 : Universal (edge g681) 6 :=
  combine_pieces g681 g9 g656 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inr 3]).get
    2 4 (by exact @boundg9) (by exact @boundg656) (by decide) (by decide)

def g680p1 : Rule (edge g680) :=
  labelled_rule g680 g2 g681 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg681) (by decide) (by decide)

def g682 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,2)]

noncomputable def a9roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 0 1) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g682) :=
  PortOrder.labelled g682 (PortOrder.four 0 4 0 1) (PortOrder.four 0 4 0 1) (PortOrder.four 0 4 0 5)
    (PortOrder.forests g10 g656 g10 g2) (PortOrder.four_bounds g10 g656 g10 g2 (by exact @boundg10) (by exact @boundg656) (by exact @boundg10) (by exact @boundg2))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g682.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g656 g10 g2) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a10roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 1 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 4)⟩, .inl false, .inl true, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(0 : Fin 1)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g682) :=
  PortOrder.labelled g682 (PortOrder.four 0 4 1 0) (PortOrder.four 0 4 1 0) (PortOrder.four 0 4 5 0)
    (PortOrder.forests g10 g80 g2 g10) (PortOrder.four_bounds g10 g80 g2 g10 (by exact @boundg10) (by exact @boundg80) (by exact @boundg2) (by exact @boundg10))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g682.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g80 g2 g10) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg682 : Universal (edge g682) 11 :=
  PortOrder.by_crossing ([] : List (Rule (edge g682))).get ([a9, a10] : List (PortOrder.Rule (edge g682))).get 11 5 (by decide) (by decide) (by decide)

def g680p5 : Rule (edge g680) :=
  labelled_rule g680 g10 g682 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 11 (by exact @boundg10) (by exact @boundg682) (by decide) (by decide)

theorem boundg680 : Universal (edge g680) 12 :=
  by_window ([g680p1, g680p5] : List (Rule (edge g680))).get 12 0 6 (by decide) (by decide)

noncomputable def a11roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g654) :=
  PortOrder.labelled g654 (PortOrder.four 1 8 5 1) (PortOrder.four 1 12 7 1) (PortOrder.four 14 12 15 15)
    (PortOrder.forests g2 g680 g4 g2) (PortOrder.four_bounds g2 g680 g4 g2 (by exact @boundg2) (by exact @boundg680) (by exact @boundg4) (by exact @boundg2))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g654.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g680 g4 g2) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case3In : Universal (edge g654) 32 :=
  PortOrder.by_crossing ([g654p2, g654p6] : List (Rule (edge g654))).get ([a11] : List (PortOrder.Rule (edge g654))).get 32 16 (by decide) (by decide) (by decide)

def g683 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (3,16), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0)]

def g684 : Edges 15 := [(0,1), (0,6), (1,5), (2,14), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

theorem boundg684 : Universal (edge g684) 15 :=
  combine_pieces g684 g536 g80 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3]).get
    15 4 (by exact @boundg536) (by exact @boundg80) (by decide) (by decide)

def g683p2 : Rule (edge g683) :=
  labelled_rule g683 g2 g684 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 15 (by exact @boundg2) (by exact @boundg684) (by decide) (by decide)

def g685 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (3,15), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

noncomputable def middle178grade : Fin 16 → ℕ := ([0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle178 : PortOrder.Middle (edge g685) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g685) middle178grade 26 10 14 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (15,3,true,0), (13,7,true,0), (14,0,false,0), (6,1,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g685) (edge g2) middle178grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g685p2 : Rule (edge g685) :=
  labelled_rule g685 g10 g684 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg10) (by exact @boundg684) (by decide) (by decide)

def g686 : Edges 14 := [(0,5), (1,2), (1,3), (1,4), (2,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

def g687 : Edges 5 := [(0,1), (0,2), (0,3), (1,4)]

def g688 : Edges 4 := [(0,1), (0,2), (1,3)]

def g688p1 : Rule (edge g688) :=
  labelled_rule g688 g9 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0)]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g688p2 : Rule (edge g688) :=
  labelled_rule g688 g181 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2]).get
    3 0 (by exact @boundg181) (by exact @boundg10) (by decide) (by decide)

theorem boundg688 : Universal (edge g688) 4 :=
  by_window ([g688p1, g688p2] : List (Rule (edge g688))).get 4 2 0 (by decide) (by decide)

def g687p2 : Rule (edge g687) :=
  labelled_rule g687 g688 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3]).get
    4 0 (by exact @boundg688) (by exact @boundg10) (by decide) (by decide)

noncomputable def a12roles : Fin 5 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 0 1) p)) :=
  ([.inl false, .inl true, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g687) :=
  PortOrder.labelled g687 (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 1) (PortOrder.four 0 2 0 3)
    (PortOrder.forests g10 g8 g10 g2) (PortOrder.four_bounds g10 g8 g10 g2 (by exact @boundg10) (by exact @boundg8) (by exact @boundg10) (by exact @boundg2))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g687.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g8 g10 g2) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg687 : Universal (edge g687) 7 :=
  PortOrder.by_crossing ([g687p2] : List (Rule (edge g687))).get ([a12] : List (PortOrder.Rule (edge g687))).get 7 3 (by decide) (by decide) (by decide)

theorem boundg686 : Universal (edge g686) 16 :=
  combine_pieces g686 g43 g687 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 4]).get
    12 7 (by exact @boundg43) (by exact @boundg687) (by decide) (by decide)

def g685p1 : Rule (edge g685) :=
  labelled_rule g685 g686 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg686) (by exact @boundg2) (by decide) (by decide)

def g689 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (3,14), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle179grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle179 : PortOrder.Middle (edge g689) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g689) middle179grade 24 11 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (13,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (14,3,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g689) (edge g2) middle179grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g690 : Edges 13 := [(0,4), (1,2), (1,3), (2,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg690 : Universal (edge g690) 13 :=
  combine_pieces g690 g43 g688 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 3]).get
    12 4 (by exact @boundg43) (by exact @boundg688) (by decide) (by decide)

def g689p1 : Rule (edge g689) :=
  labelled_rule g689 g690 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 1 (by exact @boundg690) (by exact @boundg2) (by decide) (by decide)

def g691 : Edges 14 := [(0,1), (0,5), (1,4), (2,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg691 : Universal (edge g691) 15 :=
  combine_pieces g691 g536 g504 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2]).get
    15 3 (by exact @boundg536) (by exact @boundg504) (by decide) (by decide)

def g689p2 : Rule (edge g689) :=
  labelled_rule g689 g10 g691 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg10) (by exact @boundg691) (by decide) (by decide)

def g692 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (3,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle180grade : Fin 14 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle180 : PortOrder.Middle (edge g692) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g692) middle180grade 21 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (12,0,false,0), (3,2,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (13,3,true,0), (11,5,true,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g692) (edge g2) middle180grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g693 : Edges 12 := [(0,3), (1,0), (1,2), (2,11), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

def g694 : Edges 5 := [(0,3), (1,0), (1,2), (2,4)]

theorem boundg694 : Universal (edge g694) 5 :=
  PortSmall.certified g694 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 1, 4]).get, ([1, 0, 2, 4, 3]).get, ([0, 3, 4, 2, 1]).get, ([1, 0, 3, 2, 4]).get] (by decide) (by decide) (by decide)

theorem boundg693 : Universal (edge g693) 12 :=
  combine_pieces g693 g93 g694 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg694) (by decide) (by decide)

def g692p0 : Rule (edge g692) :=
  labelled_rule g692 g2 g693 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg693) (by decide) (by decide)

def g695 : Edges 12 := [(0,3), (1,2), (2,11), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg695 : Universal (edge g695) 12 :=
  combine_pieces g695 g43 g181 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 2]).get
    12 3 (by exact @boundg43) (by exact @boundg181) (by decide) (by decide)

def g692p1 : Rule (edge g692) :=
  labelled_rule g692 g695 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 1 (by exact @boundg695) (by exact @boundg2) (by decide) (by decide)

def g696 : Edges 13 := [(0,1), (0,4), (1,3), (2,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg696 : Universal (edge g696) 15 :=
  combine_pieces g696 g536 g9 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 1]).get
    15 2 (by exact @boundg536) (by exact @boundg9) (by decide) (by decide)

def g692p2 : Rule (edge g692) :=
  labelled_rule g692 g10 g696 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg10) (by exact @boundg696) (by decide) (by decide)

def g697 : Edges 13 := [(0,1), (0,4), (2,1), (2,3), (3,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle181grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle181 : PortOrder.Middle (edge g697) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g697) middle181grade 20 8 10 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (12,3,true,0), (10,4,true,0), (11,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g697) (edge g2) middle181grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g698 : Edges 11 := [(1,0), (1,2), (2,10), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

def g699 : Edges 4 := [(1,0), (1,2), (2,3)]

def g699p0 : Rule (edge g699) :=
  labelled_rule g699 g181 g10 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg181) (by exact @boundg10) (by decide) (by decide)

def g699p2 : Rule (edge g699) :=
  labelled_rule g699 g14 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0)]).get
    2 1 (by exact @boundg14) (by exact @boundg2) (by decide) (by decide)

theorem boundg699 : Universal (edge g699) 4 :=
  by_window ([g699p0, g699p2] : List (Rule (edge g699))).get 4 2 0 (by decide) (by decide)

theorem boundg698 : Universal (edge g698) 11 :=
  combine_pieces g698 g93 g699 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg699) (by decide) (by decide)

def g697p0 : Rule (edge g697) :=
  labelled_rule g697 g2 g698 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg698) (by decide) (by decide)

def g697p1 : Rule (edge g697) :=
  labelled_rule g697 g695 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg695) (by exact @boundg10) (by decide) (by decide)

def g700 : Edges 12 := [(0,1), (0,3), (2,11), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg700 : Universal (edge g700) 14 :=
  combine_pieces g700 g539 g9 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1]).get
    14 2 (by exact @boundg539) (by exact @boundg9) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
