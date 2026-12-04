import Sumner_PilotChildren20

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g778p1 : Rule (edge g778) :=
  labelled_rule g778 g9 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inl 1]).get
    2 4 (by exact @boundg9) (by exact @boundg80) (by decide) (by decide)

def g778p4 : Rule (edge g778) :=
  labelled_rule g778 g10 g222 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg222) (by decide) (by decide)

theorem boundg778 : Universal (edge g778) 9 :=
  by_window ([g778p1, g778p4] : List (Rule (edge g778))).get 9 0 4 (by decide) (by decide)

theorem boundg777 : Universal (edge g777) 16 :=
  combine_pieces g777 g93 g778 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6]).get
    11 9 (by exact @boundg93) (by exact @boundg778) (by decide) (by decide)

def g774p0 : Rule (edge g774) :=
  labelled_rule g774 g2 g777 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
    1 16 (by exact @boundg2) (by exact @boundg777) (by decide) (by decide)

def g774p2 : Rule (edge g774) :=
  labelled_rule g774 g9 g670 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 1]).get
    2 15 (by exact @boundg9) (by exact @boundg670) (by decide) (by decide)

def g779 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (4,14), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle196grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle196 : PortOrder.Middle (edge g779) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g779) middle196grade 24 11 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (13,0,false,0), (2,1,false,0), (4,2,false,0), (14,4,true,0), (3,2,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g779) (edge g2) middle196grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g780 : Edges 13 := [(0,4), (1,2), (3,1), (3,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

def g781 : Edges 4 := [(0,1), (2,0), (2,3)]

def g781p0 : Rule (edge g781) :=
  labelled_rule g781 g9 g2 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g781p3 : Rule (edge g781) :=
  labelled_rule g781 g30 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ())]).get
    3 0 (by exact @boundg30) (by exact @boundg10) (by decide) (by decide)

theorem boundg781 : Universal (edge g781) 4 :=
  by_window ([g781p0, g781p3] : List (Rule (edge g781))).get 4 2 0 (by decide) (by decide)

theorem boundg780 : Universal (edge g780) 13 :=
  combine_pieces g780 g43 g781 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 3]).get
    12 4 (by exact @boundg43) (by exact @boundg781) (by decide) (by decide)

def g779p1 : Rule (edge g779) :=
  labelled_rule g779 g780 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 1 (by exact @boundg780) (by exact @boundg2) (by decide) (by decide)

def g782 : Edges 13 := [(0,4), (1,0), (1,2), (3,1), (3,12), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

def g783 : Edges 6 := [(0,4), (1,0), (1,2), (3,1), (3,5)]

def g783p1 : Rule (edge g783) :=
  labelled_rule g783 g9 g504 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg504) (by decide) (by decide)

def g783p3 : Rule (edge g783) :=
  labelled_rule g783 g10 g163 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg163) (by decide) (by decide)

theorem boundg783 : Universal (edge g783) 7 :=
  by_window ([g783p1, g783p3] : List (Rule (edge g783))).get 7 0 3 (by decide) (by decide)

theorem boundg782 : Universal (edge g782) 14 :=
  combine_pieces g782 g93 g783 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 7 (by exact @boundg93) (by exact @boundg783) (by decide) (by decide)

def g779p0 : Rule (edge g779) :=
  labelled_rule g779 g2 g782 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg782) (by decide) (by decide)

def g784 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (3,2), (3,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle197grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle197 : PortOrder.Middle (edge g784) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g784) middle197grade 22 9 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (13,3,true,0), (11,5,true,0), (4,1,true,0), (12,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g784) (edge g2) middle197grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g785 : Edges 12 := [(0,3), (1,0), (2,1), (2,11), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

def g786 : Edges 5 := [(0,3), (1,0), (2,1), (2,4)]

theorem boundg786 : Universal (edge g786) 5 :=
  PortSmall.certified g786 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 0, 3, 2, 4]).get, ([2, 1, 0, 3, 4]).get, ([0, 4, 1, 3, 2]).get, ([2, 1, 4, 3, 0]).get] (by decide) (by decide) (by decide)

theorem boundg785 : Universal (edge g785) 12 :=
  combine_pieces g785 g93 g786 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg786) (by decide) (by decide)

def g784p0 : Rule (edge g784) :=
  labelled_rule g784 g2 g785 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg785) (by decide) (by decide)

def g787 : Edges 12 := [(0,3), (2,1), (2,11), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg787 : Universal (edge g787) 13 :=
  combine_pieces g787 g43 g635 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 2]).get
    12 4 (by exact @boundg43) (by exact @boundg635) (by decide) (by decide)

def g784p1 : Rule (edge g784) :=
  labelled_rule g784 g787 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg787) (by exact @boundg2) (by decide) (by decide)

def g788 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg788 : Universal (edge g788) 17 :=
  combine_pieces g788 g673 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    17 1 (by exact @boundg673) (by exact @boundg2) (by decide) (by decide)

def g784p3 : Rule (edge g784) :=
  labelled_rule g784 g10 g788 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg10) (by exact @boundg788) (by decide) (by decide)

def g789 : Edges 13 := [(0,1), (0,4), (2,1), (3,2), (3,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle198grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle198 : PortOrder.Middle (edge g789) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g789) middle198grade 20 9 10 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (12,3,true,0), (10,4,true,0), (11,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g789) (edge g2) middle198grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g790 : Edges 11 := [(1,0), (2,1), (2,10), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

def g791 : Edges 4 := [(1,0), (2,1), (2,3)]

def g791p1 : Rule (edge g791) :=
  labelled_rule g791 g9 g2 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1]).get
    2 1 (by exact @boundg9) (by exact @boundg2) (by decide) (by decide)

def g791p3 : Rule (edge g791) :=
  labelled_rule g791 g122 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ())]).get
    3 0 (by exact @boundg122) (by exact @boundg10) (by decide) (by decide)

theorem boundg791 : Universal (edge g791) 4 :=
  by_window ([g791p1, g791p3] : List (Rule (edge g791))).get 4 2 0 (by decide) (by decide)

theorem boundg790 : Universal (edge g790) 11 :=
  combine_pieces g790 g93 g791 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg791) (by decide) (by decide)

def g789p0 : Rule (edge g789) :=
  labelled_rule g789 g2 g790 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg790) (by decide) (by decide)

def g792 : Edges 11 := [(0,1), (2,1), (3,2), (3,10), (4,5), (4,6), (4,7), (8,4), (9,0)]

def g793 : Edges 6 := [(0,1), (2,1), (3,2), (3,5), (4,0)]

def g793p0 : Rule (edge g793) :=
  labelled_rule g793 g2 g791 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg791) (by decide) (by decide)

def g793p2 : Rule (edge g793) :=
  labelled_rule g793 g9 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inl 1]).get
    2 3 (by exact @boundg9) (by exact @boundg30) (by decide) (by decide)

def g794 : Edges 5 := [(0,1), (2,1), (3,0)]

theorem boundg794 : Universal (edge g794) 5 :=
  combine_pieces g794 g110 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    4 1 (by exact @boundg110) (by exact @boundg2) (by decide) (by decide)

def g793p3 : Rule (edge g793) :=
  labelled_rule g793 g10 g794 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg10) (by exact @boundg794) (by decide) (by decide)

theorem boundg793 : Universal (edge g793) 6 :=
  by_window ([g793p0, g793p2, g793p3] : List (Rule (edge g793))).get 6 0 3 (by decide) (by decide)

theorem boundg792 : Universal (edge g792) 11 :=
  combine_pieces g792 g4 g793 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 6 (by exact @boundg4) (by exact @boundg793) (by decide) (by decide)

def g789p4 : Rule (edge g789) :=
  labelled_rule g789 g792 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    11 1 (by exact @boundg792) (by exact @boundg2) (by decide) (by decide)

def g789p1 : Rule (edge g789) :=
  labelled_rule g789 g787 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg787) (by exact @boundg10) (by decide) (by decide)

def g795 : Edges 12 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0)]

theorem boundg795 : Universal (edge g795) 16 :=
  combine_pieces g795 g676 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    16 1 (by exact @boundg676) (by exact @boundg2) (by decide) (by decide)

def g789p3 : Rule (edge g789) :=
  labelled_rule g789 g10 g795 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg10) (by exact @boundg795) (by decide) (by decide)

theorem boundg789 : Universal (edge g789) 20 :=
  ScoreSeed.by_scores ([g789p0, g789p4, g789p1, g789p3] : List (Rule (edge g789))).get 20 9 10 (by decide) middle198

def g784p4 : Rule (edge g784) :=
  labelled_rule g784 g789 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg789) (by exact @boundg10) (by decide) (by decide)

theorem boundg784 : Universal (edge g784) 22 :=
  ScoreSeed.by_scores ([g784p0, g784p1, g784p3, g784p4] : List (Rule (edge g784))).get 22 9 11 (by decide) middle197

def g779p3 : Rule (edge g779) :=
  labelled_rule g779 g784 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg784) (by exact @boundg10) (by decide) (by decide)

def g796 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg796 : Universal (edge g796) 20 :=
  combine_pieces g796 g671 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0]).get
    20 1 (by exact @boundg671) (by exact @boundg2) (by decide) (by decide)

def g779p4 : Rule (edge g779) :=
  labelled_rule g779 g10 g796 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @boundg10) (by exact @boundg796) (by decide) (by decide)

theorem boundg779 : Universal (edge g779) 24 :=
  ScoreSeed.by_scores ([g779p1, g779p0, g779p3, g779p4] : List (Rule (edge g779))).get 24 11 13 (by decide) middle196

def g774p3 : Rule (edge g774) :=
  labelled_rule g774 g779 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg779) (by exact @boundg10) (by decide) (by decide)

def g774p5 : Rule (edge g774) :=
  labelled_rule g774 g10 g664 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @boundg10) (by exact @boundg664) (by decide) (by decide)

theorem boundg774 : Universal (edge g774) 26 :=
  ScoreSeed.by_scores ([g774p1, g774p0, g774p2, g774p3, g774p5] : List (Rule (edge g774))).get 26 12 14 (by decide) middle195

def g771p3 : Rule (edge g771) :=
  labelled_rule g771 g774 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg774) (by exact @boundg10) (by decide) (by decide)

def g797 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (5,7)]

def g797p1 : Rule (edge g797) :=
  labelled_rule g797 g9 g94 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inl 1]).get
    2 5 (by exact @boundg9) (by exact @boundg94) (by decide) (by decide)

def g798 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (1,4)]

theorem boundg798 : Universal (edge g798) 10 :=
  combine_pieces g798 g583 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    10 1 (by exact @boundg583) (by exact @boundg2) (by decide) (by decide)

def g797p5 : Rule (edge g797) :=
  labelled_rule g797 g10 g798 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg10) (by exact @boundg798) (by decide) (by decide)

theorem boundg797 : Universal (edge g797) 12 :=
  by_window ([g797p1, g797p5] : List (Rule (edge g797))).get 12 0 5 (by decide) (by decide)

noncomputable def a15roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g771) :=
  PortOrder.labelled g771 (PortOrder.four 1 8 5 1) (PortOrder.four 1 12 7 1) (PortOrder.four 14 12 15 15)
    (PortOrder.forests g2 g797 g4 g2) (PortOrder.four_bounds g2 g797 g4 g2 (by exact @boundg2) (by exact @boundg797) (by exact @boundg4) (by exact @boundg2))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g771.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g797 g4 g2) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case6Out : Universal (edge g771) 32 :=
  PortOrder.by_crossing ([g771p1, g771p2, g771p3] : List (Rule (edge g771))).get ([a15] : List (PortOrder.Rule (edge g771))).get 32 16 (by decide) (by decide) (by decide)

def g799 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0), (16,7)]

def g800 : Edges 15 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,9), (8,10), (8,11), (12,8), (13,0), (14,7)]

def g801 : Edges 10 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0), (9,7)]

def g801p1 : Rule (edge g801) :=
  labelled_rule g801 g44 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg44) (by exact @boundg14) (by decide) (by decide)

def g802 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0), (8,6)]

def g802p1 : Rule (edge g802) :=
  labelled_rule g802 g26 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg26) (by exact @boundg14) (by decide) (by decide)

def g803 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (4,2), (6,0), (7,5)]

def g803p1 : Rule (edge g803) :=
  labelled_rule g803 g29 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inr (.inl 1)]).get
    5 2 (by exact @boundg29) (by exact @boundg14) (by decide) (by decide)

def g804 : Edges 7 := [(0,1), (1,4), (2,1), (3,2), (5,0), (6,4)]

def g804p1 : Rule (edge g804) :=
  labelled_rule g804 g33 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg33) (by exact @boundg14) (by decide) (by decide)

def g805 : Edges 6 := [(0,1), (2,1), (3,2), (4,0)]

theorem boundg805 : Universal (edge g805) 6 :=
  combine_pieces g805 g35 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    5 1 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

def g804p4 : Rule (edge g804) :=
  labelled_rule g804 g805 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg805) (by exact @boundg10) (by decide) (by decide)

theorem boundg804 : Universal (edge g804) 8 :=
  by_window ([g804p1, g804p4] : List (Rule (edge g804))).get 8 4 0 (by decide) (by decide)

def g803p3 : Rule (edge g803) :=
  labelled_rule g803 g804 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg804) (by exact @boundg10) (by decide) (by decide)

theorem boundg803 : Universal (edge g803) 10 :=
  by_window ([g803p1, g803p3] : List (Rule (edge g803))).get 10 5 0 (by decide) (by decide)

def g802p3 : Rule (edge g802) :=
  labelled_rule g802 g803 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg803) (by exact @boundg10) (by decide) (by decide)

theorem boundg802 : Universal (edge g802) 12 :=
  by_window ([g802p1, g802p3] : List (Rule (edge g802))).get 12 6 0 (by decide) (by decide)

def g801p3 : Rule (edge g801) :=
  labelled_rule g801 g802 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg802) (by exact @boundg10) (by decide) (by decide)

theorem boundg801 : Universal (edge g801) 14 :=
  by_window ([g801p1, g801p3] : List (Rule (edge g801))).get 14 7 0 (by decide) (by decide)

theorem boundg800 : Universal (edge g800) 17 :=
  combine_pieces g800 g801 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    14 7 (by exact @boundg801) (by exact @boundg4) (by decide) (by decide)

def g799p8 : Rule (edge g799) :=
  labelled_rule g799 g800 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0), .inl 13, .inl 14]).get
    17 1 (by exact @boundg800) (by exact @boundg2) (by decide) (by decide)

def g806 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,12), (13,0), (14,7)]

def g807 : Edges 12 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,9), (10,0), (11,7)]

def g808 : Edges 12 := [(0,10), (1,0), (1,2), (2,6), (3,2), (4,2), (5,2), (7,1), (7,11), (8,0), (9,8)]

noncomputable def middle199grade : Fin 12 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle199 : PortOrder.Middle (edge g808) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g808) middle199grade 17 7 8 {0}
    [(1,0,false,0), (8,0,false,0), (2,1,true,0), (7,1,false,0), (3,2,false,0), (4,2,false,0), (11,7,true,0), (5,2,false,0), (9,8,false,0), (10,0,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g808) (edge g2) middle199grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g807p1 : Rule (edge g807) :=
  labelled_rule g807 g344 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inr (.inl 1)]).get
    9 2 (by exact @boundg344) (by exact @boundg14) (by decide) (by decide)

def g809 : Edges 10 := [(0,1), (0,6), (1,5), (6,7), (8,0), (9,5)]

def g810 : Edges 7 := [(0,1), (0,3), (1,2), (3,4), (5,0), (6,2)]

def g810p1 : Rule (edge g810) :=
  labelled_rule g810 g11 g14 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg11) (by exact @boundg14) (by decide) (by decide)

def g810p2 : Rule (edge g810) :=
  labelled_rule g810 g636 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg636) (by exact @boundg10) (by decide) (by decide)

theorem boundg810 : Universal (edge g810) 8 :=
  by_window ([g810p1, g810p2] : List (Rule (edge g810))).get 8 4 0 (by decide) (by decide)

theorem boundg809 : Universal (edge g809) 10 :=
  combine_pieces g809 g810 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg810) (by exact @boundg7) (by decide) (by decide)

def g807p2 : Rule (edge g807) :=
  labelled_rule g807 g2 g809 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg809) (by decide) (by decide)

def g811 : Edges 11 := [(0,1), (0,7), (2,1), (2,3), (2,4), (2,5), (6,2), (7,8), (9,0)]

def g812 : Edges 10 := [(0,1), (0,7), (2,1), (2,3), (2,4), (2,5), (6,2), (7,8), (9,0)]

noncomputable def middle200grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle200 : PortOrder.Middle (edge g812) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g812) middle200grade 15 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (6,2,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g812) (edge g2) middle200grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g812p1 : Rule (edge g812) :=
  labelled_rule g812 g344 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg344) (by exact @boundg10) (by decide) (by decide)

def g813 : Edges 8 := [(0,1), (0,5), (5,6), (7,0)]

theorem boundg813 : Universal (edge g813) 8 :=
  combine_pieces g813 g56 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg56) (by exact @boundg7) (by decide) (by decide)

def g812p2 : Rule (edge g812) :=
  labelled_rule g812 g2 g813 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg813) (by decide) (by decide)

def g814 : Edges 9 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,7), (8,0)]

noncomputable def middle201grade : Fin 9 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0]).get

theorem middle201 : PortOrder.Middle (edge g814) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g814) middle201grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g814) (edge g2) middle201grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g814p1 : Rule (edge g814) :=
  labelled_rule g814 g381 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg381) (by exact @boundg10) (by decide) (by decide)

def g814p2 : Rule (edge g814) :=
  labelled_rule g814 g10 g813 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg10) (by exact @boundg813) (by decide) (by decide)

theorem boundg814 : Universal (edge g814) 14 :=
  ScoreSeed.by_scores ([g814p1, g814p2] : List (Rule (edge g814))).get 14 6 7 (by decide) middle201

def g812p6 : Rule (edge g812) :=
  labelled_rule g812 g10 g814 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 14 (by exact @boundg10) (by exact @boundg814) (by decide) (by decide)

theorem boundg812 : Universal (edge g812) 15 :=
  ScoreSeed.by_scores ([g812p1, g812p2, g812p6] : List (Rule (edge g812))).get 15 6 7 (by decide) middle200

theorem boundg811 : Universal (edge g811) 15 :=
  combine_pieces g811 g812 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0]).get
    15 1 (by exact @boundg812) (by exact @boundg2) (by decide) (by decide)

def g807p7 : Rule (edge g807) :=
  labelled_rule g807 g811 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg811) (by exact @boundg10) (by decide) (by decide)

def g815 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,0), (10,6)]

def g815p1 : Rule (edge g815) :=
  labelled_rule g815 g381 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inr (.inl 1)]).get
    8 2 (by exact @boundg381) (by exact @boundg14) (by decide) (by decide)

def g816 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7), (8,0), (9,5)]

def g816p1 : Rule (edge g816) :=
  labelled_rule g816 g376 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg376) (by exact @boundg14) (by decide) (by decide)

def g817 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6), (7,0), (8,4)]

def g817p1 : Rule (edge g817) :=
  labelled_rule g817 g378 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg378) (by exact @boundg14) (by decide) (by decide)

def g818 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,5), (6,0), (7,3)]

def g818p1 : Rule (edge g818) :=
  labelled_rule g818 g107 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inr (.inl 1)]).get
    5 2 (by exact @boundg107) (by exact @boundg14) (by decide) (by decide)

def g819 : Edges 7 := [(0,1), (0,3), (2,1), (3,4), (5,0)]

theorem boundg819 : Universal (edge g819) 7 :=
  combine_pieces g819 g108 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @boundg108) (by exact @boundg2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
