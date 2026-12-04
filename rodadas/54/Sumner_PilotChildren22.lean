import Sumner_PilotChildren21

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g818p3 : Rule (edge g818) :=
  labelled_rule g818 g819 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg819) (by exact @boundg10) (by decide) (by decide)

theorem boundg818 : Universal (edge g818) 10 :=
  by_window ([g818p1, g818p3] : List (Rule (edge g818))).get 10 5 0 (by decide) (by decide)

def g817p3 : Rule (edge g817) :=
  labelled_rule g817 g818 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg818) (by exact @boundg10) (by decide) (by decide)

theorem boundg817 : Universal (edge g817) 12 :=
  by_window ([g817p1, g817p3] : List (Rule (edge g817))).get 12 6 0 (by decide) (by decide)

def g816p3 : Rule (edge g816) :=
  labelled_rule g816 g817 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg817) (by exact @boundg10) (by decide) (by decide)

theorem boundg816 : Universal (edge g816) 14 :=
  by_window ([g816p1, g816p3] : List (Rule (edge g816))).get 14 7 0 (by decide) (by decide)

def g815p3 : Rule (edge g815) :=
  labelled_rule g815 g816 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg816) (by exact @boundg10) (by decide) (by decide)

theorem boundg815 : Universal (edge g815) 16 :=
  by_window ([g815p1, g815p3] : List (Rule (edge g815))).get 16 8 0 (by decide) (by decide)

def g807p6 : Rule (edge g807) :=
  labelled_rule g807 g10 g815 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg815) (by decide) (by decide)

theorem boundg807 : Universal (edge g807) 17 :=
  ScoreSeed.by_scores ([g807p1, g807p2, g807p7, g807p6] : List (Rule (edge g807))).get 17 8 9 (by decide) (PortOrder.turn_middle (D:=edge g807) (E:=edge g808) (by decide) middle199 (by decide))

theorem boundg806 : Universal (edge g806) 17 :=
  combine_pieces g806 g807 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg807) (by exact @boundg7) (by decide) (by decide)

def g799p9 : Rule (edge g799) :=
  labelled_rule g799 g2 g806 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @boundg2) (by exact @boundg806) (by decide) (by decide)

def g820 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0), (15,6)]

noncomputable def middle202grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle202 : PortOrder.Middle (edge g820) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g820) middle202grade 26 12 15 {7}
    [(0,7,false,0), (8,7,false,0), (1,0,true,0), (14,0,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,1,true,0), (2,1,false,0), (15,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,false,0), (12,8,false,0), (13,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g820) (edge g2) middle202grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g820p1 : Rule (edge g820) :=
  labelled_rule g820 g384 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 1)]).get
    14 2 (by exact @boundg384) (by exact @boundg14) (by decide) (by decide)

def g821 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,11), (12,0), (13,6)]

def g822 : Edges 11 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (7,8), (9,0), (10,6)]

def g822p1 : Rule (edge g822) :=
  labelled_rule g822 g361 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inr (.inl 1)]).get
    8 2 (by exact @boundg361) (by exact @boundg14) (by decide) (by decide)

def g823 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,7), (8,0), (9,5)]

def g823p1 : Rule (edge g823) :=
  labelled_rule g823 g363 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg363) (by exact @boundg14) (by decide) (by decide)

def g824 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,6), (7,0), (8,4)]

def g824p1 : Rule (edge g824) :=
  labelled_rule g824 g365 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg365) (by exact @boundg14) (by decide) (by decide)

def g825 : Edges 8 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0)]

def g826 : Edges 7 := [(0,1), (0,4), (2,1), (3,2), (4,5), (6,0)]

noncomputable def middle203grade : Fin 7 → ℕ := ([4, 0, 0, 0, 0, 0, 0]).get

theorem middle203 : PortOrder.Middle (edge g826) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g826) middle203grade 9 4 4 {0}
    [(1,0,true,0), (4,0,true,0), (2,1,false,0), (5,4,true,0), (3,2,false,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g826) (edge g2) middle203grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g826p0 : Rule (edge g826) :=
  labelled_rule g826 g2 g121 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg2) (by exact @boundg121) (by decide) (by decide)

def g826p1 : Rule (edge g826) :=
  labelled_rule g826 g365 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg365) (by exact @boundg10) (by decide) (by decide)

def g826p3 : Rule (edge g826) :=
  labelled_rule g826 g10 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg10) (by exact @boundg108) (by decide) (by decide)

def g826p4 : Rule (edge g826) :=
  labelled_rule g826 g35 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg35) (by exact @boundg2) (by decide) (by decide)

theorem boundg826 : Universal (edge g826) 9 :=
  ScoreSeed.by_scores ([g826p0, g826p1, g826p3, g826p4] : List (Rule (edge g826))).get 9 4 4 (by decide) middle203

theorem boundg825 : Universal (edge g825) 9 :=
  combine_pieces g825 g826 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @boundg826) (by exact @boundg2) (by decide) (by decide)

def g824p4 : Rule (edge g824) :=
  labelled_rule g824 g825 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg825) (by exact @boundg10) (by decide) (by decide)

theorem boundg824 : Universal (edge g824) 12 :=
  by_window ([g824p1, g824p4] : List (Rule (edge g824))).get 12 6 0 (by decide) (by decide)

def g823p3 : Rule (edge g823) :=
  labelled_rule g823 g824 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg824) (by exact @boundg10) (by decide) (by decide)

theorem boundg823 : Universal (edge g823) 14 :=
  by_window ([g823p1, g823p3] : List (Rule (edge g823))).get 14 7 0 (by decide) (by decide)

def g822p3 : Rule (edge g822) :=
  labelled_rule g822 g823 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg823) (by exact @boundg10) (by decide) (by decide)

theorem boundg822 : Universal (edge g822) 16 :=
  by_window ([g822p1, g822p3] : List (Rule (edge g822))).get 16 8 0 (by decide) (by decide)

theorem boundg821 : Universal (edge g821) 16 :=
  combine_pieces g821 g822 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg822) (by exact @boundg7) (by decide) (by decide)

def g820p8 : Rule (edge g820) :=
  labelled_rule g820 g2 g821 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 16 (by exact @boundg2) (by exact @boundg821) (by decide) (by decide)

def g827 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,5)]

def g828 : Edges 15 := [(0,13), (1,0), (1,2), (2,4), (3,2), (5,1), (5,14), (6,0), (6,7), (7,11), (8,7), (9,7), (10,7), (12,6)]

noncomputable def middle204grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle204 : PortOrder.Middle (edge g828) 23 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g828) middle204grade 23 9 11 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (5,1,false,0), (14,5,true,0), (4,2,true,0), (13,0,true,0), (3,2,false,0), (12,6,false,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g828) (edge g2) middle204grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g827p1 : Rule (edge g827) :=
  labelled_rule g827 g388 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 1)]).get
    12 2 (by exact @boundg388) (by exact @boundg14) (by decide) (by decide)

def g829 : Edges 13 := [(0,4), (1,0), (1,2), (3,1), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,4)]

def g830 : Edges 6 := [(0,4), (1,0), (1,2), (3,1), (5,4)]

def g830p0 : Rule (edge g830) :=
  labelled_rule g830 g30 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1)]).get
    3 2 (by exact @boundg30) (by exact @boundg14) (by decide) (by decide)

def g831 : Edges 4 := [(0,2), (3,2)]

def g832 : Edges 3 := [(0,1), (2,1)]

def g832p0 : Rule (edge g832) :=
  labelled_rule g832 g10 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg10) (by exact @boundg14) (by decide) (by decide)

theorem boundg832 : Universal (edge g832) 4 :=
  by_window ([g832p0] : List (Rule (edge g832))).get 4 0 2 (by decide) (by decide)

theorem boundg831 : Universal (edge g831) 4 :=
  combine_pieces g831 g832 g2 ([.inl 0, .inr 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg832) (by exact @boundg2) (by decide) (by decide)

def g830p1 : Rule (edge g830) :=
  labelled_rule g830 g2 g831 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg831) (by decide) (by decide)

theorem boundg830 : Universal (edge g830) 7 :=
  by_window ([g830p0, g830p1] : List (Rule (edge g830))).get 7 1 2 (by decide) (by decide)

theorem boundg829 : Universal (edge g829) 14 :=
  combine_pieces g829 g93 g830 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 7 (by exact @boundg93) (by exact @boundg830) (by decide) (by decide)

def g827p0 : Rule (edge g827) :=
  labelled_rule g827 g2 g829 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg829) (by decide) (by decide)

def g833 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (3,2), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,4)]

noncomputable def middle205grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle205 : PortOrder.Middle (edge g833) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g833) middle205grade 21 9 11 {5}
    [(0,5,false,0), (6,5,false,0), (1,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (4,1,true,0), (2,1,false,0), (13,4,false,0), (3,2,false,0), (12,0,false,0), (11,5,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g833) (edge g2) middle205grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g834 : Edges 12 := [(0,3), (1,0), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,3)]

def g835 : Edges 5 := [(0,3), (1,0), (2,1), (4,3)]

theorem boundg835 : Universal (edge g835) 5 :=
  PortSmall.certified g835 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([2, 1, 0, 4, 3]).get, ([1, 0, 3, 2, 4]).get, ([4, 3, 0, 2, 1]).get] (by decide) (by decide) (by decide)

theorem boundg834 : Universal (edge g834) 12 :=
  combine_pieces g834 g93 g835 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg835) (by decide) (by decide)

def g833p0 : Rule (edge g833) :=
  labelled_rule g833 g2 g834 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg834) (by decide) (by decide)

def g833p1 : Rule (edge g833) :=
  labelled_rule g833 g392 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 1)]).get
    12 2 (by exact @boundg392) (by exact @boundg14) (by decide) (by decide)

def g836 : Edges 13 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

def g837 : Edges 12 := [(0,1), (0,4), (2,1), (3,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle206grade : Fin 12 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle206 : PortOrder.Middle (edge g837) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g837) middle206grade 17 7 9 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (3,2,false,0), (11,0,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g837) (edge g2) middle206grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g838 : Edges 10 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,4), (9,0)]

theorem boundg838 : Universal (edge g838) 10 :=
  combine_pieces g838 g4 g35 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg35) (by decide) (by decide)

def g837p4 : Rule (edge g837) :=
  labelled_rule g837 g838 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9]).get
    10 1 (by exact @boundg838) (by exact @boundg2) (by decide) (by decide)

def g839 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (4,8), (9,0)]

theorem boundg839 : Universal (edge g839) 10 :=
  combine_pieces g839 g826 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    9 3 (by exact @boundg826) (by exact @boundg7) (by decide) (by decide)

def g837p5 : Rule (edge g837) :=
  labelled_rule g837 g2 g839 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg839) (by decide) (by decide)

def g837p1 : Rule (edge g837) :=
  labelled_rule g837 g392 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg392) (by exact @boundg10) (by decide) (by decide)

def g837p3 : Rule (edge g837) :=
  labelled_rule g837 g10 g676 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg676) (by decide) (by decide)

theorem boundg837 : Universal (edge g837) 17 :=
  ScoreSeed.by_scores ([g837p4, g837p5, g837p1, g837p3] : List (Rule (edge g837))).get 17 7 9 (by decide) middle206

theorem boundg836 : Universal (edge g836) 17 :=
  combine_pieces g836 g837 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    17 1 (by exact @boundg837) (by exact @boundg2) (by decide) (by decide)

def g833p4 : Rule (edge g833) :=
  labelled_rule g833 g836 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 0 (by exact @boundg836) (by exact @boundg10) (by decide) (by decide)

def g840 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,3)]

noncomputable def middle207grade : Fin 13 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle207 : PortOrder.Middle (edge g840) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g840) middle207grade 19 7 10 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (3,1,true,0), (12,3,false,0), (2,1,false,0), (11,0,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g840) (edge g2) middle207grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g841 : Edges 11 := [(0,2), (1,0), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,2)]

def g842 : Edges 4 := [(0,2), (1,0), (3,2)]

def g842p0 : Rule (edge g842) :=
  labelled_rule g842 g2 g14 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1)]).get
    1 2 (by exact @boundg2) (by exact @boundg14) (by decide) (by decide)

def g842p3 : Rule (edge g842) :=
  labelled_rule g842 g10 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ())]).get
    0 3 (by exact @boundg10) (by exact @boundg23) (by decide) (by decide)

theorem boundg842 : Universal (edge g842) 4 :=
  by_window ([g842p0, g842p3] : List (Rule (edge g842))).get 4 0 2 (by decide) (by decide)

theorem boundg841 : Universal (edge g841) 11 :=
  combine_pieces g841 g93 g842 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg842) (by decide) (by decide)

def g840p0 : Rule (edge g840) :=
  labelled_rule g840 g2 g841 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg841) (by decide) (by decide)

def g843 : Edges 11 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (8,4), (9,0), (10,3)]

def g844 : Edges 6 := [(0,1), (1,3), (2,1), (4,0), (5,3)]

def g844p0 : Rule (edge g844) :=
  labelled_rule g844 g2 g842 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg842) (by decide) (by decide)

def g844p1 : Rule (edge g844) :=
  labelled_rule g844 g457 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg457) (by exact @boundg14) (by decide) (by decide)

theorem boundg844 : Universal (edge g844) 7 :=
  by_window ([g844p0, g844p1] : List (Rule (edge g844))).get 7 1 2 (by decide) (by decide)

theorem boundg843 : Universal (edge g843) 12 :=
  combine_pieces g843 g4 g844 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 7 (by exact @boundg4) (by exact @boundg844) (by decide) (by decide)

def g840p4 : Rule (edge g840) :=
  labelled_rule g840 g843 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    12 1 (by exact @boundg843) (by exact @boundg2) (by decide) (by decide)

def g845 : Edges 12 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4), (10,0), (11,2)]

noncomputable def middle208grade : Fin 12 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle208 : PortOrder.Middle (edge g845) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g845) middle208grade 18 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (11,2,false,0), (9,3,true,0), (10,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g845) (edge g2) middle208grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g846 : Edges 10 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0), (9,2)]

def g847 : Edges 5 := [(0,1), (1,2), (3,0), (4,2)]

theorem boundg847 : Universal (edge g847) 5 :=
  PortSmall.certified g847 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([1, 2, 4, 0, 3]).get, ([0, 1, 2, 3, 4]).get, ([3, 4, 2, 0, 1]).get] (by decide) (by decide) (by decide)

theorem boundg846 : Universal (edge g846) 10 :=
  combine_pieces g846 g4 g847 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    7 5 (by exact @boundg4) (by exact @boundg847) (by decide) (by decide)

def g845p3 : Rule (edge g845) :=
  labelled_rule g845 g846 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg846) (by exact @boundg2) (by decide) (by decide)

def g848 : Edges 10 := [(0,1), (0,3), (1,2), (3,7), (8,0), (9,2)]

theorem boundg848 : Universal (edge g848) 10 :=
  combine_pieces g848 g810 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @boundg810) (by exact @boundg7) (by decide) (by decide)

def g845p4 : Rule (edge g845) :=
  labelled_rule g845 g2 g848 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg848) (by decide) (by decide)

def g845p2 : Rule (edge g845) :=
  labelled_rule g845 g646 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg646) (by exact @boundg10) (by decide) (by decide)

def g849 : Edges 11 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0), (10,2)]

noncomputable def middle209grade : Fin 11 → ℕ := ([0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]).get

theorem middle209 : PortOrder.Middle (edge g849) 17 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g849) middle209grade 17 8 9 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (10,2,false,0), (7,4,true,0), (9,0,false,0), (8,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g849) (edge g2) middle209grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g850 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0), (8,2)]

theorem boundg850 : Universal (edge g850) 9 :=
  combine_pieces g850 g49 g847 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @boundg49) (by exact @boundg847) (by decide) (by decide)

def g849p3 : Rule (edge g849) :=
  labelled_rule g849 g850 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg850) (by exact @boundg2) (by decide) (by decide)

def g849p4 : Rule (edge g849) :=
  labelled_rule g849 g10 g848 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg848) (by decide) (by decide)

def g851 : Edges 10 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0)]

theorem boundg851 : Universal (edge g851) 13 :=
  combine_pieces g851 g542 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    13 1 (by exact @boundg542) (by exact @boundg2) (by decide) (by decide)

def g849p2 : Rule (edge g849) :=
  labelled_rule g849 g851 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @boundg851) (by exact @boundg10) (by decide) (by decide)

theorem boundg849 : Universal (edge g849) 17 :=
  ScoreSeed.by_scores ([g849p3, g849p4, g849p2] : List (Rule (edge g849))).get 17 8 9 (by decide) middle209

def g845p8 : Rule (edge g845) :=
  labelled_rule g845 g10 g849 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @boundg10) (by exact @boundg849) (by decide) (by decide)

theorem boundg845 : Universal (edge g845) 18 :=
  ScoreSeed.by_scores ([g845p3, g845p4, g845p2, g845p8] : List (Rule (edge g845))).get 18 8 9 (by decide) middle208

def g840p2 : Rule (edge g840) :=
  labelled_rule g840 g10 g845 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg10) (by exact @boundg845) (by decide) (by decide)

def g840p3 : Rule (edge g840) :=
  labelled_rule g840 g795 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg795) (by exact @boundg10) (by decide) (by decide)

theorem boundg840 : Universal (edge g840) 19 :=
  ScoreSeed.by_scores ([g840p0, g840p4, g840p2, g840p3] : List (Rule (edge g840))).get 19 7 10 (by decide) middle207

def g833p3 : Rule (edge g833) :=
  labelled_rule g833 g10 g840 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg10) (by exact @boundg840) (by decide) (by decide)

theorem boundg833 : Universal (edge g833) 21 :=
  ScoreSeed.by_scores ([g833p0, g833p1, g833p4, g833p3] : List (Rule (edge g833))).get 21 9 11 (by decide) middle205

def g827p3 : Rule (edge g827) :=
  labelled_rule g827 g833 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg833) (by exact @boundg10) (by decide) (by decide)

def g852 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0), (13,4)]

noncomputable def middle210grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle210 : PortOrder.Middle (edge g852) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g852) middle210grade 22 10 11 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (4,1,true,0), (2,1,false,0), (13,4,false,0), (3,2,true,0), (11,5,true,0), (12,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g852) (edge g2) middle210grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g853 : Edges 12 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,3)]

def g854 : Edges 5 := [(0,3), (1,0), (1,2), (4,3)]

theorem boundg854 : Universal (edge g854) 5 :=
  PortSmall.certified g854 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 2, 3, 1, 4]).get, ([0, 3, 4, 2, 1]).get, ([2, 1, 4, 3, 0]).get, ([2, 1, 4, 0, 3]).get, ([0, 4, 1, 3, 2]).get, ([1, 0, 3, 2, 4]).get, ([2, 0, 1, 4, 3]).get] (by decide) (by decide) (by decide)

theorem boundg853 : Universal (edge g853) 12 :=
  combine_pieces g853 g93 g854 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg854) (by decide) (by decide)

def g852p0 : Rule (edge g852) :=
  labelled_rule g852 g2 g853 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg853) (by decide) (by decide)

def g852p1 : Rule (edge g852) :=
  labelled_rule g852 g465 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 1)]).get
    12 2 (by exact @boundg465) (by exact @boundg14) (by decide) (by decide)

def g852p3 : Rule (edge g852) :=
  labelled_rule g852 g840 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg840) (by exact @boundg10) (by decide) (by decide)

def g855 : Edges 13 := [(0,1), (0,4), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0), (12,3)]

theorem boundg855 : Universal (edge g855) 18 :=
  combine_pieces g855 g845 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @boundg845) (by exact @boundg2) (by decide) (by decide)

def g852p2 : Rule (edge g852) :=
  labelled_rule g852 g10 g855 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @boundg10) (by exact @boundg855) (by decide) (by decide)

theorem boundg852 : Universal (edge g852) 22 :=
  ScoreSeed.by_scores ([g852p0, g852p1, g852p3, g852p2] : List (Rule (edge g852))).get 22 10 11 (by decide) middle210

def g827p4 : Rule (edge g827) :=
  labelled_rule g827 g10 g852 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg10) (by exact @boundg852) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
