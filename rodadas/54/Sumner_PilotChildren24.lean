import Sumner_PilotChildren23

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g894 : Edges 8 := [(0,1), (1,7), (2,6), (3,2), (3,4), (3,5)]

theorem boundg894 : Universal (edge g894) 8 :=
  combine_pieces g894 g81 g181 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    7 3 (by exact @boundg81) (by exact @boundg181) (by decide) (by decide)

def g893p0 : Rule (edge g893) :=
  labelled_rule g893 g2 g894 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg894) (by decide) (by decide)

def g895 : Edges 8 := [(0,1), (1,2), (2,7), (3,4), (3,5), (6,0)]

theorem boundg895 : Universal (edge g895) 8 :=
  combine_pieces g895 g42 g872 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg42) (by exact @boundg872) (by decide) (by decide)

def g893p3 : Rule (edge g893) :=
  labelled_rule g893 g895 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg895) (by exact @boundg2) (by decide) (by decide)

def g896 : Edges 9 := [(0,1), (0,3), (1,2), (2,8), (3,6), (7,0)]

theorem boundg896 : Universal (edge g896) 9 :=
  combine_pieces g896 g874 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @boundg874) (by exact @boundg8) (by decide) (by decide)

def g893p4 : Rule (edge g893) :=
  labelled_rule g893 g10 g896 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg10) (by exact @boundg896) (by decide) (by decide)

def g893p5 : Rule (edge g893) :=
  labelled_rule g893 g889 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg889) (by exact @boundg10) (by decide) (by decide)

theorem boundg893 : Universal (edge g893) 14 :=
  ScoreSeed.by_scores ([g893p0, g893p3, g893p4, g893p5] : List (Rule (edge g893))).get 14 6 7 (by decide) middle217

def g876p7 : Rule (edge g876) :=
  labelled_rule g876 g10 g893 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg893) (by decide) (by decide)

theorem boundg876 : Universal (edge g876) 16 :=
  ScoreSeed.by_scores ([g876p0, g876p3, g876p5, g876p7] : List (Rule (edge g876))).get 16 7 8 (by decide) middle213

def g870p5 : Rule (edge g870) :=
  labelled_rule g870 g876 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg876) (by exact @boundg10) (by decide) (by decide)

def g897 : Edges 11 := [(0,1), (0,3), (1,2), (2,10), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

def g898 : Edges 11 := [(0,9), (1,0), (2,1), (3,0), (3,4), (5,4), (6,4), (7,4), (8,3), (10,2)]

noncomputable def middle218grade : Fin 11 → ℕ := ([8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle218 : PortOrder.Middle (edge g898) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g898) middle218grade 16 6 8 {0}
    [(1,0,false,0), (3,0,false,0), (2,1,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,2,false,0), (8,3,false,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g898) (edge g2) middle218grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g899 : Edges 9 := [(0,1), (1,2), (2,8), (3,4), (3,5), (3,6), (7,0)]

theorem boundg899 : Universal (edge g899) 9 :=
  combine_pieces g899 g49 g872 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @boundg49) (by exact @boundg872) (by decide) (by decide)

def g897p3 : Rule (edge g897) :=
  labelled_rule g897 g899 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @boundg899) (by exact @boundg2) (by decide) (by decide)

def g897p4 : Rule (edge g897) :=
  labelled_rule g897 g10 g873 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg10) (by exact @boundg873) (by decide) (by decide)

def g897p5 : Rule (edge g897) :=
  labelled_rule g897 g893 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg893) (by exact @boundg10) (by decide) (by decide)

theorem boundg897 : Universal (edge g897) 16 :=
  ScoreSeed.by_scores ([g897p3, g897p4, g897p5] : List (Rule (edge g897))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge g897) (E:=edge g898) (by decide) middle218 (by decide))

def g870p8 : Rule (edge g870) :=
  labelled_rule g870 g10 g897 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg897) (by decide) (by decide)

theorem boundg870 : Universal (edge g870) 17 :=
  ScoreSeed.by_scores ([g870p3, g870p4, g870p5, g870p8] : List (Rule (edge g870))).get 17 7 9 (by decide) middle212

theorem boundg869 : Universal (edge g869) 17 :=
  combine_pieces g869 g870 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg870) (by exact @boundg7) (by decide) (by decide)

def g863p2 : Rule (edge g863) :=
  labelled_rule g863 g2 g869 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @boundg2) (by exact @boundg869) (by decide) (by decide)

def g900 : Edges 16 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (5,2), (6,15), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

noncomputable def middle219grade : Fin 16 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle219 : PortOrder.Middle (edge g900) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g900) middle219grade 26 12 15 {7}
    [(0,7,false,0), (8,7,false,0), (1,0,true,0), (14,0,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,1,true,0), (2,1,false,0), (15,6,true,0), (3,2,true,0), (4,2,true,0), (5,2,false,0), (12,8,false,0), (13,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g900) (edge g2) middle219grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g900p1 : Rule (edge g900) :=
  labelled_rule g900 g384 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 1)]).get
    14 2 (by exact @boundg384) (by exact @boundg9) (by decide) (by decide)

def g901 : Edges 14 := [(0,5), (1,0), (1,2), (1,3), (4,1), (5,13), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

def g902 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (4,1), (5,6)]

noncomputable def middle220grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle220 : PortOrder.Middle (edge g902) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g902) middle220grade 9 4 4 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (6,5,true,0), (4,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g902) (edge g2) middle220grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g903 : Edges 5 := [(0,3), (3,4)]

theorem boundg903 : Universal (edge g903) 5 :=
  combine_pieces g903 g181 g8 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]).get
    3 2 (by exact @boundg181) (by exact @boundg8) (by decide) (by decide)

def g902p1 : Rule (edge g902) :=
  labelled_rule g902 g2 g903 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @boundg2) (by exact @boundg903) (by decide) (by decide)

def g902p0 : Rule (edge g902) :=
  labelled_rule g902 g18 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    5 2 (by exact @boundg18) (by exact @boundg9) (by decide) (by decide)

def g904 : Edges 6 := [(0,4), (1,0), (1,2), (3,1), (4,5)]

def g904p0 : Rule (edge g904) :=
  labelled_rule g904 g30 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1)]).get
    3 2 (by exact @boundg30) (by exact @boundg9) (by decide) (by decide)

def g905 : Edges 4 := [(0,2), (2,3)]

theorem boundg905 : Universal (edge g905) 4 :=
  combine_pieces g905 g181 g2 ([.inl 0, .inr 0, .inl 1, .inl 2]).get
    3 1 (by exact @boundg181) (by exact @boundg2) (by decide) (by decide)

def g904p1 : Rule (edge g904) :=
  labelled_rule g904 g2 g905 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg2) (by exact @boundg905) (by decide) (by decide)

theorem boundg904 : Universal (edge g904) 7 :=
  by_window ([g904p0, g904p1] : List (Rule (edge g904))).get 7 1 2 (by decide) (by decide)

def g902p2 : Rule (edge g902) :=
  labelled_rule g902 g904 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg904) (by exact @boundg10) (by decide) (by decide)

def g906 : Edges 6 := [(0,4), (1,0), (1,2), (1,3), (4,5)]

def g907 : Edges 5 := [(0,3), (1,0), (1,2), (3,4)]

theorem boundg907 : Universal (edge g907) 5 :=
  PortSmall.certified g907 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 3, 4, 1, 2]).get, ([1, 0, 3, 2, 4]).get, ([3, 0, 1, 4, 2]).get] (by decide) (by decide) (by decide)

def g906p2 : Rule (edge g906) :=
  labelled_rule g906 g907 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg907) (by exact @boundg10) (by decide) (by decide)

def g906p0 : Rule (edge g906) :=
  labelled_rule g906 g42 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1)]).get
    4 2 (by exact @boundg42) (by exact @boundg9) (by decide) (by decide)

theorem boundg906 : Universal (edge g906) 8 :=
  by_window ([g906p2, g906p0] : List (Rule (edge g906))).get 8 4 0 (by decide) (by decide)

def g902p4 : Rule (edge g902) :=
  labelled_rule g902 g10 g906 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 8 (by exact @boundg10) (by exact @boundg906) (by decide) (by decide)

theorem boundg902 : Universal (edge g902) 9 :=
  ScoreSeed.by_scores ([g902p1, g902p0, g902p2, g902p4] : List (Rule (edge g902))).get 9 4 4 (by decide) middle220

theorem boundg901 : Universal (edge g901) 16 :=
  combine_pieces g901 g93 g902 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6]).get
    11 9 (by exact @boundg93) (by exact @boundg902) (by decide) (by decide)

def g900p0 : Rule (edge g900) :=
  labelled_rule g900 g2 g901 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
    1 16 (by exact @boundg2) (by exact @boundg901) (by decide) (by decide)

def g908 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (4,2), (5,14), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g909 : Edges 15 := [(0,13), (1,0), (1,2), (2,4), (3,2), (5,1), (6,0), (6,7), (7,11), (8,7), (9,7), (10,7), (12,6), (14,5)]

noncomputable def middle221grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle221 : PortOrder.Middle (edge g909) 23 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g909) middle221grade 23 9 11 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (0,6,true,0), (13,0,true,0), (1,0,false,0), (2,1,true,0), (5,1,false,0), (4,2,true,0), (3,2,false,0), (14,5,false,0), (12,6,false,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g909) (edge g2) middle221grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g908p1 : Rule (edge g908) :=
  labelled_rule g908 g388 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 1)]).get
    12 2 (by exact @boundg388) (by exact @boundg9) (by decide) (by decide)

def g910 : Edges 13 := [(0,4), (1,0), (1,2), (3,1), (4,12), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

theorem boundg910 : Universal (edge g910) 14 :=
  combine_pieces g910 g93 g904 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 7 (by exact @boundg93) (by exact @boundg904) (by decide) (by decide)

def g908p0 : Rule (edge g908) :=
  labelled_rule g908 g2 g910 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg910) (by decide) (by decide)

def g911 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (3,2), (4,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle222grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle222 : PortOrder.Middle (edge g911) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g911) middle222grade 21 9 11 {5}
    [(0,5,false,0), (6,5,false,0), (1,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (4,1,true,0), (2,1,false,0), (13,4,true,0), (3,2,false,0), (12,0,false,0), (11,5,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g911) (edge g2) middle222grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g912 : Edges 12 := [(0,3), (1,0), (2,1), (3,11), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

def g913 : Edges 5 := [(0,3), (1,0), (2,1), (3,4)]

theorem boundg913 : Universal (edge g913) 5 :=
  linear g913 ([2, 1, 0, 3, 4]).get (by decide) (by decide)

theorem boundg912 : Universal (edge g912) 12 :=
  combine_pieces g912 g93 g913 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg913) (by decide) (by decide)

def g911p0 : Rule (edge g911) :=
  labelled_rule g911 g2 g912 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg912) (by decide) (by decide)

def g911p1 : Rule (edge g911) :=
  labelled_rule g911 g392 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 1)]).get
    12 2 (by exact @boundg392) (by exact @boundg9) (by decide) (by decide)

def g914 : Edges 13 := [(0,1), (0,5), (1,4), (2,1), (3,2), (4,12), (5,10), (6,5), (6,7), (6,8), (9,6), (11,0)]

def g915 : Edges 13 := [(0,11), (1,0), (1,2), (2,3), (4,1), (5,0), (5,6), (6,9), (7,6), (8,6), (10,5), (12,4)]

noncomputable def middle223grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle223 : PortOrder.Middle (edge g915) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g915) middle223grade 19 8 9 {6}
    [(5,6,false,0), (7,6,false,0), (8,6,false,0), (0,5,true,0), (11,0,true,0), (1,0,false,0), (2,1,true,0), (4,1,false,0), (3,2,true,0), (12,4,false,0), (10,5,false,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g915) (edge g2) middle223grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g916 : Edges 11 := [(0,3), (1,0), (2,1), (3,10), (4,9), (5,4), (5,6), (5,7), (8,5)]

theorem boundg916 : Universal (edge g916) 11 :=
  combine_pieces g916 g79 g913 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4]).get
    8 5 (by exact @boundg79) (by exact @boundg913) (by decide) (by decide)

def g914p0 : Rule (edge g914) :=
  labelled_rule g914 g2 g916 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg916) (by decide) (by decide)

def g914p1 : Rule (edge g914) :=
  labelled_rule g914 g442 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 1)]).get
    10 2 (by exact @boundg442) (by exact @boundg9) (by decide) (by decide)

def g917 : Edges 12 := [(0,1), (0,4), (1,3), (2,1), (3,11), (4,9), (5,4), (5,6), (5,7), (8,5), (10,0)]

noncomputable def middle224grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0]).get

theorem middle224 : PortOrder.Middle (edge g917) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g917) middle224grade 18 8 9 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (9,4,true,0), (1,0,true,0), (3,1,true,0), (2,1,false,0), (11,3,true,0), (10,0,false,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g917) (edge g2) middle224grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g918 : Edges 10 := [(0,2), (1,0), (2,9), (3,8), (4,3), (4,5), (4,6), (7,4)]

def g919 : Edges 4 := [(0,2), (1,0), (2,3)]

theorem boundg919 : Universal (edge g919) 4 :=
  linear g919 ([1, 0, 2, 3]).get (by decide) (by decide)

theorem boundg918 : Universal (edge g918) 10 :=
  combine_pieces g918 g79 g919 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3]).get
    8 4 (by exact @boundg79) (by exact @boundg919) (by decide) (by decide)

def g917p0 : Rule (edge g917) :=
  labelled_rule g917 g2 g918 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg2) (by exact @boundg918) (by decide) (by decide)

def g920 : Edges 10 := [(0,1), (1,3), (2,1), (3,9), (4,5), (4,6), (7,4), (8,0)]

def g921 : Edges 6 := [(0,1), (1,3), (2,1), (3,5), (4,0)]

def g921p1 : Rule (edge g921) :=
  labelled_rule g921 g457 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg457) (by exact @boundg9) (by decide) (by decide)

def g921p3 : Rule (edge g921) :=
  labelled_rule g921 g110 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inr (.inl 0)]).get
    4 1 (by exact @boundg110) (by exact @boundg2) (by decide) (by decide)

def g921p5 : Rule (edge g921) :=
  labelled_rule g921 g34 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ())]).get
    5 0 (by exact @boundg34) (by exact @boundg10) (by decide) (by decide)

theorem boundg921 : Universal (edge g921) 6 :=
  by_window ([g921p1, g921p3, g921p5] : List (Rule (edge g921))).get 6 3 0 (by decide) (by decide)

theorem boundg920 : Universal (edge g920) 10 :=
  combine_pieces g920 g18 g921 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5]).get
    5 6 (by exact @boundg18) (by exact @boundg921) (by decide) (by decide)

def g917p4 : Rule (edge g917) :=
  labelled_rule g917 g920 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8, .inl 9]).get
    10 1 (by exact @boundg920) (by exact @boundg2) (by decide) (by decide)

def g917p2 : Rule (edge g917) :=
  labelled_rule g917 g10 g876 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @boundg10) (by exact @boundg876) (by decide) (by decide)

def g922 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (3,10), (4,8), (5,4), (5,6), (7,5), (9,0)]

def g922p1 : Rule (edge g922) :=
  labelled_rule g922 g432 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 1)]).get
    8 2 (by exact @boundg432) (by exact @boundg9) (by decide) (by decide)

def g923 : Edges 10 := [(0,1), (0,4), (1,3), (2,1), (3,9), (4,7), (5,4), (6,5), (8,0)]

def g923p1 : Rule (edge g923) :=
  labelled_rule g923 g435 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg435) (by exact @boundg9) (by decide) (by decide)

def g924 : Edges 9 := [(0,1), (0,4), (1,3), (2,1), (3,8), (5,4), (6,5), (7,0)]

def g924p1 : Rule (edge g924) :=
  labelled_rule g924 g438 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg438) (by exact @boundg9) (by decide) (by decide)

def g925 : Edges 8 := [(0,1), (1,3), (2,1), (3,7), (5,4), (6,0)]

theorem boundg925 : Universal (edge g925) 8 :=
  combine_pieces g925 g921 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    6 2 (by exact @boundg921) (by exact @boundg14) (by decide) (by decide)

def g924p4 : Rule (edge g924) :=
  labelled_rule g924 g925 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg925) (by exact @boundg10) (by decide) (by decide)

theorem boundg924 : Universal (edge g924) 12 :=
  by_window ([g924p1, g924p4] : List (Rule (edge g924))).get 12 6 0 (by decide) (by decide)

def g923p7 : Rule (edge g923) :=
  labelled_rule g923 g924 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8]).get
    12 0 (by exact @boundg924) (by exact @boundg10) (by decide) (by decide)

theorem boundg923 : Universal (edge g923) 14 :=
  by_window ([g923p1, g923p7] : List (Rule (edge g923))).get 14 7 0 (by decide) (by decide)

def g922p6 : Rule (edge g922) :=
  labelled_rule g922 g923 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg923) (by exact @boundg10) (by decide) (by decide)

theorem boundg922 : Universal (edge g922) 16 :=
  by_window ([g922p1, g922p6] : List (Rule (edge g922))).get 16 8 0 (by decide) (by decide)

def g917p6 : Rule (edge g917) :=
  labelled_rule g917 g922 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg922) (by exact @boundg10) (by decide) (by decide)

theorem boundg917 : Universal (edge g917) 18 :=
  ScoreSeed.by_scores ([g917p0, g917p4, g917p2, g917p6] : List (Rule (edge g917))).get 18 8 9 (by decide) middle224

def g914p3 : Rule (edge g914) :=
  labelled_rule g914 g10 g917 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @boundg10) (by exact @boundg917) (by decide) (by decide)

def g926 : Edges 11 := [(0,1), (0,4), (2,1), (3,2), (4,9), (5,4), (5,6), (5,7), (8,5), (10,0)]

noncomputable def middle225grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]).get

theorem middle225 : PortOrder.Middle (edge g926) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g926) middle225grade 16 7 8 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (9,4,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (10,0,false,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g926) (edge g2) middle225grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g927 : Edges 9 := [(1,0), (2,1), (3,8), (4,3), (4,5), (4,6), (7,4)]

theorem boundg927 : Universal (edge g927) 9 :=
  combine_pieces g927 g79 g122 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg79) (by exact @boundg122) (by decide) (by decide)

def g926p0 : Rule (edge g926) :=
  labelled_rule g926 g2 g927 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg2) (by exact @boundg927) (by decide) (by decide)

def g926p1 : Rule (edge g926) :=
  labelled_rule g926 g442 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg442) (by exact @boundg10) (by decide) (by decide)

def g928 : Edges 10 := [(0,1), (0,3), (2,1), (3,8), (4,3), (4,5), (4,6), (7,4), (9,0)]

noncomputable def middle226grade : Fin 10 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle226 : PortOrder.Middle (edge g928) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g928) middle226grade 14 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (8,3,true,0), (9,0,false,0), (7,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g928) (edge g2) middle226grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g929 : Edges 8 := [(1,0), (2,7), (3,2), (3,4), (3,5), (6,3)]

theorem boundg929 : Universal (edge g929) 8 :=
  combine_pieces g929 g79 g14 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg79) (by exact @boundg14) (by decide) (by decide)

def g928p0 : Rule (edge g928) :=
  labelled_rule g928 g2 g929 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg2) (by exact @boundg929) (by decide) (by decide)

def g930 : Edges 8 := [(0,1), (2,1), (3,4), (3,5), (6,3), (7,0)]

theorem boundg930 : Universal (edge g930) 8 :=
  combine_pieces g930 g18 g110 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    5 4 (by exact @boundg18) (by exact @boundg110) (by decide) (by decide)

def g928p3 : Rule (edge g928) :=
  labelled_rule g928 g930 g2 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg930) (by exact @boundg2) (by decide) (by decide)

def g931 : Edges 9 := [(0,2), (2,7), (3,2), (3,4), (3,5), (6,3), (8,0)]

theorem boundg931 : Universal (edge g931) 10 :=
  combine_pieces g931 g25 g2 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg25) (by exact @boundg2) (by decide) (by decide)

def g928p1 : Rule (edge g928) :=
  labelled_rule g928 g931 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg931) (by exact @boundg10) (by decide) (by decide)

def g932 : Edges 9 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (6,3), (8,0)]

noncomputable def middle227grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle227 : PortOrder.Middle (edge g932) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g932) middle227grade 12 5 6 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (7,2,true,0), (8,0,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g932) (edge g2) middle227grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g933 : Edges 7 := [(0,1), (2,3), (2,4), (5,2), (6,0)]

theorem boundg933 : Universal (edge g933) 7 :=
  combine_pieces g933 g18 g30 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2]).get
    5 3 (by exact @boundg18) (by exact @boundg30) (by decide) (by decide)

def g932p2 : Rule (edge g932) :=
  labelled_rule g932 g933 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    7 1 (by exact @boundg933) (by exact @boundg2) (by decide) (by decide)

def g934 : Edges 7 := [(0,1), (0,2), (2,5), (6,0)]

theorem boundg934 : Universal (edge g934) 7 :=
  combine_pieces g934 g56 g8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4]).get
    5 2 (by exact @boundg56) (by exact @boundg8) (by decide) (by decide)

def g932p3 : Rule (edge g932) :=
  labelled_rule g932 g2 g934 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg934) (by decide) (by decide)

def g932p1 : Rule (edge g932) :=
  labelled_rule g932 g25 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg25) (by exact @boundg10) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
