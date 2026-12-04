import Sumner_PilotChildren24

namespace SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g935 : Edges 8 := [(0,1), (0,2), (2,6), (3,2), (3,4), (3,5), (7,0)]

noncomputable def middle228grade : Fin 8 → ℕ := ([5, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle228 : PortOrder.Middle (edge g935) 11 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g935) middle228grade 11 5 6 {0}
    [(1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (7,0,false,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g935) (edge g2) middle228grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g936 : Edges 6 := [(0,1), (2,3), (2,4), (5,0)]

theorem boundg936 : Universal (edge g936) 6 :=
  combine_pieces g936 g42 g30 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2]).get
    4 3 (by exact @boundg42) (by exact @boundg30) (by decide) (by decide)

def g935p2 : Rule (edge g935) :=
  labelled_rule g935 g936 g2 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5]).get
    6 1 (by exact @boundg936) (by exact @boundg2) (by decide) (by decide)

def g935p3 : Rule (edge g935) :=
  labelled_rule g935 g10 g934 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg10) (by exact @boundg934) (by decide) (by decide)

def g935p1 : Rule (edge g935) :=
  labelled_rule g935 g39 g10 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg39) (by exact @boundg10) (by decide) (by decide)

theorem boundg935 : Universal (edge g935) 11 :=
  ScoreSeed.by_scores ([g935p2, g935p3, g935p1] : List (Rule (edge g935))).get 11 5 6 (by decide) middle228

def g932p6 : Rule (edge g932) :=
  labelled_rule g932 g10 g935 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg10) (by exact @boundg935) (by decide) (by decide)

theorem boundg932 : Universal (edge g932) 12 :=
  ScoreSeed.by_scores ([g932p2, g932p3, g932p1, g932p6] : List (Rule (edge g932))).get 12 5 6 (by decide) middle227

def g928p2 : Rule (edge g928) :=
  labelled_rule g928 g10 g932 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg10) (by exact @boundg932) (by decide) (by decide)

theorem boundg928 : Universal (edge g928) 14 :=
  ScoreSeed.by_scores ([g928p0, g928p3, g928p1, g928p2] : List (Rule (edge g928))).get 14 6 7 (by decide) middle226

def g926p3 : Rule (edge g926) :=
  labelled_rule g926 g10 g928 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg10) (by exact @boundg928) (by decide) (by decide)

def g937 : Edges 9 := [(0,1), (2,1), (3,2), (4,5), (4,6), (7,4), (8,0)]

theorem boundg937 : Universal (edge g937) 9 :=
  combine_pieces g937 g18 g35 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4]).get
    5 5 (by exact @boundg18) (by exact @boundg35) (by decide) (by decide)

def g926p4 : Rule (edge g926) :=
  labelled_rule g926 g937 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg937) (by exact @boundg2) (by decide) (by decide)

theorem boundg926 : Universal (edge g926) 16 :=
  ScoreSeed.by_scores ([g926p0, g926p1, g926p3, g926p4] : List (Rule (edge g926))).get 16 7 8 (by decide) middle225

def g914p4 : Rule (edge g914) :=
  labelled_rule g914 g926 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0)]).get
    16 1 (by exact @boundg926) (by exact @boundg2) (by decide) (by decide)

def g938 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (3,2), (4,11), (5,9), (6,5), (6,7), (8,6), (10,0)]

def g938p1 : Rule (edge g938) :=
  labelled_rule g938 g445 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 1)]).get
    9 2 (by exact @boundg445) (by exact @boundg9) (by decide) (by decide)

def g939 : Edges 11 := [(0,1), (0,5), (1,4), (2,1), (3,2), (4,10), (5,8), (6,5), (7,6), (9,0)]

def g939p1 : Rule (edge g939) :=
  labelled_rule g939 g448 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 1)]).get
    8 2 (by exact @boundg448) (by exact @boundg9) (by decide) (by decide)

def g940 : Edges 10 := [(0,1), (0,5), (1,4), (2,1), (3,2), (4,9), (6,5), (7,6), (8,0)]

def g940p1 : Rule (edge g940) :=
  labelled_rule g940 g451 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg451) (by exact @boundg9) (by decide) (by decide)

def g941 : Edges 9 := [(0,1), (1,4), (2,1), (3,2), (4,8), (6,5), (7,0)]

theorem boundg941 : Universal (edge g941) 9 :=
  combine_pieces g941 g868 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    8 2 (by exact @boundg868) (by exact @boundg14) (by decide) (by decide)

def g940p5 : Rule (edge g940) :=
  labelled_rule g940 g941 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg941) (by exact @boundg10) (by decide) (by decide)

theorem boundg940 : Universal (edge g940) 14 :=
  by_window ([g940p1, g940p5] : List (Rule (edge g940))).get 14 7 0 (by decide) (by decide)

def g939p8 : Rule (edge g939) :=
  labelled_rule g939 g940 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9]).get
    14 0 (by exact @boundg940) (by exact @boundg10) (by decide) (by decide)

theorem boundg939 : Universal (edge g939) 16 :=
  by_window ([g939p1, g939p8] : List (Rule (edge g939))).get 16 8 0 (by decide) (by decide)

def g938p7 : Rule (edge g938) :=
  labelled_rule g938 g939 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg939) (by exact @boundg10) (by decide) (by decide)

theorem boundg938 : Universal (edge g938) 18 :=
  by_window ([g938p1, g938p7] : List (Rule (edge g938))).get 18 9 0 (by decide) (by decide)

def g914p7 : Rule (edge g914) :=
  labelled_rule g914 g938 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg938) (by exact @boundg10) (by decide) (by decide)

theorem boundg914 : Universal (edge g914) 19 :=
  ScoreSeed.by_scores ([g914p0, g914p1, g914p3, g914p4, g914p7] : List (Rule (edge g914))).get 19 9 10 (by decide) (PortOrder.turn_middle (D:=edge g914) (E:=edge g915) (by decide) middle223 (by decide))

def g911p7 : Rule (edge g911) :=
  labelled_rule g911 g914 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg914) (by exact @boundg10) (by decide) (by decide)

def g942 : Edges 13 := [(0,1), (0,4), (1,3), (2,1), (3,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

noncomputable def middle229grade : Fin 13 → ℕ := ([0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle229 : PortOrder.Middle (edge g942) 19 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g942) middle229grade 19 8 10 {4}
    [(0,4,false,0), (5,4,false,0), (1,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (3,1,true,0), (2,1,false,0), (12,3,true,0), (11,0,false,0), (10,4,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g942) (edge g2) middle229grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g943 : Edges 11 := [(0,2), (1,0), (2,10), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg943 : Universal (edge g943) 11 :=
  combine_pieces g943 g93 g919 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 3]).get
    11 4 (by exact @boundg93) (by exact @boundg919) (by decide) (by decide)

def g942p0 : Rule (edge g942) :=
  labelled_rule g942 g2 g943 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg2) (by exact @boundg943) (by decide) (by decide)

def g944 : Edges 11 := [(0,1), (1,3), (2,1), (3,10), (4,5), (4,6), (4,7), (8,4), (9,0)]

theorem boundg944 : Universal (edge g944) 11 :=
  combine_pieces g944 g4 g921 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5]).get
    7 6 (by exact @boundg4) (by exact @boundg921) (by decide) (by decide)

def g942p4 : Rule (edge g942) :=
  labelled_rule g942 g944 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inl 9, .inl 10]).get
    11 1 (by exact @boundg944) (by exact @boundg2) (by decide) (by decide)

def g942p2 : Rule (edge g942) :=
  labelled_rule g942 g10 g870 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @boundg10) (by exact @boundg870) (by decide) (by decide)

def g942p6 : Rule (edge g942) :=
  labelled_rule g942 g917 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg917) (by exact @boundg10) (by decide) (by decide)

theorem boundg942 : Universal (edge g942) 19 :=
  ScoreSeed.by_scores ([g942p0, g942p4, g942p2, g942p6] : List (Rule (edge g942))).get 19 8 10 (by decide) middle229

def g911p3 : Rule (edge g911) :=
  labelled_rule g911 g10 g942 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @boundg10) (by exact @boundg942) (by decide) (by decide)

theorem boundg911 : Universal (edge g911) 21 :=
  ScoreSeed.by_scores ([g911p0, g911p1, g911p7, g911p3] : List (Rule (edge g911))).get 21 9 11 (by decide) middle222

def g908p3 : Rule (edge g908) :=
  labelled_rule g908 g911 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg911) (by exact @boundg10) (by decide) (by decide)

def g945 : Edges 14 := [(0,1), (0,5), (1,4), (2,1), (2,3), (4,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

noncomputable def middle230grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle230 : PortOrder.Middle (edge g945) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g945) middle230grade 21 9 11 {5}
    [(0,5,false,0), (6,5,false,0), (1,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (4,1,true,0), (2,1,false,0), (3,2,true,0), (13,4,true,0), (12,0,false,0), (11,5,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g945) (edge g2) middle230grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g946 : Edges 12 := [(0,3), (1,0), (1,2), (3,11), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg946 : Universal (edge g946) 12 :=
  combine_pieces g946 g93 g907 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    11 5 (by exact @boundg93) (by exact @boundg907) (by decide) (by decide)

def g945p0 : Rule (edge g945) :=
  labelled_rule g945 g2 g946 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 12 (by exact @boundg2) (by exact @boundg946) (by decide) (by decide)

def g945p1 : Rule (edge g945) :=
  labelled_rule g945 g465 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 1)]).get
    12 2 (by exact @boundg465) (by exact @boundg9) (by decide) (by decide)

def g945p3 : Rule (edge g945) :=
  labelled_rule g945 g942 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg942) (by exact @boundg10) (by decide) (by decide)

def g947 : Edges 13 := [(0,1), (0,4), (1,3), (3,12), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5), (11,0)]

theorem boundg947 : Universal (edge g947) 17 :=
  combine_pieces g947 g870 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @boundg870) (by exact @boundg2) (by decide) (by decide)

def g945p2 : Rule (edge g945) :=
  labelled_rule g945 g10 g947 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg10) (by exact @boundg947) (by decide) (by decide)

theorem boundg945 : Universal (edge g945) 21 :=
  ScoreSeed.by_scores ([g945p0, g945p1, g945p3, g945p2] : List (Rule (edge g945))).get 21 9 11 (by decide) middle230

def g908p4 : Rule (edge g908) :=
  labelled_rule g908 g10 g945 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg10) (by exact @boundg945) (by decide) (by decide)

theorem boundg908 : Universal (edge g908) 23 :=
  ScoreSeed.by_scores ([g908p1, g908p0, g908p3, g908p4] : List (Rule (edge g908))).get 23 11 13 (by decide) (PortOrder.turn_middle (D:=edge g908) (E:=edge g909) (by decide) middle221 (by decide))

def g900p3 : Rule (edge g900) :=
  labelled_rule g900 g908 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg908) (by exact @boundg10) (by decide) (by decide)

def g948 : Edges 15 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (5,14), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def middle231grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle231 : PortOrder.Middle (edge g948) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g948) middle231grade 24 11 13 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (13,0,false,0), (5,1,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (14,5,true,0), (12,6,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g948) (edge g2) middle231grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g948p1 : Rule (edge g948) :=
  labelled_rule g948 g468 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 1)]).get
    13 2 (by exact @boundg468) (by exact @boundg9) (by decide) (by decide)

def g949 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (5,12), (6,10), (11,0)]

def g950 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (5,9), (6,7), (8,0)]

def g950p1 : Rule (edge g950) :=
  labelled_rule g950 g376 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inr (.inl 1)]).get
    7 2 (by exact @boundg376) (by exact @boundg9) (by decide) (by decide)

def g951 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (4,8), (5,6), (7,0)]

def g951p1 : Rule (edge g951) :=
  labelled_rule g951 g378 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inr (.inl 1)]).get
    6 2 (by exact @boundg378) (by exact @boundg9) (by decide) (by decide)

def g952 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (3,7), (4,5), (6,0)]

def g952p1 : Rule (edge g952) :=
  labelled_rule g952 g107 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inr (.inl 1)]).get
    5 2 (by exact @boundg107) (by exact @boundg9) (by decide) (by decide)

def g953 : Edges 7 := [(0,1), (0,4), (1,3), (2,1), (3,6), (5,0)]

def g953p1 : Rule (edge g953) :=
  labelled_rule g953 g255 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inl 2, .inl 3, .inr (.inl 1)]).get
    4 2 (by exact @boundg255) (by exact @boundg9) (by decide) (by decide)

def g953p4 : Rule (edge g953) :=
  labelled_rule g953 g921 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5]).get
    6 0 (by exact @boundg921) (by exact @boundg10) (by decide) (by decide)

theorem boundg953 : Universal (edge g953) 8 :=
  by_window ([g953p1, g953p4] : List (Rule (edge g953))).get 8 4 0 (by decide) (by decide)

def g952p5 : Rule (edge g952) :=
  labelled_rule g952 g953 g10 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    8 0 (by exact @boundg953) (by exact @boundg10) (by decide) (by decide)

theorem boundg952 : Universal (edge g952) 10 :=
  by_window ([g952p1, g952p5] : List (Rule (edge g952))).get 10 5 0 (by decide) (by decide)

def g951p3 : Rule (edge g951) :=
  labelled_rule g951 g952 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg952) (by exact @boundg10) (by decide) (by decide)

theorem boundg951 : Universal (edge g951) 12 :=
  by_window ([g951p1, g951p3] : List (Rule (edge g951))).get 12 6 0 (by decide) (by decide)

def g950p3 : Rule (edge g950) :=
  labelled_rule g950 g951 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg951) (by exact @boundg10) (by decide) (by decide)

theorem boundg950 : Universal (edge g950) 14 :=
  by_window ([g950p1, g950p3] : List (Rule (edge g950))).get 14 7 0 (by decide) (by decide)

theorem boundg949 : Universal (edge g949) 14 :=
  combine_pieces g949 g950 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg950) (by exact @boundg7) (by decide) (by decide)

def g948p7 : Rule (edge g948) :=
  labelled_rule g948 g2 g949 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 14 (by exact @boundg2) (by exact @boundg949) (by decide) (by decide)

def g948p3 : Rule (edge g948) :=
  labelled_rule g948 g945 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg945) (by exact @boundg10) (by decide) (by decide)

def g954 : Edges 14 := [(0,1), (0,5), (1,4), (4,13), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6), (12,0)]

theorem boundg954 : Universal (edge g954) 17 :=
  combine_pieces g954 g870 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg870) (by exact @boundg8) (by decide) (by decide)

def g948p2 : Rule (edge g948) :=
  labelled_rule g948 g10 g954 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg10) (by exact @boundg954) (by decide) (by decide)

theorem boundg948 : Universal (edge g948) 24 :=
  ScoreSeed.by_scores ([g948p1, g948p7, g948p3, g948p2] : List (Rule (edge g948))).get 24 11 13 (by decide) middle231

def g900p5 : Rule (edge g900) :=
  labelled_rule g900 g10 g948 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @boundg10) (by exact @boundg948) (by decide) (by decide)

theorem boundg900 : Universal (edge g900) 26 :=
  ScoreSeed.by_scores ([g900p1, g900p0, g900p3, g900p5] : List (Rule (edge g900))).get 26 12 15 (by decide) middle219

def g863p3 : Rule (edge g863) :=
  labelled_rule g863 g900 g10 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg900) (by exact @boundg10) (by decide) (by decide)

def g863p1 : Rule (edge g863) :=
  labelled_rule g863 g471 g9 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inl 1)]).get
    16 2 (by exact @boundg471) (by exact @boundg9) (by decide) (by decide)

def g955 : Edges 8 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1), (6,7)]

def g956 : Edges 6 := [(0,4), (4,5)]

theorem boundg956 : Universal (edge g956) 6 :=
  combine_pieces g956 g181 g7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    3 3 (by exact @boundg181) (by exact @boundg7) (by decide) (by decide)

def g955p1 : Rule (edge g955) :=
  labelled_rule g955 g2 g956 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @boundg2) (by exact @boundg956) (by decide) (by decide)

def g957 : Edges 7 := [(0,5), (1,0), (1,2), (1,3), (1,4), (5,6)]

def g957p1 : Rule (edge g957) :=
  labelled_rule g957 g10 g956 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg956) (by decide) (by decide)

def g957p0 : Rule (edge g957) :=
  labelled_rule g957 g49 g9 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    6 2 (by exact @boundg49) (by exact @boundg9) (by decide) (by decide)

def g957p2 : Rule (edge g957) :=
  labelled_rule g957 g906 g10 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg906) (by exact @boundg10) (by decide) (by decide)

noncomputable def a18roles : Fin 7 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 0 2) p)) :=
  ([.inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩]).get

noncomputable def a18 : PortOrder.Rule (edge g957) :=
  PortOrder.labelled g957 (PortOrder.four 0 3 0 2) (PortOrder.four 0 3 0 2) (PortOrder.four 0 3 0 5)
    (PortOrder.forests g10 g7 g10 g9) (PortOrder.four_bounds g10 g7 g10 g9 (by exact @boundg10) (by exact @boundg7) (by exact @boundg10) (by exact @boundg9))
    a18roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g957.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g10 g7 g10 g9) p)) (a18roles e.1) (a18roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg957 : Universal (edge g957) 11 :=
  PortOrder.by_crossing ([g957p1, g957p0, g957p2] : List (Rule (edge g957))).get ([a18] : List (PortOrder.Rule (edge g957))).get 11 5 (by decide) (by decide) (by decide)

def g955p5 : Rule (edge g955) :=
  labelled_rule g955 g10 g957 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 11 (by exact @boundg10) (by exact @boundg957) (by decide) (by decide)

theorem boundg955 : Universal (edge g955) 12 :=
  by_window ([g955p1, g955p5] : List (Rule (edge g955))).get 12 0 6 (by decide) (by decide)

noncomputable def a19roles : Fin 17 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 8 5 1) p)) :=
  ([.inl false, .inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 5)⟩, .inr ⟨(true,false),(1 : Fin 5)⟩, .inr ⟨(true,false),(2 : Fin 5)⟩, .inr ⟨(true,false),(3 : Fin 5)⟩, .inr ⟨(true,false),(4 : Fin 5)⟩, .inr ⟨(true,true),(0 : Fin 1)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩]).get

noncomputable def a19 : PortOrder.Rule (edge g863) :=
  PortOrder.labelled g863 (PortOrder.four 1 8 5 1) (PortOrder.four 1 12 7 1) (PortOrder.four 14 12 15 15)
    (PortOrder.forests g2 g955 g4 g2) (PortOrder.four_bounds g2 g955 g4 g2 (by exact @boundg2) (by exact @boundg955) (by exact @boundg4) (by exact @boundg2))
    a19roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g863.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g2 g955 g4 g2) p)) (a19roles e.1) (a19roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem case7Out : Universal (edge g863) 32 :=
  PortOrder.by_crossing ([g863p8, g863p2, g863p3, g863p1] : List (Rule (edge g863))).get ([a19] : List (PortOrder.Rule (edge g863))).get 32 16 (by decide) (by decide) (by decide)

def g958 : Edges 17 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9), (15,0), (16,15)]

def g959 : Edges 15 := [(0,6), (1,2), (1,3), (1,4), (5,1), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0), (14,13)]

def g960 : Edges 10 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0), (9,8)]

noncomputable def middle232grade : Fin 10 → ℕ := ([0, 0, 7, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle232 : PortOrder.Middle (edge g960) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g960) middle232grade 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,false,0), (9,8,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g960) (edge g2) middle232grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g961 : Edges 8 := [(1,2), (1,3), (1,4), (5,1), (6,0), (7,6)]

theorem boundg961 : Universal (edge g961) 8 :=
  combine_pieces g961 g4 g122 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2]).get
    7 3 (by exact @boundg4) (by exact @boundg122) (by decide) (by decide)

def g960p1 : Rule (edge g960) :=
  labelled_rule g960 g961 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7]).get
    8 1 (by exact @boundg961) (by exact @boundg2) (by decide) (by decide)

def g962 : Edges 8 := [(0,1), (1,5), (6,0), (7,6)]

def g963 : Edges 5 := [(0,1), (1,2), (3,0), (4,3)]

theorem boundg963 : Universal (edge g963) 5 :=
  linear g963 ([2, 3, 4, 1, 0]).get (by decide) (by decide)

theorem boundg962 : Universal (edge g962) 8 :=
  combine_pieces g962 g963 g7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg963) (by exact @boundg7) (by decide) (by decide)

def g960p2 : Rule (edge g960) :=
  labelled_rule g960 g2 g962 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg2) (by exact @boundg962) (by decide) (by decide)

def g964 : Edges 9 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0), (8,7)]

noncomputable def middle233grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle233 : PortOrder.Middle (edge g964) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g964) middle233grade 12 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,false,0), (8,7,false,0), (6,1,true,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g964) (edge g2) middle233grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g965 : Edges 7 := [(1,2), (1,3), (4,1), (5,0), (6,5)]

theorem boundg965 : Universal (edge g965) 7 :=
  combine_pieces g965 g18 g122 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2]).get
    5 3 (by exact @boundg18) (by exact @boundg122) (by decide) (by decide)

def g964p1 : Rule (edge g964) :=
  labelled_rule g964 g965 g2 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg965) (by exact @boundg2) (by decide) (by decide)

def g966 : Edges 7 := [(0,1), (1,4), (5,0), (6,5)]

theorem boundg966 : Universal (edge g966) 7 :=
  combine_pieces g966 g963 g8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @boundg963) (by exact @boundg8) (by decide) (by decide)

def g964p2 : Rule (edge g964) :=
  labelled_rule g964 g2 g966 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @boundg2) (by exact @boundg966) (by decide) (by decide)

def g967 : Edges 8 := [(0,1), (1,5), (2,1), (2,3), (4,2), (6,0), (7,6)]

def g967p0 : Rule (edge g967) :=
  labelled_rule g967 g14 g20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg14) (by exact @boundg20) (by decide) (by decide)

def g968 : Edges 7 := [(0,1), (1,4), (2,1), (2,3), (5,0), (6,5)]

def g968p0 : Rule (edge g968) :=
  labelled_rule g968 g14 g22 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg14) (by exact @boundg22) (by decide) (by decide)

def g969 : Edges 6 := [(0,1), (1,3), (4,0), (5,4)]

theorem boundg969 : Universal (edge g969) 6 :=
  combine_pieces g969 g963 g2 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg963) (by exact @boundg2) (by decide) (by decide)

def g968p2 : Rule (edge g968) :=
  labelled_rule g968 g10 g969 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg10) (by exact @boundg969) (by decide) (by decide)

theorem boundg968 : Universal (edge g968) 8 :=
  by_window ([g968p0, g968p2] : List (Rule (edge g968))).get 8 0 4 (by decide) (by decide)

def g967p4 : Rule (edge g967) :=
  labelled_rule g967 g10 g968 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg10) (by exact @boundg968) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PilotChildren
